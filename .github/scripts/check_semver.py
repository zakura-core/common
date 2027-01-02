#!/usr/bin/env python3
"""Run semver checks with named feature removals on an ignore list."""

import argparse
from contextlib import ExitStack, contextmanager
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from urllib.error import HTTPError
from urllib.parse import quote
from urllib.request import Request, urlopen


IGNORE_LIST = Path(".github/semver-ignore-list.json")
# Every package's semver job queries crates.io at once when a shared file
# changes, which can trip its rate limit; retry transient responses.
REGISTRY_ATTEMPTS = 5
REGISTRY_MAX_DELAY = 60
MAX_CRATE_BYTES = 64 << 20
MAX_YANKED_PATCHES = 16
ANSI_ESCAPE = re.compile(r"\x1b\[[0-9;]*m")


def retry_delay(error, attempt):
    """Honor a numeric Retry-After, else back off exponentially, capped."""
    retry_after = error.headers.get("Retry-After") if error.headers else None
    if retry_after and retry_after.isdigit():
        return min(int(retry_after), REGISTRY_MAX_DELAY)
    return min(2**attempt, REGISTRY_MAX_DELAY)


def registry_json(path, missing_ok=False):
    """Read and validate one crates.io JSON response with bounded retries."""
    request = Request(
        f"https://crates.io/api/v1/{path}",
        headers={"User-Agent": "zakura-common-semver-ci (github.com/zakura-core/common)"},
    )
    for attempt in range(REGISTRY_ATTEMPTS):
        try:
            with urlopen(request, timeout=30) as response:
                return json.load(response)
        except HTTPError as error:
            if missing_ok and error.code == 404:
                return None
            transient = error.code == 429 or error.code >= 500
            if not transient or attempt + 1 == REGISTRY_ATTEMPTS:
                raise
            delay = retry_delay(error, attempt)
            print(
                f"crates.io returned HTTP {error.code} for {path}; "
                f"retrying in {delay}s",
                file=sys.stderr,
            )
            time.sleep(delay)
    raise AssertionError("registry retries either return or raise")


def has_registry_baseline(package):
    """Only an explicit crates.io 404 identifies a crate's first release.

    Rate limits (429) and server errors (5xx) are retried; any other error,
    or a transient one that outlasts the retries, fails the check.
    """
    encoded = quote(package, safe="")
    crate = registry_json(f"crates/{encoded}", missing_ok=True)
    if crate is None:
        return False
    if crate.get("crate", {}).get("id") != package:
        raise ValueError(f"unexpected crates.io response for {package}")
    return True


def yanked_dependency(status, report):
    """Name the exact yanked dependency that blocked baseline resolution."""
    if status != 101:
        return None
    report = ANSI_ESCAPE.sub("", report)
    if "error: `cargo metadata` exited with an error:" not in report:
        return None
    matches = re.findall(
        r"failed to select a version for the requirement "
        r"`([A-Za-z0-9_-]+) = [^`]+`\n\s*version (\S+) is yanked$",
        report,
        re.M,
    )
    if not matches:
        return None
    if len(matches) != 1:
        raise ValueError("could not identify one yanked baseline dependency")
    return matches[0]


def download_registry_crate(package, version, *, require_yanked=False):
    """Download one crate after checking its crates.io SHA-256 digest."""
    encoded_package = quote(package, safe="")
    encoded_version = quote(version, safe="")
    metadata = registry_json(f"crates/{encoded_package}/{encoded_version}")
    release = metadata.get("version", {})
    if release.get("crate") != package or release.get("num") != version:
        raise ValueError(f"unexpected crates.io release response for {package} {version}")
    if require_yanked and release.get("yanked") is not True:
        raise ValueError(f"crates.io does not mark {package} {version} as yanked")
    expected = release.get("checksum")
    if not isinstance(expected, str) or not re.fullmatch(r"[0-9a-f]{64}", expected):
        raise ValueError(f"missing crates.io checksum for {package} {version}")
    request = Request(
        f"https://static.crates.io/crates/{encoded_package}/"
        f"{encoded_package}-{encoded_version}.crate",
        headers={"User-Agent": "zakura-common-semver-ci (github.com/zakura-core/common)"},
    )
    with urlopen(request, timeout=60) as response:
        archive = response.read(MAX_CRATE_BYTES + 1)
    if len(archive) > MAX_CRATE_BYTES:
        raise ValueError(f"registry archive is too large for {package} {version}")
    if hashlib.sha256(archive).hexdigest() != expected:
        raise ValueError(f"registry checksum mismatch for {package} {version}")
    return archive


def extract_registry_crate(archive_bytes, destination, package, version):
    """Safely extract one checksum-verified registry archive."""
    prefix = f"{package}-{version}"
    try:
        with tarfile.open(fileobj=io.BytesIO(archive_bytes), mode="r:gz") as archive:
            members = archive.getmembers()
            for member in members:
                parts = Path(member.name).parts
                if (
                    not parts
                    or parts[0] != prefix
                    or ".." in parts
                    or not (member.isfile() or member.isdir())
                ):
                    raise ValueError(
                        f"unsafe registry archive entry for {package} {version}"
                    )
            archive.extractall(destination, members=members, filter="data")
    except tarfile.TarError as error:
        raise ValueError(f"invalid registry archive for {package} {version}") from error
    source = destination / prefix
    if not (source / "Cargo.toml").is_file():
        raise ValueError(f"registry package {package} {version} has no Cargo.toml")
    return source


@contextmanager
def patch_yanked_dependency(package, version, base_environment=None):
    """Make Cargo resolve one yanked crate to its exact published source."""
    archive_bytes = download_registry_crate(package, version, require_yanked=True)
    prefix = f"{package}-{version}"
    with tempfile.TemporaryDirectory(prefix=f"{prefix}-") as directory:
        destination = Path(directory)
        source = extract_registry_crate(
            archive_bytes, destination, package, version
        ).resolve()
        environment = (
            os.environ.copy()
            if base_environment is None
            else base_environment.copy()
        )
        real_cargo = shutil.which("cargo", path=environment.get("PATH"))
        if real_cargo is None:
            raise OSError("cargo is not on PATH")
        wrapper_directory = destination / "bin"
        wrapper_directory.mkdir()
        wrapper = wrapper_directory / "cargo"
        config = f"patch.crates-io.{package}.path={json.dumps(str(source))}"
        wrapper.write_text(
            "#!/bin/sh\n"
            "for argument do\n"
            "    case \"$argument\" in\n"
            "        *target/semver-checks/registry-*)\n"
            f"            exec {shlex.quote(real_cargo)} --config "
            f"{shlex.quote(config)} \"$@\"\n"
            "            ;;\n"
            "    esac\n"
            "done\n"
            f"exec {shlex.quote(real_cargo)} \"$@\"\n"
        )
        wrapper.chmod(0o755)
        environment["PATH"] = os.pathsep.join(
            [str(wrapper_directory), environment.get("PATH", "")]
        )
        environment["CARGO"] = str(wrapper)
        yield environment


def load_ignore_list(path):
    """Require an exact package, feature, and nonempty reason for each entry."""
    policy = json.loads(path.read_text())
    if not isinstance(policy, dict):
        raise ValueError("SemVer ignore list must be an object")
    for package, features in policy.items():
        if not package or not isinstance(features, dict):
            raise ValueError(f"invalid ignore-list entries for {package!r}")
        for feature, reason in features.items():
            if not feature or not isinstance(reason, str) or not reason.strip():
                raise ValueError(f"missing reason for {package}/{feature}")
    return policy


def ignored_removals(package, report, ignored):
    """Ignore only a complete report whose sole failure is listed feature names.

    There is no stable structured report. Cross-check the failure count and
    summary, and reject unknown finding text. Warning sections are irrelevant.
    """
    checking = re.findall(
        r"^\s*Checking (\S+) v\S+ -> v\S+ \((\w+) change\)$", report, re.M
    )
    failures = re.findall(r"^--- failure (\S+): .* ---$", report, re.M)
    counts = re.findall(
        r"^\s*Checked \[[^\]\n]+\] \d+ checks: \d+ pass, (\d+) fail, \d+ warn, \d+ skip$",
        report,
        re.M,
    )
    summary = (
        "Summary semver requires new major version: 1 major and 0 minor checks failed"
    )
    footer = r"Finished \[[^\]\n]+\] " + re.escape(package)
    if len(checking) != 1 or len(counts) != 1 or int(counts[0]) != len(failures):
        raise ValueError("missing or inconsistent check results")
    if checking[0] != (package, "minor") or failures != ["feature_missing"]:
        return []
    if re.findall(r"^[ \t]*(Summary .*)$", report, re.M) != [summary]:
        raise ValueError("unexpected failure summary")
    if not re.fullmatch(footer, report.rstrip().splitlines()[-1].strip()):
        raise ValueError("missing report footer")

    body = report.split("--- failure feature_missing:", 1)[1]
    body = re.split(r"^--- warning \S+: .* ---$", body, flags=re.M)[0]
    parts = body.split("Failed in:\n")
    if len(parts) != 2:
        raise ValueError("missing feature findings")
    # Status lines use stderr and may arrive between stdout findings.
    findings = re.sub(
        r"^[ \t]*(?:"
        + re.escape(summary)
        + "|"
        + footer
        + r"|Warning produced \d+ major and \d+ minor level warnings"
        + r"|produced warnings suggest new (?:major|minor) version)\n?",
        "",
        parts[1],
        flags=re.M,
    )
    lines = [line.strip() for line in findings.splitlines() if line.strip()]
    features = re.findall(
        r"^\s*feature (\S+) in the package's Cargo.toml$", findings, re.M
    )
    if not features or len(features) != len(lines):
        raise ValueError("unrecognized feature findings")
    return features if set(features).issubset(ignored) else []


def check_result(package, status, report, ignored):
    """Override only exit 100, which denotes completed, denied semver checks."""
    if status != 100 or not ignored:
        return status
    try:
        ignored_removal_names = ignored_removals(package, report, ignored)
    except ValueError as error:
        print(
            f"SemVer report format not recognized: {error}. Check the tool version above.",
            file=sys.stderr,
        )
        return status
    if not ignored_removal_names:
        print(
            "SemVer failure is not covered by the feature-removal ignore list.",
            file=sys.stderr,
        )
        return status
    for feature in ignored_removal_names:
        print(
            f"Ignored minor-release removal: {package}/{feature}: {ignored[feature]}"
        )
    return 0


def run_checker(command, root, environment=None):
    """Stream one cargo-semver-checks invocation and retain its report."""
    # Keep Cargo in the foreground process group. CI owns the job timeout and
    # cancellation, and a local Ctrl-C reaches Cargo and its compiler children.
    with subprocess.Popen(
        command,
        cwd=root,
        env=environment,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
    ) as process:
        report = []
        for line in process.stdout:
            print(line, end="", flush=True)
            report.append(line)
        return process.wait(), "".join(report)


def checker_command(args, standalone=False):
    """Build the configured cargo-semver-checks command."""
    command = ["cargo-semver-checks"] if standalone else ["cargo", "semver-checks"]
    command.extend(["--package", args.package, "--color", "never"])
    if args.baseline_version:
        command.extend(["--baseline-version", args.baseline_version])
    if args.default_features:
        command.append("--default-features")
    return command


def main():
    """Stream the checker log and apply policy to its completed report."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", required=True)
    parser.add_argument("--baseline-version")
    parser.add_argument("--default-features", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    policy = load_ignore_list(root / IGNORE_LIST)
    if not args.baseline_version and not has_registry_baseline(args.package):
        print(f"Initial release: {args.package} has no crates.io baseline to compare.")
        return 0
    subprocess.run(["cargo", "semver-checks", "--version"], cwd=root, check=True)
    status, report = run_checker(checker_command(args), root)
    environment = None
    patched = set()
    with ExitStack() as patches:
        while (dependency := yanked_dependency(status, report)) is not None:
            if dependency in patched:
                package, version = dependency
                raise ValueError(
                    f"yanked dependency {package} {version} remained unresolved"
                )
            if len(patched) == MAX_YANKED_PATCHES:
                raise ValueError("too many yanked dependencies in registry baseline")
            patched.add(dependency)
            package, version = dependency
            print(
                f"Registry baseline depends on yanked {package} {version}; retrying "
                "with its checksum-verified published source.",
                file=sys.stderr,
            )
            environment = patches.enter_context(
                patch_yanked_dependency(package, version, environment)
            )
            status, report = run_checker(
                checker_command(args, standalone=True), root, environment
            )
    return check_result(
        args.package, status, report, policy.get(args.package, {})
    )


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Semver check failed: {error}")
    except KeyboardInterrupt:
        sys.exit(130)

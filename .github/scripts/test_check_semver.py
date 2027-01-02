#!/usr/bin/env python3
"""Regression tests for the SemVer feature-removal ignore list."""

import contextlib
import hashlib
import io
import json
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import MagicMock, patch
from urllib.error import HTTPError, URLError

import check_semver


# cargo-semver-checks 0.50.0 output, with descriptive boilerplate abbreviated.
REPORT = """    Checking zakura-primitives v1.2.0 -> v1.3.0-alpha.1 (minor change)
     Checked [   0.168s] 196 checks: 195 pass, 1 fail, 0 warn, 58 skip
--- failure feature_missing: package feature removed or renamed ---
Description:
A feature has been removed from this package's Cargo.toml.
Failed in:
  feature zip-233 in the package's Cargo.toml
     Summary semver requires new major version: 1 major and 0 minor checks failed
    Finished [  46.700s] zakura-primitives
"""
IGNORED = {"zip-233": "Ignored unused feature removal."}
YANKED_REPORT = """error: `cargo metadata` exited with an error:
error: failed to select a version for the requirement `zakura-sensei = "^0.2.0-rc.1"`
  version 0.2.0-rc.1 is yanked
  required by package `zakura-orchard v7.0.0`
    ... which satisfies dependency `orchard = "^7.0.0"` of package `zakura-keys v7.0.0`
"""
YANKED_BENTO_REPORT = YANKED_REPORT.replace(
    "zakura-sensei", "zakura-bento"
).replace("0.2.0-rc.1", "0.1.0")


def crate_archive(package, version, files):
    output = io.BytesIO()
    with tarfile.open(fileobj=output, mode="w:gz") as archive:
        for name, contents in files.items():
            contents = contents.encode()
            member = tarfile.TarInfo(f"{package}-{version}/{name}")
            member.size = len(contents)
            archive.addfile(member, io.BytesIO(contents))
    return output.getvalue()


class SemverPolicyTest(unittest.TestCase):
    def test_initial_release_and_explicit_baseline_selection(self):
        for exists, baseline, expected in [
            (False, [], 0),
            (True, [], 100),
            (False, ["--baseline-version", "2.1.0"], 100),
        ]:
            with self.subTest(exists=exists, baseline=baseline):
                process = MagicMock()
                process.__enter__.return_value.stdout = iter([REPORT])
                process.__enter__.return_value.wait.return_value = 100
                with (
                    patch.object(check_semver.sys, "argv", [
                        "check_semver.py", "--package", "zakura-reddsa", *baseline,
                    ]),
                    patch.object(
                        check_semver, "has_registry_baseline", return_value=exists,
                    ) as lookup,
                    patch.object(check_semver.subprocess, "run"),
                    patch.object(
                        check_semver.subprocess, "Popen", return_value=process,
                    ) as checker,
                    contextlib.redirect_stdout(io.StringIO()),
                ):
                    self.assertEqual(check_semver.main(), expected)
                if baseline:
                    lookup.assert_not_called()
                    self.assertIn("--baseline-version", checker.call_args.args[0])
                elif not exists:
                    checker.assert_not_called()
                else:
                    checker.assert_called_once()

    def test_registry_baseline_exists(self):
        response = contextlib.nullcontext(
            io.StringIO('{"crate": {"id": "zakura-reddsa"}}')
        )
        with patch.object(check_semver, "urlopen", return_value=response) as fetch:
            self.assertTrue(check_semver.has_registry_baseline("zakura-reddsa"))
        request = fetch.call_args.args[0]
        self.assertEqual(request.full_url, "https://crates.io/api/v1/crates/zakura-reddsa")
        self.assertEqual(fetch.call_args.kwargs["timeout"], 30)

    def test_only_registry_not_found_skips_initial_release(self):
        error = HTTPError("https://crates.io", 404, "Not Found", {}, None)
        with patch.object(check_semver, "urlopen", side_effect=error):
            self.assertFalse(check_semver.has_registry_baseline("zakura-reddsa-frost"))
        for code, attempts in [(403, 1), (429, 5), (500, 5), (503, 5)]:
            with self.subTest(code=code):
                error = HTTPError("https://crates.io", code, "Unavailable", {}, None)
                with (
                    patch.object(check_semver, "urlopen", side_effect=error) as fetch,
                    patch.object(check_semver.time, "sleep"),
                    contextlib.redirect_stderr(io.StringIO()),
                    self.assertRaises(HTTPError),
                ):
                    check_semver.has_registry_baseline("zakura-reddsa")
                self.assertEqual(fetch.call_count, attempts)
        for error in [URLError("offline"), TimeoutError("timeout")]:
            with (
                patch.object(check_semver, "urlopen", side_effect=error),
                self.assertRaises(type(error)),
            ):
                check_semver.has_registry_baseline("zakura-reddsa")

    def test_transient_registry_errors_are_retried(self):
        response = contextlib.nullcontext(
            io.StringIO('{"crate": {"id": "zakura-proofs"}}')
        )
        limited = HTTPError(
            "https://crates.io", 429, "Too Many Requests", {"Retry-After": "7"}, None
        )
        unavailable = HTTPError("https://crates.io", 503, "Unavailable", {}, None)
        with (
            patch.object(
                check_semver, "urlopen", side_effect=[limited, unavailable, response]
            ) as fetch,
            patch.object(check_semver.time, "sleep") as sleep,
            contextlib.redirect_stderr(io.StringIO()),
        ):
            self.assertTrue(check_semver.has_registry_baseline("zakura-proofs"))
        self.assertEqual(fetch.call_count, 3)
        self.assertEqual([c.args[0] for c in sleep.call_args_list], [7, 2])

    def test_malformed_registry_response_fails(self):
        for contents in ["broken JSON", "{}", '{"crate": {"id": "another-crate"}}']:
            with (
                self.subTest(contents=contents),
                patch.object(
                    check_semver, "urlopen",
                    return_value=contextlib.nullcontext(io.StringIO(contents)),
                ),
                self.assertRaises(ValueError),
            ):
                check_semver.has_registry_baseline("zakura-reddsa")

    def test_yanked_dependency_is_identified_exactly(self):
        self.assertEqual(
            check_semver.yanked_dependency(101, YANKED_REPORT),
            ("zakura-sensei", "0.2.0-rc.1"),
        )
        for status, report in [
            (100, YANKED_REPORT),
            (101, YANKED_REPORT.replace(" is yanked", " is unavailable")),
            (101, YANKED_REPORT.replace("cargo metadata", "cargo rustdoc")),
        ]:
            with self.subTest(status=status, report=report):
                self.assertIsNone(check_semver.yanked_dependency(status, report))
        with self.assertRaises(ValueError):
            check_semver.yanked_dependency(
                101, YANKED_REPORT + YANKED_REPORT.replace("sensei", "another")
            )

    def test_yanked_dependency_patch_uses_verified_published_source(self):
        package = "zakura-sensei"
        version = "0.2.0-rc.1"
        archive = crate_archive(
            package,
            version,
            {"Cargo.toml": "[package]\nname = \"zakura-sensei\"\n"},
        )
        metadata = {
            "version": {
                "crate": package,
                "num": version,
                "checksum": hashlib.sha256(archive).hexdigest(),
                "yanked": True,
            }
        }
        responses = [
            contextlib.nullcontext(io.StringIO(json.dumps(metadata))),
            contextlib.nullcontext(io.BytesIO(archive)),
        ]
        with (
            patch.object(check_semver, "urlopen", side_effect=responses) as fetch,
            patch.object(check_semver.shutil, "which", return_value="/real/cargo"),
            check_semver.patch_yanked_dependency(package, version) as environment,
        ):
            wrapper = Path(environment["PATH"].split(check_semver.os.pathsep)[0]) / "cargo"
            script = wrapper.read_text()
            self.assertIn("*target/semver-checks/registry-*", script)
            self.assertIn("exec /real/cargo --config", script)
            self.assertTrue(script.rstrip().endswith('exec /real/cargo "$@"'))
            self.assertIn(f"patch.crates-io.{package}.path=", script)
            self.assertEqual(environment["CARGO"], str(wrapper))
            source = wrapper.parents[1] / f"{package}-{version}" / "Cargo.toml"
            self.assertTrue(source.is_file())
        self.assertIn(
            f"/api/v1/crates/{package}/{version}",
            fetch.call_args_list[0].args[0].full_url,
        )
        self.assertEqual(
            fetch.call_args_list[1].args[0].full_url,
            f"https://static.crates.io/crates/{package}/{package}-{version}.crate",
        )

    def test_yanked_dependency_patch_rejects_bad_archives(self):
        package = "zakura-sensei"
        version = "0.2.0-rc.1"
        complete = crate_archive(package, version, {"Cargo.toml": "[package]"})
        without_manifest = crate_archive(package, version, {"README.md": "missing"})
        cases = [
            (complete, "0" * 64, True, "checksum mismatch"),
            (
                without_manifest,
                hashlib.sha256(without_manifest).hexdigest(),
                True,
                "has no Cargo.toml",
            ),
            (
                complete,
                hashlib.sha256(complete).hexdigest(),
                False,
                "does not mark .* as yanked",
            ),
        ]
        for archive, checksum, yanked, message in cases:
            metadata = {
                "version": {
                    "crate": package,
                    "num": version,
                    "checksum": checksum,
                    "yanked": yanked,
                }
            }
            responses = [
                contextlib.nullcontext(io.StringIO(json.dumps(metadata))),
                contextlib.nullcontext(io.BytesIO(archive)),
            ]
            with (
                self.subTest(message=message),
                patch.object(check_semver, "urlopen", side_effect=responses),
                self.assertRaisesRegex(ValueError, message),
            ):
                with check_semver.patch_yanked_dependency(package, version):
                    pass

    def test_yanked_registry_dependency_retries_from_published_source(self):
        first_environment = {"PATH": "first-patch"}
        second_environment = {"PATH": "second-patch"}
        with (
            patch.object(check_semver.sys, "argv", [
                "check_semver.py", "--package", "zakura-keys", "--default-features",
            ]),
            patch.object(check_semver, "has_registry_baseline", return_value=True),
            patch.object(check_semver.subprocess, "run"),
            patch.object(
                check_semver,
                "run_checker",
                side_effect=[
                    (101, YANKED_REPORT),
                    (101, YANKED_BENTO_REPORT),
                    (0, "completed"),
                ],
            ) as checker,
            patch.object(
                check_semver,
                "patch_yanked_dependency",
                side_effect=[
                    contextlib.nullcontext(first_environment),
                    contextlib.nullcontext(second_environment),
                ],
            ) as dependency_patch,
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            self.assertEqual(check_semver.main(), 0)
        self.assertEqual(
            [call.args for call in dependency_patch.call_args_list],
            [
                ("zakura-sensei", "0.2.0-rc.1", None),
                ("zakura-bento", "0.1.0", first_environment),
            ],
        )
        first, second, third = checker.call_args_list
        self.assertEqual(first.args[0][2:], second.args[0][1:])
        self.assertEqual(second.args[0], third.args[0])
        self.assertEqual(second.args[0][0], "cargo-semver-checks")
        self.assertEqual(second.args[2], first_environment)
        self.assertEqual(third.args[2], second_environment)

    def check(self, report=REPORT, status=100, ignored=IGNORED):
        with (
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()) as errors,
        ):
            result = check_semver.check_result(
                "zakura-primitives", status, report, ignored
            )
        return result, errors.getvalue()

    def test_ignored_removals_and_failures(self):
        extra = REPORT.replace(
            "     Summary",
            "  feature multicore in the package's Cargo.toml\n     Summary",
        )
        cases = [
            (REPORT, IGNORED, 0),
            (REPORT.replace("1.3.0-alpha.1", "1.3.0"), IGNORED, 0),
            (REPORT, {}, 100),
            (REPORT, {"zip-23": "Typo"}, 100),
            (extra, IGNORED, 100),
            (extra, {**IGNORED, "multicore": "Ignored"}, 0),
            (REPORT.replace("zakura-primitives", "another-crate"), IGNORED, 100),
            (REPORT.replace("minor change", "patch change"), IGNORED, 100),
            (REPORT.replace("minor change", "no change"), IGNORED, 100),
            (REPORT.replace("feature_missing", "function_missing"), IGNORED, 100),
        ]
        for report, ignored, expected in cases:
            with self.subTest(report=report, ignored=ignored):
                self.assertEqual(self.check(report, ignored=ignored)[0], expected)
        for status in [0, 1, 101]:
            self.assertEqual(self.check(status=status)[0], status)

    def test_warnings_and_interleaved_status_lines(self):
        warning = "--- warning function_must_use_added: function is now must_use ---\nFailed in:\n  function example\n"
        report = REPORT.replace(
            "195 pass, 1 fail, 0 warn", "194 pass, 1 fail, 1 warn"
        ).replace("     Summary", warning + "     Summary")
        self.assertEqual(self.check(report)[0], 0)
        self.assertEqual(
            self.check(report.replace("feature zip-233", "feature multicore"))[0], 100
        )
        self.assertEqual(
            self.check(
                report.replace("--- warning", "--- failure")
                .replace("1 fail", "2 fail")
                .replace("1 major and", "2 major and")
            )[0],
            100,
        )
        summary = next(line for line in REPORT.splitlines(True) if "Summary" in line)
        self.assertEqual(
            self.check(
                REPORT.replace(summary, "").replace("  feature", summary + "  feature")
            )[0],
            0,
        )

    def test_unknown_reports_fail_with_distinct_diagnostic(self):
        for report in [
            REPORT.replace("1 fail", "2 fail"),
            REPORT.replace("1 major and", "2 major and"),
            REPORT.replace("Failed in:", "Findings:"),
            REPORT.replace("  feature zip-233 in the package's Cargo.toml\n", ""),
            REPORT.replace("  feature zip-233", "  unexpected feature zip-233"),
            REPORT.replace("     Summary", "  field example removed\n     Summary"),
            REPORT.rsplit("    Finished", 1)[0],
            REPORT + "error: incomplete check\n",
            REPORT + REPORT,
        ]:
            with self.subTest(report=report):
                status, error = self.check(report)
                self.assertEqual(status, 100)
                self.assertIn("report format not recognized", error)
        self.assertIn(
            "not covered", self.check(REPORT.replace("zip-233", "multicore"))[1]
        )

    def test_policy_validation_including_empty_ignore_list(self):
        check_semver.load_ignore_list(
            Path(__file__).resolve().parents[2] / check_semver.IGNORE_LIST
        )
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "policy.json"
            for contents in [
                "{}",
                '{"crate": {}}',
                '{"crate": {"feature": "Ignored"}}',
            ]:
                path.write_text(contents)
                check_semver.load_ignore_list(path)
            for contents in [
                "[]",
                '{"crate": []}',
                '{"crate": {"feature": ""}}',
                '{"crate": {"feature": 1}}',
            ]:
                with self.subTest(contents=contents), self.assertRaises(ValueError):
                    path.write_text(contents)
                    check_semver.load_ignore_list(path)


if __name__ == "__main__":
    unittest.main()

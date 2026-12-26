#!/usr/bin/env python3
"""Check who can publish Common crates and where the workflow can run."""

import argparse
import json
import os
import subprocess
import sys

REPOSITORY = "zakura-core/common"
PUBLISHERS = {"p0mvn", "ebfull", "czarcas7ic", "ValarDragon"}


def require_publisher(actor, triggering_actor):
    # GitHub retains the original actor's privileges when another user reruns a job.
    if actor not in PUBLISHERS or triggering_actor not in PUBLISHERS:
        raise ValueError("Only release maintainers can start or rerun a publication.")


def gh_pages(endpoint):
    return json.loads(subprocess.check_output(
        ["gh", "api", "--paginate", "--slurp", endpoint], text=True))


def require_environment(repository):
    if repository != REPOSITORY:
        raise ValueError("Release environment requires zakura-core/common.")
    endpoint = f"repos/{repository}/environments/crates-io"
    environment = gh_pages(endpoint)[0]
    policy = environment.get("deployment_branch_policy") or {}
    branches = [branch for page in gh_pages(endpoint + "/deployment-branch-policies?per_page=100")
                for branch in page["branch_policies"]]
    valid = (environment.get("can_admins_bypass") is False
             and any(rule["type"] == "branch_policy" for rule in environment["protection_rules"])
             and policy == {"protected_branches": False, "custom_branch_policies": True}
             and [(b["name"], b["type"]) for b in branches] == [("main", "branch")])
    if not valid:
        raise ValueError("Configure crates-io for the main branch only and disable administrator bypass.")
    print("Required release environment protections confirmed.")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True)
    parser.add_argument("--mode", choices=("verify", "publish"), required=True)
    args = parser.parse_args(argv)
    try:
        if args.mode == "publish":
            require_publisher(os.environ.get("GITHUB_ACTOR"), os.environ.get("GITHUB_TRIGGERING_ACTOR"))
        require_environment(args.repository)
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError) as error:
        print(f"Release environment check failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

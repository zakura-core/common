#!/usr/bin/env python3
"""Verify the GitHub environment protections required for Common crate publication."""

import argparse
import json
import subprocess
import sys

REPOSITORY = "zakura-core/common"


def gh_pages(endpoint):
    return json.loads(subprocess.check_output(
        ["gh", "api", "--paginate", "--slurp", endpoint], text=True))


def require_environment(repository):
    if repository != REPOSITORY:
        raise ValueError("Release environment requires zakura-core/common.")
    endpoint = f"repos/{repository}/environments/crates-io"
    environment = gh_pages(endpoint)[0]
    rules = environment["protection_rules"]
    reviewers = [r for r in rules if r["type"] == "required_reviewers"]
    policy = environment.get("deployment_branch_policy") or {}
    branches = [branch for page in gh_pages(endpoint + "/deployment-branch-policies?per_page=100")
                for branch in page["branch_policies"]]
    valid = (environment.get("can_admins_bypass") is False
             and len(reviewers) == 1 and reviewers[0].get("prevent_self_review") is False
             and [(r["type"], r["reviewer"]["login"]) for r in reviewers[0]["reviewers"]] == [("User", "ebfull")]
             and policy == {"protected_branches": False, "custom_branch_policies": True}
             and [(b["name"], b["type"]) for b in branches] == [("main", "branch")])
    if not valid:
        raise ValueError("Configure crates-io for main only, ebfull approval, self approval allowed, and no admin bypass.")
    print("Required release environment protections confirmed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True)
    args = parser.parse_args()
    try:
        require_environment(args.repository)
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError) as error:
        print(f"Release environment check failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

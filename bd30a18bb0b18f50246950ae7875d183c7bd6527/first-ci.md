# P6.6 first CI deployment preflight

**NOT READY to merge.** This is a read-only assessment of `FilSid/LeanGeometry`. No PR, hosted run, comment, setting change, push or build was initiated.

## Snapshot

GitHub branch and compare APIs agree with local Git. The proposed head is `2eec32e617d0ad7977b848c3fe5435e3ebd61aef`. The base and merge base are `2b22c85444be823e052204b37bd1d9298de13c69`. There are 127 commits ahead, zero behind and 287 changed paths (116 added, 171 modified). GitHub showed no open PR, run or check for the head. [Main's successful run](https://github.com/FilSid/LeanGeometry/actions/runs/50037076327) used the previous workflow.

[Effective branch rules](https://api.github.com/repos/FilSid/LeanGeometry/rules/branches/main) and [active ruleset 28813586](https://api.github.com/repos/FilSid/LeanGeometry/rulesets/28813586) require a PR and `check` from GitHub Actions app 15368. They block deletion and non-fast-forward pushes, list no bypass actors, require zero GitHub approvals and leave last-push approval off. Strict up-to-date checks are off. Recheck the base immediately before merging. The classic protection and Actions permission endpoints returned HTTP 403.

## Local checks

- `actionlint` 1.7.9, 46 focused Python tests covering CI and reports, six pipeline pure tests and six shell checks of the aggregate result passed.
- The base lacks both `scripts/ci_scope.py` and `scripts/pr_certificate.py`. Replaying the actual planning shell selected two runners, one for root and one for KAWA followed by QinBridge under its own lock. The first PR checker runs from the proposed test merge with read permissions and a warning. Independently inspect the workflow, checker, imports and evidence. The required check name and app alone cannot establish which code ran. See `.github/workflows/lean.yml` lines 31–52, 72–93 and 161–224.
- Offline collection from the actual paths over three simulated API pages rejected incomplete project coverage. Without reports, both the collector and `python3 -B scripts/check_contribution.py --base origin/main` rejected missing main and Starter evidence. 58 paths trigger main review, three trigger Starter and 226 trigger neither. The affected papers still require verification. The Starter needs its own downstream checks, Mathlib-only run and combined log. CI validates reported digests without fetching logs. Check the full claim list, independence, source fidelity and logs manually. Evidence at `f0cbe21` for this head covers editorial and regression work only.

## Hosted verification still required

1. After authorization and exact-head acceptance, open the PR against main. Confirm the initial run and missing-link behavior. Post each complete report in a separate comment on this PR, link the package log and add all plain `Claim:` and `Certificate:` lines in one description edit. Verify a fresh `edited` run at the same head. Per-ref concurrency can cancel an earlier run. Comment edits alone do not trigger CI.
2. Check the latest run ID and attempt, plan, both runners, three projects, audits, bootstrap warning, API access, successful `check` and uploaded `pr-certificate-<head>-<attempt>`. Preserve `verification.md` and compare the archived normalized comment text and digests with live evidence. The collector rereads PR metadata, not each comment.
3. Verify the tested merge SHA and its ordered parents against the current base and head. The bootstrap selector skips parent validation. The collector records `GITHUB_SHA` without independently validating it. Recompute on base drift and reissue evidence after any head change. After an authorized merge verify the actual main SHA, tree and separate push run. A main push runs no PR collector. Later authorized fork tests should cover the base checker, prose-only skip and stale reports after a push.

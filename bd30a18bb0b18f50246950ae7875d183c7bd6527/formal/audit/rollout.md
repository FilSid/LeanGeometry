# Independent review of the first CI deployment

**No blocking code defect found in the reviewed path. Merge remains pending hosted evidence and maintainer review.** I inspected local Git objects for [the proposed head](https://github.com/FilSid/LeanGeometry/tree/bd30a18bb0b18f50246950ae7875d183c7bd6527) against [main and merge base](https://github.com/FilSid/LeanGeometry/tree/2b22c85444be823e052204b37bd1d9298de13c69). The branch is 132 commits ahead and zero behind. This static review makes no mathematical verdict and includes no live GitHub query or Lean run.

## What runs

The archived preflight covered `2eec32e`. The next five commits touched 11 files and preserved the same 287 changed paths against main. Only `4bf8d30` changed acceptance code. It removed an unused constant and consolidated both PR identity reads, retaining the final body comparison and adding a target-repository drift test.

Main still has the older root-only `check` job. Both the selector and collector are absent there. On the [proposed workflow](https://github.com/FilSid/LeanGeometry/blob/bd30a18bb0b18f50246950ae7875d183c7bd6527/.github/workflows/lean.yml#L31-L224), bootstrap selects root and both tracked paper projects. KAWA and QinBridge have identical toolchains and all nine parent lock entries occur among the child's eleven. Expect two build runners. KAWA must finish before QinBridge runs under its own lock. Both run independent clients and audit table comparisons. The aggregate requires a successful plan and matrix, permitting a skipped matrix only for empty scope.

The first PR into main runs the proposed test merge's collector and its imports (`acceptance`, `ci_scope`, `package_evidence`) with a warning. Later runs prefer the base checker. All checkouts disable persisted credentials. Jobs request contents read, with pull requests read added to the separate aggregate job. The workflow itself comes from the proposed merge. A check name and app ID alone cannot establish which code ran.

## Evidence coverage

I counted 58 main paths, three Starter inputs and 226 paths without automatic report requirements. Paper changes select verification without changing paper Lean sources, stdin clients or pins. The 27 planned imports cover 107 distinct targets. The 102 explicit new library names match the public declarations after accounting for moves. The other targets are the existing local instance `CovariantDerivative.trivial_contMDiff` and four upstream uses bound to their imports.

The [local issuer](https://github.com/FilSid/LeanGeometry/blob/bd30a18bb0b18f50246950ae7875d183c7bd6527/scripts/acceptance.py#L271-L299) checks the clean revision, shares strict build, test and axiom checks within a batch, and runs each public client separately. Check the provenance of ignored build products separately.

The [collector](https://github.com/FilSid/LeanGeometry/blob/bd30a18bb0b18f50246950ae7875d183c7bd6527/scripts/pr_certificate.py#L78-L215) checks the open PR, head, base, target repository and branch twice. It checks file counts, project coverage, same-PR comment links, unsigned records and declared names. It cannot detect omitted claims, authenticate reviewers, replay Lean or fetch logs. Verify all 107 targets, source comparisons and clients independently. Check Starter's downstream build, tests, client, axioms and Mathlib-only run against the original combined log and digest.

## Hosted checks before merge

1. Reconfirm the required PR and `check` from GitHub Actions (app 15368 in the earlier snapshot), bypass settings and current base. Bootstrap skips parent validation and records the supplied merge SHA. For this pair expect parents `2b22c85` then `bd30a18` and tree `b0ecbc1d9922c04fa1ab81e1050a1fd1523f315e`.
2. PR events are opened, synchronize, reopened and edited. Comment edits alone do not trigger CI. Check the latest run and attempt after adding evidence links to the description. Earlier runs can be cancelled. Verify the bootstrap warning, API reads, three project results and successful aggregate.
3. Compare `verification.md` and each archived comment in `pr-certificate-<head>-<attempt>` to live evidence after CRLF normalization and outer whitespace stripping. Comments are read once. Recheck after drift and reissue reports after a head change. After merge, verify the actual main commit, tree and push run separately. Pushes to main omit PR collection.

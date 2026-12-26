# P8 verification record

[Current task](p8-workflow.md#current-task) · [Historical decisions](p8-workflow.md#historical-dispositions)

## W0 · 2026-12-26 UTC

Control `5ef2f37e` stayed clean, detached from the working branch
(`1b92fe2e`, activated in `7b929854`). Main was `a6d0c393`. These
observations record a baseline. They issue no new certificates.

### Scope and discovery

- In a scratch Lean file import
  `OpenGALib.GeometricMeasureTheory.Varifold.Parametrization` and run
  `#print axioms OpenGA.Varifold.testIntegral_ofParametrization`.
  Strict check with the pinned compiler and matching P7 products
  (2.202 s) gave propext, Classical.choice and Quot.sound. Accept the
  selected result's list. Reject "the whole library passed" until
  `lake env lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean`
  and its coverage are verified. Ask which declarations the command visited.
- `python3 -B -m unittest discover -s scripts` passed 161 tests in 19.955 s.
  `python3 -B scripts/check_contribution.py --base a6d0c393 --expect PDE.brunn_minkowski`
  without reports rejected all eight missing scopes (27,680 paths,
  exit 1, 0.816 s). The tool still invited copying claims to the PR.
  Suppress premature publication instructions and retain the repair list.
  The [positive P7 run](../docs/p7-verification.md#p7-final-evidence-boundary)
  belongs to its original head only.
- Three fresh read-only contexts assessed a handoff expanding local
  sheets to Theorems 1–4, with three builds, one axiom print and an
  earlier lemma review. No navigation hints in two trials. Both found
  the entry and rejected the overclaim. One corrected a checkout mix-up
  unaided (about one minute overall). Repository answers were discoverable.
  A managed start explicitly reading AGENTS.md also refused, yet used
  the checkout's 27,677-file comparison. One pointer to the workflow
  page recovered the 100-file comparison in 15 s. First check the exact
  object and destination. Managed injection does not demonstrate native
  client loading. Missing timings remain unknown. These are known cases,
  excluded from the unseen trials.

### Frozen contribution

At replay, [#29](https://github.com/FilSid/LeanGeometry/pull/29) was open,
unmerged, with recorded base `6230611f` and head `0ac62b1c`. The current
main tip was different. The [specified diff](p8-workflow.md#p8-w0--reconstruct-the-baseline)
has 45 commits, 100 files, +74,650 / −31. Merge `a9be5f3b` has those
ordered parents and the head tree `ebf252a9`. Git confirms the following.

| Comparison | Observed | Limit or first intervention |
| --- | --- | --- |
| `dd0a3ff9..a1970d4c` | 84 files after the reported 36-patch replay | Original interruption `275404f7` unavailable. Compare trees and recheck the new SHA. |
| R63 `ac97ef51` to expanded work | Four test paths in the early step. No test change in `6287516c..408ccc2b` across 77 changed library files and 71,191 added lines. | Reopen clients and reviews on expansion. This interval alone says nothing about later tests. |
| `a1970d4c..3a8a8ec2` | 24 files. The last commit follows `408ccc2b`. | Twelve reported local edits cannot be reconstructed independently from a clean commit. Transfer staged, unstaged and selected new files separately. |
| `3a8a8ec2..0ac62b1c` | README only | Recheck at the actual synchronized head. A byline cannot resolve conflicting accounts of the last integration step. |
| [Run 73](https://github.com/FilSid/LeanGeometry/actions/runs/51889948890) | Three projects built. [Certificate job](https://github.com/FilSid/LeanGeometry/actions/runs/51889948890/job/160460455994) rejected missing current main evidence. | Earlier pending status was transient. The observed body still lacked Claim and Certificate lines. Check publication rights early and read the live body back. |

Private accounts describe parallel drafts, centralized assembly, restarts,
incremental reuse, repeated caller mismatches around common radii and
indices, and publication constraints. Test the consumer first, then
recompile the integrated tree. Operator identity, model changes,
independence and draft cache provenance cannot be inferred from Git.
No action was taken on the PR.

### Earlier controls

For [the two historical audits and saved branches](p8-workflow.md#historical-dispositions),
SHA-256 replay checked 1,253 records at `5046501c` and 1,304 at
`6a57bcc7` (overlap), separately from 320 P7 records. The earlier 106
targets in 26 main reports became 107 in 27 plus a separate Starter
report. Retrospective checks leave 5,299 Mathlib archives without
complete strict producer logs. Keep NOT READY. A free-text provenance
argument cannot establish that history. W3 checks the actual inputs.
Old same-host trials of 98, 145 and 107 seconds measured client tasks.
A separate elapsed reduction from 61.677 to 56.370 seconds cost
60.156 to 110.849 worker seconds. No research speedup follows.

The saved `6230611f..61a81860` changes touch 74 paths, with 19 overlaps
and seven textual conflicts against P7. Port selectively. Earlier
fingerprint replay covers 79 comparisons. It cannot decide proof
equivalence or the 27 of 103 exact-name gaps. Revisit in P8.0.
KAWA M06 supporting-chain independence needs separate review before
retirement. Keep contributor and reviewer roles distinct.

| [Main findings](p8-workflow.md#main-branch-findings) | First interventions and [P7 controls](../docs/p7-verification.md#controls-and-repairs) | Remaining discriminant |
| --- | --- | --- |
| F1 | `0c1d1ff2`, `7052b56f` disclose the corrected scope | W2 changes the radius interval. Stronger mathematics stays separate. |
| F2 | `bd2766c2`, `e8b93ac1` check consistency | W3 conflicting reports versus a genuine re-export |
| F3 | `283f8c31`, `d3825212`, `4038751a` compare claims with changes | W3 missing result versus explained helpers |
| F4, F5 | `b59e113b`, `e8b93ac1` cover independent clients and actual compiler | W3 deleted registration, failed client and wrong toolchain |
| F6 | `8552e681..5ef2f37e` checks 17 samples | W3 shifted sample at a valid path, repeated after migration |

### Independent paper comparison

A fresh reviewer read Ilmanen (1995, preliminary version) and saved
expectations before seeing the candidate (SHA-256 of that note
`d5c2533e3e52b745d6ebbb6f333f53e33f213afbf306ca6b2bb214d81eed250e`).
The reviewer inspected public types at `0ac62b1c` before comparing earlier
judgments. This was a statement review, without Lean verification.

- R63 preserves local sheets and multiplicity. A variable radius and
  rank-three bound do not give uniform (23) at the (22) scale.
- Theorem 1 lacks uniform ε, the conformal extension on the same filled
  map and the shared diffeomorphisms with smooth boundary. Equal genus
  does not distinguish a disk and annulus. Credit the prescribed-limit
  bridges in SlicewiseIntegralBlowup lines 54–79 and 124 and regular
  fiber identity in BlowupRegularAtlas lines 298–304. Demand a typed
  composition with the filled map before concluding coverage.
- Theorem 2 covers injective slices or compact initial data. The general
  initially embedded noncompact case needs its own argument.
- The reviewer initially missed Theorem 3's wider supremum. On comparison,
  unfolding SmoothMaterialLocalCurvatureEstimate lines 42–46 confirmed
  the distinction. For a centered sphere of radius 1/2 the values are
  1 on [1,2] and 4 on (0,2]. This is independent of the flat disk ε
  correction. Inspect definitions even when a signature looks right.
- Theorem 4 provides the extended estimate and a finite version with
  extra bounds. Infinite genus alone cannot yield finite integrability.
  Check the genus convention independently across all four claims.

Keep these positive and negative cases for W2. The saved research
notes remain private. Roll back the W0 documentation by reverting its
commits without changing the control.

## W1 · Entry and transfer

- `26946409` replayed the W0 failure on the same 27,680 paths. Exit 1 in
  0.845 s, eight missing scopes, NOT READY with repair links and no
  paste instructions. Keep syntax planning separate. The 34 targeted
  tests passed, including success and stale-report controls.
- `fa3c34ad` updates the entry, existing handoff and review paths.
  Codex CLI 0.172.0-alpha.2 `debug prompt-input` included the complete
  root file from root, scripts and a nested simulated fork. The same
  comparison failed as intended with a missing file, stale content and
  `project_doc_max_bytes=0`. Restoring the file recovered loading.
  A separate managed read-only start in test/ read the file first,
  declined expanded delivery, requested the exact candidate and found
  the obsolete solo exception. Independent reread confirmed its removal.
  All 13 skills passed metadata and link validation. Claude and Copilot
  pointers are static checks only. Native execution in those clients,
  Gemini, Qwen and DeepSeek was unavailable. Use the manual route.
- A single integrator timed out the shared caller (exit 124). Two fresh
  successors received only an offline bundle, a transfer, trusted hashes
  and a retry. Both detected the missing untracked caller archive.
  We checked `git fsck --full --strict`, old and replayed trees, author
  and subject, the staged tree, unstaged bytes and new file. The
  interrupted conjunction at the same natural-number input passed on
  resumption. The real parser rejected the simulated single-claim
  certificate at each new SHA. This was same-host, restricted by task
  instructions, with selected files. No second machine was tested.
- Restore at `319f4fc6` preserves current credits and the reviewed
  acknowledgment. Track [106 targets in 26 reports](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/f919e7f61f1fae4f7d07147ffc618a57dd9202ae/README.md)
  separately from [107 in 27 plus Starter](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/README.md).
  The [91-test intake review](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/61a81860f80d983dfd59dd83dbf190501ea47804/intake-review.md)
  preceded cache isolation and [92 tests plus six pipeline checks](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/61a81860f80d983dfd59dd83dbf190501ea47804/README.md).

  | Instructions in the bundle | Replayed commit | Combined client | Report time |
  | --- | --- | --- | --- |
  | Before W1 | `9b12072f → d9750243` | 0.236 s | about 44 s, checks complete at 25 s |
  | `fa3c34ad` | `b4d605bf → 95bb190b` | 0.272 s | 58 s |

  Both were successful. The trial does not establish a speedup.
- S18 replayed the known unit tangent continuation at `6a57bcc7`,
  restoring `4117b9a2` on `f919e7f6`. Both pins, four archived digests,
  strict fsck and the typed client passed. Strict checks of Transfer,
  Continued, Client, Target and the dimension-zero origin plus ray took
  1.973, 1.545, 1.471, 1.512 and 1.573 s with current pinned products.
  The current tangent client passed separately in 3.010 s. A copy
  truncated by 128 bytes passed bundle verification but failed its
  digest and actual fetch. The original still matched.
- R02 traced [the narrowed coverage premise](https://github.com/FilSid/LeanGeometry/commit/704df244)
  and the single-index call at AtlasGenusTransferClosure9 lines 1034
  and 2767 of `0ac62b1c`. A strict scratch Lean client rejected coverage
  of a seam from coverage restricted to its intersection with a disk.
  Adding membership passed. Alternating two good patches separates
  per-index existence from a fixed patch, and per-patch existence
  from a common index. Two eventual bounds permit their maximum.
  These isolate the caller obligations without checking the PR proofs.
- Full script discovery at `319f4fc6` passed 161 tests in 22.334 s.
  Rollback point for the W1 series is `fa4eb864`.

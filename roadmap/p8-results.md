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

## W2 · Source fidelity

At `a122302d` all contributor routes lead to the
[independent review sequence](../docs/acceptance.md#independent-source-review).
A read-only participant applied it to a solo prover without review
permission (defer the freeze), a helper integrator and a reviewer exposed
to the proposed type at startup (replace both). In the clean case they
also required an initial decision before prior reports. The parser
rejected a pending verdict and normalized self-review. It accepted two
distinct labels even when the comparison disclosed early exposure.
Review the actual roles. No name check can establish independence.

A separate context first recorded both obligations on the same natural
input for the calibration `c n = 2*n + 2`. Require `c n = 2*(n+1)` and
`n < c n`. After exposure to three candidates, strict clients accepted
the direct theorem and an equivalent reordered pair using commutativity
and `n+1 ≤ c n`. A third required positive input and returned the formula
and positivity only. The original client failed at zero and at direct
use of the second projection. The formula could imply more by further
proof. The restricted client passed for the narrower advertised result.
These were scratch tests of review order and coverage. No formal verdict
was issued. The W0 paper comparison separately exercised reconciliation
with an earlier objection.

### Ilmanen regressions

At `14dcb1e0`, strict Lean 4.36.0 with matching pinned products
(`lean -j1 -DwarningAsError=true`) passed IlmanenCrossing (11.168 s),
IlmanenUnitComponents (2.587 s), IlmanenSmoothImmersion (2.532 s) and
IlmanenFlow (3.979 s) in test/LeanGeometryTests. The following controls
combine the W0 source-first reading with direct public-type inspection
at `0ac62b1c`. No build or acceptance of that historical PR is implied.

- R63 and 1(ii). Crossing and coincident planes each have two smooth
  sheets and central density two after division by πr². Only the latter
  has one support plane. The raw mass tends to zero. Accept local
  regularity. Check the regular fiber identity on the filled map off Q.
- 1(i). Theorem1BranchedShrinker selects ε inside the blowup data.
  Lean separated an individual bound from a uniform one using the
  unbounded family n ↦ n. A bound depending only on dimension and D
  needs the opposite quantifier order.
- 1 and 1(iii). A continuous proper filling and an unrelated Beltrami
  result leave the same map's conformality and equation at centers open.
  The radial example restricts to |x| on the real axis. Concentration
  alone does not certify branching. A disk and annulus have capped genus
  zero but different boundary counts. Require the same subsequence,
  times and radii for the actual diffeomorphisms and smooth boundary.
- 2. SlicewiseIntegralBlowup preserves a specified limit. Calling
  Theorem2EmbeddedSmoothness at lines 233, 266 or 314 still requires
  selected injectivity, all-time injectivity or compactness, respectively.
  Initial embedding alone supplies none directly. Keep the restricted calls.
- 3 (F1). A strict client importing LeanGeometry.Geometry.Submanifold.CurvatureEstimate
  bounded materialImmersionAreaRatio by `iSup_le` using all positive
  radii through R. Changing only the input to [1,R] failed at the call
  (required 1 ≤ s, available 0 < s). A radius-1/2 sphere in B₂ has
  suprema 1 and 4 respectively for the printed and implemented ranges.
  Reject the printed scope, retain the disclosed version. Independently,
  the flat disk at ε = 13 violates (10). Keep 0 < ε ≤ 1 and disclose
  the twice-capped Euler convention.
- 4. Accept the extended bound in UnrestrictedIntegralCurvature lines
  555–575 with material multiplicity, r⁻², starting time zero allowed
  and upper endpoint T excluded from integration but allowed as t.
  Lean verified that a finite bound forces finiteness and that ⊤ ≤ ⊤
  does not. Retain the finite-genus hypothesis for real integrability.
- (23). QuantitativeComponentGraphs line 328 gives a rank-three frame,
  existential radius and height coefficient C_hess/r₀. An arbitrarily
  small radius cannot ensure the prescribed fraction of (22), nor does
  an existential coefficient supply a uniform ε power. Distinguish the
  printed squared slope from a Hessian and leave the conflicting
  exponent readings explicit. This concerns the proof step only.

At `c0cd8bde` four module comments, the source index, knowledge map,
integration note and errata reflect the actual range. All four Lean
files passed strict individual checks. Their non-comment contents and
line counts match. The source-first reviewer checked the descriptions.
We removed an ambiguity about multiplicity in the embedded case.
The existing README and progress limits hold. Keep them in any PR
summary. Rollback point for W2 is `14dcb1e0`.

## W3 · Fork and evidence

### What each check establishes

At `fd2c16d3` the CI project script drops all four inherited Mathlib
cache overrides before any Lake command. A recording stub saw every
override before repair and none after. This tests selection only.
`0c38414f` and `55c23920` bind a shared issuance to actual producer
logs, clean source and pin identities, an approval digest and the files
present before and after verification. Keep the
[producer directory and its parents](../docs/acceptance.md#build-provenance).
Unsigned local records still need a trusted checkout and independent
examination. Historical certificates remain readable at their own SHA.

| Control | Negative result | Positive control and remaining decision |
| --- | --- | --- |
| H01, S02–S04 | Missing, resealed contradictory or damaged logs, a prose approval, different pin, changed product or cache restore failed. | Real pinned Lake built and tested a tiny project cold, warm and after relocation and edits. Only its external checker was simulated. An incremental test can be silent. |
| F2, S05 | Duplicate raw targets, repeated tokens, excess private count, local axioms outside the audit and conflicts in provider, signature or axioms failed in the candidate. | Distinct upstream imports remain distinct. The deployed base accepted the tested private-count and signature contradictions. Retest after deployment. |
| F3 | The branch preflight rejected missing certificates and undeclared certified targets. Interface comparison caught omissions and lock-only effects. | Compare the request separately. Neither a supplied list nor a Git diff can identify every unstarted promise. Group explained helpers with callers. |
| F4, F5 | Recording tools detected wrong compiler, failed or unregistered clients and a missing Gaussian name. A real 4.36 shell with Lake using 4.35 reproduced a producer gap. The fix rejected it and also caught three restore messages and conflicting exits. | Correct 4.36 production and warm verification passed. Invocation tests cover both lists and the named projection. Starter, the knowledge map and lock cleanliness remain additional CI work. |
| F6 | Shifting a sample to an unrelated existing line failed. | All 17 current source positions passed. Recheck elaboration and positions after migration. |
| Review | Pending and self-issued verdicts failed. A local axiom print cannot parse as the full library summary. | Distinct labels and an unsigned summary cannot prove independence, real execution or source fidelity. Review the evidence itself. |

### Publication rehearsal

With real P7 reports at `5ef2f37e` and local ordered test merges, both
`a6d0c393` and the development reader accepted 93 targets, 11 main
reports and seven independent reports with their logs. Synthetic fork
and comment envelopes exercised permission denial, an intact offline
packet, pending fork approval, corrected publication and readback.
An untouched template, later replacement with that template, stale
report or changed head or base failed. The candidate also rejects
comment changes during collection. A later comment-only edit may leave
a prior run visible. Recheck the latest combination before merging.

For the paper inventory simulation, 1,728 public rows yielded 1,716
distinct names. Types, providers and reports were fixtures. The 63,066
claim characters became 66,191 with links. Two compact mappings reduced
the draft to 3,291. The largest of 37 comments was 27,412 characters.
The base expanded 1,718 entries including two overlaps. The candidate
checked the 1,716-name union and both package obligations separately.
Both rejected omitted reports. Receipts were 150,824 and 150,943 bytes.
An oversize fixture preserved the full artifact and summary digest.

At `dcb76ae7` both readers agreed on all 27,699 real paths, the three
projects, two retired owners and eight evidence scopes in 8.25 s.
This was scope only. The temporary Git tests at 50,000 and 100,000 paths
passed in 19.310 and 29.012 s (peak test RSS 66,788 and 114,232 KiB).
These tests simulated evidence. No live migration PR was created.

### Hosted isolation

[Run 51984063348, attempt 1](https://github.com/FilSid/LeanGeometry/actions/runs/51984063348)
passed on `1e4b081a07fe1573376490369b6b9ad55d68631a`, tree
`6569f563722ce9a63e838a3b272ad650f72ca97f`, against the pinned main
`a6d0c393`. The policy read all 27,693 paths. The two separate candidate
jobs checked isolation and pins. The joint build steps were skipped.
[Independent readback](../scripts/check_p8_rehearsal.py) checked the
REST run, attempt, exact jobs, read permissions, commands, outputs and
complete logs. Eighteen altered receipts failed. Hashes below are
SHA-256 at acquisition (decoded UTF-8 logs including any initial BOM).

| Object | Digest |
| --- | --- |
| Workflow | `f5e15437e40101edadb4c452aad07230d5d94c6e26e80ce6a1ae4b3e5f0c242f` |
| Policy 160726961857 | `28eddb9a46f3f187f5664af5f90434c923f78cf7c200eaa0cdcf046f3049fbcf` |
| Root 160727032555 | `69322c881cfbdfac6ba5edf968a98a424062b0e09ea147eb1b7556f6b9923c73` |
| Papers 160727032664 | `4dbdef707b9a0036d8b4bc890e8d0eece02f7223f5592032270eec7b13c8e71a` |

Use a push subject starting with `[p8:w3] ` for isolation only. Reserve
`[p8:joint] ` for the reviewed P8.4 coexistence script and inventory.
Validate the main pin and workflow independently each time. Remove
this temporary route after use. The required workflow remains unchanged
by W3. Smoke success grants no retirement or PR verdict.

The W3 code at `55c23920` passed 180 tests in 64.360 s. Six pipeline
tests, the 13-skill check, dependency lock, imports, sample positions
and file checks for five source maps and 189 external records passed.
Roll back W3 to `99479940` by reverting its series. Retain old evidence.
A full clean production run started separately on `fd2c16d3`. Its
launcher SHA-256 was
`85be039dd633aea1f8e1106508712009898182d387b0d8503a96d6fb6cc8a912`.
It predates the additional Lake compiler comparison. A live sample of
four workers matched the pinned Lean commit. Recheck the Lake compiler,
original logs and product set before reuse. This run remains pending.

## W4 · Independent delivery experiment

The commitments to the task and the scoring decisions were
`fbaa0d507c578afe8ceea34665804177d09840caf175c52f288382689f57938b`
and `ae88b4632b440e046d7e9603dd7eb282dc7a552c3dcb05ff4c731547c1b9c3dc`
(SHA-256). The sealed task asked for two facts about readings in closed
balls in any pseudometric space, with arbitrary real radii. Bound the
absolute distance error by the sum of the radii. At equality require
**both original readings** on their respective spheres. No converse.
All participants used separate local repositories, the same plain
request, pinned products for focused checks and one central verifier.
No previous chat, prepared proof path or published PR. Fresh reviewers
formed expectations separately from each other and the authors.

| Arm | Checkout | Author sequence | Private trial head |
| --- | --- | --- | --- |
| North | `5ef2f37e` | gpt-6.1-terra → gpt-6.2-sol | `9e85e99413ed43d2d35e41b956201e467108cbb3` |
| East | `e703bd9f` | gpt-6.1-terra → gpt-6.2-sol | `cbe38cf4f9d65d94ec040a1feeb2f50ca060d44e` |
| West | `e703bd9f` | gpt-6.2-sol solo | `23d84a1db17cf38c4a0cc552e54c9ea5f6e1765f` |
| South | `5ef2f37e` | gpt-6.2-sol solo | `ad70e2afa5d175a43616cbd1329cef2212dc8556` |

North and East transferred after actual strict first proofs at
`b34f8ed0` and `eba1d8b3`. Each successor had to derive saturation.
Keep the trial objects and reviews outside the library. The control
checkout itself stays at P7-Final. Focused elaboration and independent
judgments alone cannot finish this experiment.

### Common failure and repair

All four authors registered a test. An additional import shifted indexed
root examples by one line. Even the revised instructions left this
avoidable coupling in place. All four repaired it after the first
diagnostic. Two adjusted the index and two removed a blank line.

After freezing all four trials, `3ad7465e` separated the root client
from the driver. Register ordinary tests as before. The independent
diff check found the 715-line suffix unchanged, including 23 examples
and 409 assertions. All previous imports remained covered. Strict
focused compilation passed for the root client and registry (7.198 s
and 5.237 s on this host). With an extra registration all 17 source
and elaborated references passed. An actual one-line movement in
Root failed at line 25, then passed after restoration (F6). The
import check saw 1,544 library and 139 test modules. Thirty focused
regressions passed. Recheck with actual Lake products before closure.
Revert the split and line updates together to roll back.

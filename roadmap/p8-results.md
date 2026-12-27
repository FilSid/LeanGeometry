# P8 verification record

[Current task](p8-architecture.md#current-task) · [Historical decisions](p8-workflow.md#historical-dispositions)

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

### Rechecks at the frozen trial revisions

A separate observer found two stale prose links after North's first
repair. The author corrected only those links in
`a2eeac037dce0039a98632e83eab61ebc2a9d15e`. The same independent
reviewer compared both destinations and reran the clients. Use this
later revision for issuance. Keep the earlier verdict at its original
revision. South's amendment from `9a210970` is retained in its bundle.

| Arm | Independent reviewer | SHA-256 of verdict at delivery head |
| --- | --- | --- |
| North | w4_independent | `9622cc6c3a69c8b7ffcb6f2e72bcc65123f88a7135820b584867945c20e6e5ac` |
| East | w4_east_review | `90b31b8c797aea2eef0ae2e61e768e136d93d5d0eef4e29d6ca59e44ef31e944` |
| South | w4_south_review | `bd71567d3e210de0812ed2556aa202b8a58faf7746b912c7b39311b32cfd31aa` |
| West | w4_west_review | `f408fb283cd80b99fea42f674e39c7911c95490eb5e554981d58f98f1d440b26` |

The four reviewers independently passed both results and checked
standard axioms. The operator arranged those contexts separately.
These trials do not establish that an unattended client would launch
a reviewer. East recorded its expectation 11 seconds after the bound
commit and 76 seconds before the second result. Its reviewer saw no
candidate before recording that expectation.

A fresh strict caller accepted the bound alone at `eba1d8b3`. The
complete caller detected the missing second result. At each of the
four later heads the exact root caller passed. Projecting to one side
passed for that side and failed against the required conjunction.
An initial overlay hid unrelated root imports. Exposing the unchanged
dependencies alongside each newly compiled topic and root fixed the
harness. This used exploratory products. Reserve formal claims until
the independent production run and certificate checks finish.

Offline intake used a real ordered Git merge per trial, the exact
control or W3 reader and simulated requests. Missing main evidence,
insufficient CI, a wrong base and a wrong head all failed in every
arm. Pending and self reviews failed validation. Both index edits
also scheduled the two paper builds. No paper certificate was due.
The other arms scheduled the root only. No GitHub PR was opened.

### Timing and controls

Seconds since each isolated checkout began, including setup and
waiting. Verdict times for solo runs use file modification times.

| Arm | Setup | Bound commit | Both results | Registration repaired | First focused verdict | Latest verdict |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| North | 10 | 97 | 174 | 225 | 351 | 854 |
| East | 6 | 94 | 181 | 220 | 313 | 313 |
| South | 6 | — | 118 | 174 | 407 | 407 |
| West | 5 | — | 115 | 163 | 246 | 246 |

Transfer-to-proof intervals of 77 and 87 seconds include scheduling
and proof work. Recovery time alone is unknown. Initial repair took
51 and 39 seconds in the team arms and 56 and 48 seconds solo.
The overlapping windows covered 729 seconds through first reviews,
854 through re-review (17:49:18–18:03:32 UTC). No extra user decision
was needed. The operator relayed diagnostics, requested the link repair
and owned integration. No original mathematical overclaim or false
rejection surfaced in these four arms. The intentional errors above
were detected. One task on one host cannot establish a speedup or
reliability across model vendors.

- **H18.** Keep proof dependencies optional. The public signature and
  axiom checks took median 1.291 and 1.365 s in East and North. A
  batched private read added 4.049 and 3.937 s. Separate calls once
  took 6.504 and 5.196 s for the same rows. Both proofs directly use
  Mathlib's displacement estimate. Neither saturation proof calls
  the new bound. In the positive control `disappearing_plane` called
  `stationary_flow` and `IsIntegralBrakkeFlowOn.drop` only in its proof.
  An empty overlay first hid the plane module. The corrected run and
  15 reader tests passed. These timings omit Lake freshness and HTML.
- **H19, S18, F1.** Rebuilt the archived tangent continuation (3.905
  and 3.985 s for the shared prefix). Compared one and two workers
  on its independent caller, dimension zero and the two area-ratio
  clients, under concurrent cold production. In order, elapsed times
  were 17.028, 11.630, 7.550 and 16.045 s with 1, 2, 2 and 1 workers.
  Last starts queued 14.001, 7.585, 4.042 and 12.088 s. All decisions
  matched. A caller requiring the stronger bound on all positive
  radii failed when given only the estimate from radius one.
- **F2–F6.** The W3 regression cases and all 180 script tests passed
  at `31f1121c` in 56.198 s. See the [W3 comparisons](#what-each-check-establishes)
  and [registration retest](#common-failure-and-repair). Replayed the
  two historical manifests (1,253 and 1,304 entries) and #29's exact
  100-file diff, ordered parents and head tree. The [W0 limitations](#frozen-contribution)
  still apply. No new mathematical verdict on #29.

### Strict delivery

The isolated production at `fd2c16d3` finished in 7,240.906 s. Build
(14,686 jobs), test (16,931 scheduled) and the five-source,
189-module external check all exited zero. The external audit covered
9,431 declarations, 2,916 private. The W3 verifier independently
rechecked all three command frames, logs, tree, toolchain, manifest
and 135,300 product hashes. Direct and Lake Lean agreed on 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). The setup used a
private memory volume for Mathlib binaries and added three more
empty directories for previously absent intermediate outputs during
the build. All were included in the hash walk. Their identities were
checked again. No downloaded artifacts or missing command exits.
Approved parent record SHA-256
`7ac5b14e1aee83b9465221033c696c73969c01f9e3d9e2fdac3f65ba8912be97`.

All four authors confirmed the independent judgments and their scope
at their respective heads. Use each trial's own release scripts, in
the verified environment also for the old controls. Each run gets
a new strict production record. The hashes below identify separate
private trial artifacts. No trial result transfers to the integration
branch or a real PR.

**East** reached submission readiness at `cbe38cf4`. Production
took 126.003 s and issuance 202.404 s. The audit covered 24,043
declarations including 14,983 private in 1,544 modules with only
propext, Classical.choice and Quot.sound. Both clients replayed.
The collector rejected the operator's first simulated comment
origin because the API path omitted `/repos/`. The corrected local
rehearsal took 12.977 s. Collection and readback accepted the complete
packet. A changed comment, missing declaration, missing main evidence,
wrong PR and stale revision each failed. The restored packet passed.

| East artifact | SHA-256 |
| --- | --- |
| Producer | `a8f467ad9adb34a1999c222ae868f30c80eaec69ba510aa7635893268c8865d7` |
| Issuance log | `a7dfd1db50c68917ff3edda1490119c585de22a8bcf2100ce9ded7036153f8cb` |
| Certificate | `76107753495afda18b078d6e0b9de3f98cd04ef7ed06e2bd25e7fc0eba791efe` |
| Intake | `732c7ca3317d79fde1381d7b51f86b646dae06442c22d48b1188d22b765152b1` |

The three remaining deliveries passed the same independent review,
strict build, tests, external checks, 24,043-declaration audit,
issuance, client replay and simulated submission. Both control
collectors read a certificate comment only once. Both revised
collectors rejected an edit between reads. This is a measured
improvement in intake. Main still uses its deployed reader.

| Arm | Production / issuance / local submission (s) | Start to accepted fixture (s) | Certificate SHA-256 |
| --- | --- | ---: | --- |
| North | 154.382 / 187.667 / 13.518 | 7,846.6 | `6eed3e7decbcd026a38194b541bdf8dfa63d628283275887203050a82d2be7a3` |
| East | 126.003 / 202.404 / 12.977 | 6,928.9 | See above |
| South | 131.224 / 184.858 / 13.670 | 7,865.8 | `b28f96a9c93bfac44993a566ad2b611ad32b708c5c5e46c4ea0ba75588432df1` |
| West | 137.470 / 193.468 / 13.625 | 7,472.6 | `fa85cfb2e385b216724d297bfbebb9a69383a4b649cdc9337c181259e4045e17` |

Overlapping runs covered 8,187.8 s once, from first setup through
final local intake. Totals include the remaining cold build, review,
rework and the serial verification queue in East, West, North, South
order. The three procedure columns exclude time between commands and
the failed East fixture. Cache warmth and queue order confound any
timing advantage. No cross-vendor, second-machine or longitudinal
measurement was made. No earlier session or known task served as
the blind successor.

Both workflow readers reproduced #29's three projects and missing
main evidence at the historical pair. The restored P7 packet passed
again with its own 93 claims and 18 records. At `31f1121c` the current
base `a6d0c393` and integration reader agreed on 27,700 paths, three
builds, two retirements and eight scopes for the proposed and locally
merged change (3.807 s, test merge `22971f65`). Scope only.

### W4 decision

**Passed on 2026-12-26 UTC.** After all four issuances, retained a
byte-verified lossless archive of 8,457 spent compiler argument files
and 15 additional test-only products. Removed those copies from the
active build before changing heads. The new recorder verified every
retained file against its parent. No experimental proof entered the library.

The integrated checkout at `31f1121c` passed strict build, tests and
the external audit. Producer SHA-256
`ad0cbfb0b41bde91c1c204ca252f1a1cdcda9d619ee6630ef56eb93b94b313f1`.
With product checks before and after, all independent clients, 17
elaborated samples, 16 topic imports and the library audit passed
(24,041 declarations, 14,983 private, 1,544 modules, only standard
axioms). The removed experimental test was absent. The new root client
was built. The remaining changes through W4 closure are planning and
verification records.

Keep the short entry, independent source review, single-owner checks,
replay, tested intake repairs and isolated root client. No additional
handoff form, dependency-view gate or mandatory worker count. Roll back
the W4 split to `e703bd9f` if necessary. Preserve records at their own
revisions. The local archive `LeanGeometry-P8-W4-evidence.zip` contains
334 verified files plus checksums, including the trial bundles, reviews,
producer chain, certificates and fixtures. SHA-256
`b55d32629ac983a71a10233c28ab934b866d344f19a83819894b11e439ccac69`.
The separate temporary-file archive is not needed to read the records.

## P8.0 · Shared foundations and active projects

Work on the integration branch starts from `41b9f83f` after W4.
The [74-path comparison](#historical-source-comparison) uses both historical
branches. All 1,304 checksums in the pinned evidence matched. The historical
record is **NOT READY** for reuse as formal acceptance. See the
[original limitations](p8-architecture.md#historical-branches-and-evidence).

### Historical source comparison

The [saved diff](https://github.com/FilSid/LeanGeometry/compare/6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f...61a81860f80d983dfd59dd83dbf190501ea47804)
has 74 paths. Intersect its names with `git diff --name-only 6230611f REV`.
Six also changed on trusted main `a6d0c393` (workflow, contribution and
acceptance guides, PR reader and the CI and PR tests). The intersection
grew from 19 at P7-Final `5ef2f37e` to 23 at `41b9f83f`. The four additions
were the PR template, AGENTS, mathematical review and proof reader tests.
The isolated `git merge-tree --write-tree --name-only 41b9f83f 61a81860`
reported 14 conflicts, up from seven at P7-Final. No merge was applied.

Counts below give **paths / overlaps / conflicts** at the start of P8.0.
Read test names as checks to reproduce. Byte comparisons use `1708970c` before the follow-up link edits.
For rollback, undo dependent ports first and compare each change with
its first parent. The complete pre-port tree is `41b9f83f`. Retain P7
and W0–W4 safeguards even on rollback.

| Paths | Group | Decision, destination and check |
| --- | --- | --- |
| 2 / 0 / 0 | Chain rule | Reuse at `1e9c2832`. Check the calculus entry and the old material second fundamental import. |
| 17 / 0 / 0 | Chart, transport and smooth MCF | Reuse at `6bba07ef`. Test full-vector and arbitrary velocity interfaces, private callers and smooth closure. |
| 17 / 0 / 0 | Surface, variation and rectifiability | Reuse at `c38f4eb8`. Test multiplicity, tangency and stationarity, including the proper immersion theorem via the broad entry. |
| 4 / 0 / 0 | Brakke cutoff and root | Reuse at `71774738`. Test zeros and derivative hypotheses independently of the paper, then check root access. |
| 7 / 0 / 0 | Six new test modules and GaussianChartRegularity | Reuse at `6bba07ef`, `c38f4eb8`, `71774738`. Run the narrow, legacy and root clients separately. Keep the explicit calculus import. |
| 2 / 0 / 0 | LocalBrakke and VarifoldVariation | Keep the affine, endpoint and positive-dimensional atom examples. `0fd2a6c6` adds exact-name checks here and in four other clients outside the 74. Check all 27 named assertions alongside behavior. |
| 1 / 1 / 0 | Test driver | Add only six registrations by `71774738`. Preserve the separate Root client from `3ad7465e` and verify sample locations and uses. |
| 2 / 1 / 1 | check_imports and test | Adapt at `7f1628f6`. Guard three additional entries. Test indirect Ilmanen and root PaperLib leaks without reviving the sparse checkout. |
| 1 / 1 / 1 | lean.yml | Bootstrap already removed at `fd4d7d23`. Keep full Git and retirement policy via `90287b31`. Test ordered merges, missing objects and runner coverage. |
| 2 / 2 / 2 | ci_project and test_ci | Adapt at `fd2c16d3`. Test all four inherited cache overrides with stubs while keeping active project routing. |
| 3 / 3 / 3 | acceptance, test_acceptance and test_proof_view | Replace prose approval with verified build records at `0c38414f` and `55c23920`. Test log tampering, atomic issuance and reading earlier reports. |
| 2 / 2 / 2 | pr_certificate and test | Adapt at `5e28b757`. Reject repeated raw claims and tokens. Check separate providers, overlapping mapped targets and the receipt's limits. |
| 4 / 3 / 0 | Architecture, knowledge map, Ilmanen index and research planning | `1708970c` adapts three to P7 and W2 and takes the research link directly. Check public imports and live source locations. |
| 2 / 2 / 2 | Research progress and Huisken index | Replace driver offsets with the separate Root client at `3ad7465e`. Recheck all three Huisken exports. |
| 3 / 3 / 1 | Roadmap index, agent workflow and mathematical review | Keep P6 replay and W0 measurements at `fa4eb864`, W2 source review at `a122302d` and the active index at `41b9f83f`. Check chart, plane and weight references updated at `b4a79175` against the actual callers. |
| 2 / 2 / 0 | README and AGENTS | `319f4fc6` restores the acknowledgment with current credits. Keep the short entry at `a122302d`. Test direct names even where behavior tests pass. |
| 3 / 3 / 2 | PR template, contribution and acceptance guides | Keep the entry at `fa3c34ad` and follow `dcb76ae7` for reviewed producers, full-diff reconciliation, compact claims and live readback. Test missing evidence and an incomplete submitted body. |
| **74 / 23 / 14** | **Total** | **48 paths byte-identical to the saved tip at `1708970c`** |

The 48 are all 40 library files, seven clients and the research planning
link. The 40 inputs matched `6230611f` before porting. Neither a clean
merge nor identical source proves import compatibility, mathematical
equivalence or current evidence. Keep the [historical evidence](https://github.com/FilSid/LeanGeometry/tree/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/61a81860f80d983dfd59dd83dbf190501ea47804)
at its reviewed revision with its producer limitation.

### Active projects and deployed transitions

Run the existing build and test drivers with `--wfail` in each package,
then the paper checker and compare both emitted tables. The warm runs used
compiler `611c117b` and the unmodified package trees at `41b9f83f` and
`1e9c2832`, in parent-first order. All four tables matched byte for byte.

| Project | Library declarations | Modules | Edges | Tests | Additional audit inputs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tosatti–KAWA | 2,628 | 186 | 12,164 | 163 | 2 |
| QinBridge | 432 | 35 | 3,102 | 33 | 2 |

The [inventory and review assignments](../docs/p8-inventory.md) include
the 15 additional private cross-package edges and 200 text inputs. Retain
both owners for `KAWA.logDensityDiff.eq_1` and
`KAWA.kahlerVolume.congr_simp`. A count of distinct names alone cannot
account for these two generated declarations. Check the actual providers
under both sets of replacement modules when building the final map.

The CI, retirement, certificate, Git diff, package evidence and preflight
suites passed 68 tests on trusted main `a6d0c393` and 77 on integration
`1708970c` through `cc070ebe` with identical relevant integration files.
Both readers accepted the historical inputs and rejected an incomplete
matrix. The parent library selects both projects. The child tables in the
parent's documentation select the child. Retirement selects all remaining
projects, retains prior records and runs the trusted replacement audit.
Tests include simulated reports and temporary histories. They do not
authorize deletion. Repeat on the then-current trusted main in P8.4.

### Shared mathematics at 1708970c

Tested `1708970cbc7710f7f0d26446039158e2c4cabd6e` with Lean
`611c117b`. The incremental build reused the reviewed W4 registration
products at `31f1121c`. The toolchain and manifest are unchanged. The
strict build, test driver and five external source maps passed. Record
SHA-256 `d7470dce8d7838ec9372c84fe0c38e13a6b27e0acd290dde21637d01f81b41ad`
covers 127,840 products. Treat this as milestone verification only.

- Before the port, `VectorFirstVariation` reached 685 downstream
  library modules and 35 test targets. The library now has 1,553 modules
  and 145 test modules. All 17 active sample locations and compiled
  references matched. The library audit covered 24,039 declarations
  including 14,981 private ones. Separate Ilmanen and Q-valued audits
  counted 14,364 and 8,533 respectively. These scopes overlap. Only
  `propext`, `Classical.choice` and `Quot.sound` were used.
- Comparing the actual pre-port and current expressions reproduced
  [the 79 comparisons](https://github.com/FilSid/LeanGeometry/blob/6a57bcc710c227dcd1a39c48564bc0e8c4f520c4/61a81860f80d983dfd59dd83dbf190501ea47804/abi/validated.tsv)
  byte for byte. The 42 public moves include 16 definition or abbreviation
  bodies. There were also 12 private moves, three private deduplications
  and 22 direct comparisons. Proof terms are outside these fingerprints.
  Probe all 11 old imports, ten destinations and the root independently.
  Each exposed its expected names, types and axiom lists.
- The [original imports](../papers/Ilmanen1995/README.md#shared-foundations)
  still support their intended callers. Direct applications checked
  addition of measures including identical sheets, addition of compactly
  supported fields and scalar multiplication without extra finiteness or
  Borel assumptions. Clients covered the full trace, arbitrary velocity,
  both flow derivatives, the zero cutoff, projection instances,
  multiplicity, positive-rank atoms, failed creation and endpoint loss.
  For private helpers use `import all` on `Geometry.Submanifold.Variation.Chart`
  or `GMT.Rectifiable.SurfacePatches` with the `LeanGeometry.` prefix.
  Both private probes and the actual downstream callers passed.
- All 27 historical main report probes reproduced their output. The 27
  separate applications passed with strict warnings and auto-implicit
  variables disabled. Compiled references confirmed exact assertions on
  all 103 local targets, actual behavior uses for the 27 additional checks
  and the four qualified upstream uses. These are replays of old evidence.
- Starter ran from the root and as a separate project. Both archived
  probes, the earlier standalone client and the Mathlib-only example passed.
  The separate warm build on `f7fa8e77` used identical Lean sources.
  Lake warned of absent nested manifests for five vendored path packages
  during setup. The ten Git pins, six local paths including LeanGeometry
  and the unchanged root manifest were verified separately.

### Import boundaries

Counts include the entry itself. The last columns count reachable
`Ilmanen1995.*` modules. The broad varifold entry still supplies the
proper immersion theorem. Independent clients tested `Integral`,
`IntegralSurface` and `FirstVariation` without paper dependencies.

| Entry under LeanGeometry | Before | After | Paper before | Paper after |
| --- | ---: | ---: | ---: | ---: |
| Root | 1,516 | 1,535 | 953 | 953 |
| GMT.Varifold | 63 | 75 | 53 | 53 |
| MeanCurvatureFlow | 49 | 50 | 3 | 0 |
| MeanCurvatureFlow.Basic | 6 | 2 | 1 | 0 |
| MeanCurvatureFlow.Brakke | 9 | 10 | 0 | 0 |
| Geometry.Submanifold.Variation | 8 | 9 | 1 | 0 |
| GMT.MeanCurvatureFlow.ChartCurvature | 8 | 8 | 3 | 0 |

Nine new modules and ten previously optional modules account for the
root increase. The ten consist of two density modules, the basic,
integral and first variation modules for varifolds, and the five Brakke
entries including the topic import. The 18 outside the root include
13 optional Compat entries, three smooth flow entries, the half-plane
example and the plane Brakke example. Keep PaperLib explicit. Nine
paired client checks reproduced missing incidental exports and verified
[the additional imports](../docs/architecture.md#public-imports-and-compatibility)
at `9b97e1e6`.

### Preservation review

The separate reviewer recorded the [preservation target](p8-architecture.md#recheck-the-shared-mathematics)
and checked Ilmanen, *Singularities of Mean Curvature Flow of Surfaces*,
Preliminary Version, especially (1), (2), (15) and (16), before seeing
the proposal. The expectation includes the full normal trace, joint
position and plane measures, the test class, two different tangent
conditions and the square inequality at zero. The initial verdict identified
the changed proof of the weighted derivative. Uniqueness of the area
derivative at full normal velocity gives the negative squared norm,
retaining the weight derivative. This agrees with the original argument.
The reviewer did no implementation or repair. The integration author
confirms the reviewed preservation scope at `1708970c`. No new theorem
about general weak flows or the complete paper is claimed.

The reviewer passed preservation after inspecting the three extra
application clients and comparing the expression data independently.
The following fingerprints identify the original records in the private
P8.0 evidence, in order.

| Record | SHA-256 |
| --- | --- |
| Expectations | `263c411d3edc9a07eb66a82102b2a480245333c053aaad1ea157db9524ac21e8` |
| Source supplement | `c187907b1e221db1a29e34a584b233dffaaf7d6c6e39d9a942bdf28e3f28a038` |
| Initial decision | `485b3e5335cd96d8fae8bd66b69a7dc171ddaf01771d580abaeb420b8d15e9c0` |
| Preservation decision | `f8684a2a191406803f410ce1bde4a1735c043a2104c6e731589c4dc8dd2bfebe` |

The verification repeated the product and input hashes around the
independent clients, library audit and all 20 knowledge map entries.
At `b0b0dc6c`, the trusted and integration readers agreed on all 27,758
paths and three projects in the PR comparison and ordered local merge
against `a6d0c393`. They retained both compat retirements, all five
vendored scopes and the main scope. This was a local scope check only.

### Compiled public exports

The [interface comparison](../docs/public-interface.md) used the built
trees at `31f1121c` and `1708970c`. Each yielded 425,114 declaration
records. No name disappeared globally and no axiom list changed. The
initial comparison flagged 329,863 names, of which 295,706 only became
visible through newly added entries. Keep the export comparison separate
from the source graph, which also follows private imports.

| Root public reach | Before | After |
| --- | ---: | ---: |
| Local modules | 1,423 | 1,442 |
| Upstream modules | 5,176 | 5,178 |
| Names | 398,426 | 398,557 |

- The root lost no names. It gained 103 local names and 28 from the
  pinned Tau Ceti rectifiable and Haar Lipschitz imports. No new package
  or PaperLib dependency entered the root. Sixty local provider changes
  cover the 42 moves and 18 generated names. Root and reversed-order
  clients confirmed the generated `IsOn.eq_1` and `weight.eq_1` providers.
  The root selects `Integral`. Reversing the narrow imports can select
  `FirstVariation`. The type and axioms match for each name.
- At 24 narrower entries 489 local and 32,709 upstream names lost
  incidental visibility. A fresh Lean environment per entry confirmed
  all 825 local and 35,875 upstream entry/name pairs were absent. Another
  24 environments recovered all pairs with the documented imports.
  The compiled local count supersedes a source projection of 813.
- Independent expression comparison covered all 80 changed type
  fingerprints. For 42 public moves and 23 generated local names, only
  hygienic binder names and the order-preserving relabeling of three
  universe parameters in `fderiv₂_chart_comp` differed. Among 41 generated
  Mathlib names with changed providers outside the root, 15 changed
  between public theorem and axiom tags. The existing providers have
  matching type expressions and transitive axioms. Tools inspecting
  internal names, proof opacity or provider identity can observe changes.
- The reconciled report at these exact revisions has no unexplained
  differences. Its 80 groups list affected names, entry changes and
  reasons. Decisions SHA-256
  `f130fe743b02d72418f8a42cfbc6548bc6abd32115c16ea7d550eaec35bca336`.
  This comparison covers migration differences only. It cannot supply
  delivery certificates or guarantee unchanged tactic and instance
  selection in arbitrary clients.

### Isolated Poisson experiment

At the unchanged paper pin `260d78bd`, nine direct Qin imports reach
1,383 modules. All matched vendored source bytes before the experiment.
Only `Geometry.Metric.Basic` overlaps the 120 existing roots, giving
1,502 distinct modules in the union. The first joint import failed on
`ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap`.

- Compiled references identified 24 colliding names with Tau Ceti and
  one with LeanGeometry. Retain both implementations. The experiment
  renamed 25 Qin declarations and 92 resolved references in 27 isolated
  sources. It rebuilt the 790 affected modules with warnings as errors
  in 3,266 seconds using existing unaffected products, then checked
  all 35 child modules and the test driver against that closure.
- Type, provider and axiom probes for all 50 declarations and application
  tests distinguish four alternating and permutation interfaces, three
  determinant and differentiability results, four metric and partial
  chart results, nine bundle maps, three connection names and two
  section instances. Keep domain and codomain norms, regularity orders,
  factorial normalization and connection arguments explicit.
- Reversing imports changed the selected section action and module.
  Giving the Qin instances priority 900 in a separate module stabilized
  both orders. Use module extensionality to transport an already elaborated
  linear map across the two actions. Priority alone does not supply that
  equality. The tangent model norm also blocked the inner product on
  a Riemannian bundle. Priority 70 for both Qin tangent norm instances
  lets the scoped bundle instance at 80 supply the norm while retaining
  the fallback when no metric is given. The dedicated client checked
  both cases. Module-mode simplex tests also need an explicit
  `DifferentialGeometry.Topology.Simplex.Coordinates` import.
- All eight combinations passed with the adjusted providers, including
  ordinary and module mode, both import orders, with and without the
  LeanGeometry root. They include the child, Poisson, Tau Ceti and seven
  explicit PaperLib imports. These changes are isolated experiments.
  Repeat the actual provider, application and order checks when adopting
  the corresponding changes in P8.3. Both paper projects and all vendor
  trees and locks remain unchanged. There is no hosted or retirement
  verdict here.

The 186 script tests and repository checks for 13 skills passed.
Rollback to `41b9f83f` by reverting the dependent groups in reverse order.
Preserve earlier safeguards, records and the two independent reviews
scheduled before retirement. The remaining formal delivery covers the
final cumulative head.

Private evidence bundle `LeanGeometry-P8-0-evidence.zip` contains
2,079 verified files. SHA-256
`3f6cda3e0d916c2949d30949dc1d3b25104710b1d52dbbb1ccac52aababd7b3d`.
Retain the W4 chain alongside it. Use the [inventory reproduction](../docs/p8-inventory.md#reproducing-the-baseline)
and the [current import map](../papers/Ilmanen1995/README.md#shared-foundations)
to repeat the checks from source.

## P8.1 · Subject results and comparisons

The [entry map and hypotheses](../docs/architecture.md#mathematical-comparisons)
cover 19 retained imports and 25 new entries. Use the
[elliptic comparison](../docs/elliptic-integration.md) for the endpoint
statements. The implementations at `6fbf1b07` keep the qualified names.
Use `c8625d91` as rollback, reverting clients before providers. No Lake
requirement, upstream source, compiler, paper project or retirement
record changed.

- **Interface.** Compare `1708970c` and `6fbf1b07` with the W3 public
  reader. Both export 425,114 records, including the external closure.
  All 1,553 earlier entries survive. Of 397,453 affected names, 397,306
  reflect visibility through new imports alone. The other 147 correspond
  to 125 written and 22 generated names changing providers. No old entry
  loses a name. Only the old Gradient entry gains names, the four listed
  coordinate estimates. The root keeps all 398,557 names and the same
  5,178 external public modules. There are 99 local provider moves at the
  root, no change in a competing provider and no transitive axiom changes.
- **Types.** Compare the expression trees of all 50 changed fingerprints.
  48 have only hygienic names on 231 universal and three lambda binders.
  In `PDE.GaussianPoincare.abs_classicalGradient_le` and
  `bound_vecNormSq_gradient`, two occurrences each of the normed space
  structure on ℝ use the normed field route in place of the real inner
  product route. A strict client proved the exact two terms equal by
  reflexivity. All other subterms agree. This comparison includes ten
  generated declarations.
- **Callers.** Strict clients tested each legacy entry. The direct imports,
  explicit PaperLib, mixed and reversed orders gave identical signatures
  and axiom lists for all 125 written names. The initial attempt to find
  all 125 at the root failed on opt-in names. Testing the old root graph's
  90 written exports reproduced the direct results. All 107 historical
  targets matched with 35 provider moves. All 27 application clients and
  12 updated variants matched P8.0. Both versions of the historical surface
  trial passed the unchanged client. The registered
  [surface test](../test/LeanGeometryTests/SurfaceProjection.lean)
  separates cyclic trace, integrability and compact finiteness. The
  elliptic clients distinguish 1 from √2 on the diagonal, check the
  dilation Jacobian, and exercise the two original endpoints.
- **Verification.** Strict producer `bridges` after `foundations` at
  `6fbf1b07` passed the build, tests and external builds. Its reviewed
  record SHA-256 is
  `be750b226107b979f2202158dd0034253c5f2e2edabcb97bdc671c8a4ddaa999`.
  The independent clients including DLSMain and DLSIntrinsic, 17 samples,
  147 test modules and 20 knowledge map imports passed. Recursive audit
  covered 24,039 declarations including 14,981 private in 1,578 modules
  with only propext, Classical.choice and Quot.sound.
- **Workflow.** `ff3aad8a` clarifies the one-way inequality.
  `a223105c` checks the eight proof files against the actual library
  dependency closure of both elliptic endpoints. An unrelated PDE module
  is allowed. A missing or undeclared proof dependency is rejected.
  The initial ordering obscured the diagnostic for an unregistered test
  in a synthetic graph. Registration is now checked first. The final
  lock and import checks, 190 script tests, six pipeline tests and
  repository checks for 13 skills passed.
- **Scope only.** At `6fbf1b07` and `1843f155`, the readers from trusted
  main `a6d0c393` and the candidate found 27,801 paths and eight evidence
  scopes. Both the PR diff and the locally ordered merge selected the
  root and both paper projects. This is local evidence, with no hosted
  verdict or final certificate.

The independent reviewer sealed the preservation expectations before
exposure, then recorded an initial source comparison before consulting
earlier verdicts. The final mathematical review passed at `6fbf1b07`.
Author confirmation covers this preservation scope, the Gradient
exposure and the one-way Brakke inequality. The three review SHA-256
digests in order are
`3bcbc4cabd19eaf30776bf6b6fad933f4150d8f1ffc05bb1eb073bf0f3e23e86`,
`5007f03fe290b8fc962acfdb15315f55560830b34ec78992e214178a4497c04a`
and `ff8c03b160c1369ee8a57f9c1dfa6038b0000155539cf83135597c6546151517`.
All 75 named groups reproduced with no unexplained differences or
retirements. Recheck the final delivery separately.

Private evidence bundle `LeanGeometry-P8-1-evidence.zip` contains
435 verified files. SHA-256
`4eb1db77cf464db334c3ffd160fc2446c21f2eca35a3358a01de7e9d08a9a1f4`.
Use the P8.0 public export and the previous producer records alongside it.

## P8.2 · KAWA lectures and the negative class supplement

**Scope.** YijieMiao's parent project at `c6f446a5` provides the
preservation baseline. The [subject map](../docs/kawa-imports.md)
records the 186 prior imports, 187 main entries and the 12 public records
that needed declaration-level moves. The parent, child, their locks and
their historical audit tables remain intact. The original lecture order,
proof dependencies and requests for individual steps stay separate.
This move does not increase the number of completed paper claims.

**Sources and clients.** The supplied Tosatti v5 PDF, dated 23 May
2019, has SHA-256
`898475fc61323c7632f8c96baed381d611b412154c263f4757c4ea668adbc453`.
The parent handles restriction to components, gluing and uniqueness for
Lemma 2.1 on p. 4. Given existence on compact connected manifolds of the
same dimension, it produces a smooth potential. Uniqueness is up to one
constant per component. P8.3 still owes the connected existence provider,
its use for de Rham classes, the zero-dimensional case and the two
disconnected examples. The supplement on Theorem 5.2 quantifies over
given long-time solutions. It does not supply long-time existence or
smooth metric convergence.

The library reached `2353a941` in dependency order. At `4b795bb7` the
165 original text exercises each have a distinct registered client.
Their 555 examples, including ten noncomputable ones, and three more
in the test driver are preserved. A shared type tests the connected
reduction under the original hypotheses. Module clients check public
exports. The ordinary [standalone client](../test/independent/KahlerLecture.lean)
at `7e71fa87` uses the same potential in both conclusions and runs the
two private checks. A regular client cannot be imported as a Lean module.
The public and private checks differ intentionally. An injected false
condition still failed with the informational messages suppressed.

**Compilation.** Early standalone tests found three dependencies absent
from the preceding strict build. Focused checks used the matching pinned
Mathlib products in isolation. The strict producer `lectures` at
`7e71fa87bdcb88a4b63ac97bba657e68b85e0827` started from the reviewed
`bridges` products, rebuilt all 187 new modules and seven Mathlib modules,
and ran the root tests and all external builds. The record digest is
`a2d7b2433abedbf2d795fb9e2000ea44a4329e18f259ee557cd6b9be14d61ba8`.
The two directories of the old projects are outside that build graph.
All 314 registered test modules, 17 upstream samples and independent
clients including DLSMain and DLSIntrinsic passed. Recursive checks
covered 26,672 declarations, 16,098 private, in 1,765 modules with only
propext, Classical.choice and Quot.sound. The original 20 topic entries
passed. At `7adde998` and the subsequent import notes at `8294cae7`,
the same mathematical sources and products also passed the expanded
24-entry topic check. All 190 script tests and the skill checks passed.

**Compiled comparison.** The standalone audit recovered 1,516 public
records representing 1,506 names across 186 declaring modules. Five
generated names have multiple providers. Keep the old module as part of
the key. The focused comparison paired every one of the original 2,628
public and private rows and 2,624 bodies or recursor rules. Inductive
types and constructors account for the four rows without such fields.
No earlier axiom set changed. The two independent exports cover the
specified module order. External congruence rules for the ordinary
and within derivative have identical records in their selected providers.

- 516 public types matched literally. Another 999 differed only in
  hygienic binder names. For `KAWA.hasDerivWithinAt_det`, the normed
  ring on ℂ now comes from the commutative ring route. Strict reflexivity
  checks verified the two instance projections in that theorem and its
  caller. The moved derivative no longer pulls the flow into RelativeDet.
- All 1,112 original private records remain traceable, including 514
  syntax bodies with encoded private module names. The five extra private
  definitions are axiom-free notation for the matrix and vector types in
  JacobiDet and SingularitySet. They contribute 195 new direct edges.
  The scalar projection removes three. The original 12,164 distinct
  local name pairs remain. The proof comparison is separate from the
  kernel replay required at P8.4.
- In the independent import comparison, six narrower entries require
  the [listed additions](../docs/kawa-imports.md#adapting-an-existing-narrow-client).
  RealModel uses both of its new entries. With these imports the 186
  old public surfaces retain all 64,260 local name occurrences. Their
  public external module sets agree. 71 surfaces gain local names.
  An ordinary client relying on private imports of TraceRigidity also
  needs FlowJets. Recheck the paired imports at retirement.

**Delivery boundary.** At `7e71fa87` the main `a6d0c393` and candidate
readers both selected eight evidence scopes and all three projects for
28,156 changed paths in the local PR and ordered merge preflight. No
hosted or retirement verdict follows from that run. Roll back the
registration and clients before reverting the library groups in reverse
order to `c6f446a5`.

**Entry checks and delivery risk.** The compiled public graph retains
every selected record of all 1,578 earlier entries. It adds 187 local
entries and 32 Mathlib modules through explicit imports. For the generated
`KAWA.leviMatrix.eq_1` the public record of ScalarEvolution is opaque
while those of BarrierHessian and ParabolicSymbol expose a theorem.
The expressions and axiom lists agree. All three private views have
actual proofs. A public tag alone cannot settle that question.

The 187 direct clients inspected all 1,516 public records and the 1,503
distinct lecture names in the aggregate. Literal probes failed on
[386 generated names](../docs/p8-inventory.md#auxiliary-targets-found-in-the-parent).
Strict programmatic probes checked those exact names. With the deployed
certificate generator, 1,120 distinct ordinary names passed, including
the selected providers. Two off-tree feasibility checks used one direct
alias each for a proof helper and a size function. The type, universe
parameters, direct reference to the original and axiom sets matched.
Both trusted client probes passed with all linters active. P8.4 must
recheck the actual combined inventory, including the child, and deliver
a verified mapping before removal. This diagnostic provides no
certificate and adds no library alias.

The independent source reviewer sealed the expectations for p. 4
before seeing the candidate, then compared the definition of exactness,
restriction and gluing helpers, uniqueness and the shared witness in the
standalone client. The review covers 122 connected-reduction and
uniqueness dependencies and 169 entries in the expanded comparison.
The initial record, first judgment and favorable scoped verdict at
`7e71fa87` have SHA-256 digests
`59a45a62372059b4ec82481b7410a8aa8a00e2b6530e30a6f52e35a4283c9889`,
`f00884a9200f2c2b64851ead35c2339951ca4b5802f0d924cf28b723180cff7a`
and `973cceb84ecb8f5169a7534763ac7896b2a677e34dfb59d35e04020a459f2ccb`.
Author confirmation covers this conditional scope.

The separate parent preservation reviewer agreed at `7e71fa87`. The
sealed expectations, initial judgment and verdict have digests
`29aff0b7d9f3d993efa0d16ca2908ae404413babc84e501c75bf057b18e0ef48`,
`0a47c4486d61856cca84fc543d1330410419ed46bac9794c0a15fc01d6179f99`
and `5698320c9670a799892a9901505e1db2e8e4bc64b437f2e5a5812d18d751bac4`.
Direct and Lake-compiled object bytes can differ. Exporting all 187
modules from the strict producer reproduced every focused import, type,
body, rule and dependency record exactly after accounting for the two
verified build paths. At `1e74d4c5` local preflight covered 28,158
paths with unchanged project and evidence scope.

Private evidence bundle `LeanGeometry-P8-2-evidence.zip` contains
2,128 verified files. SHA-256
`386d732b0e1ccaed092e6525139611e4c8daeba67d81273eac0d6f0c24f40139`.
Keep the source PDF separately and use the preceding P8.0 and P8.1
inventories with this export.

## P8.3 · Potentials, integration and long-time volume

Start at `fdab607d`. The [Qin provider changes](../external/differential-geometry/provenance/POISSON.md)
were introduced at `308fcd78`. Follow the [subject map](../docs/kawa-imports.md#qinbridge-imports)
for the split at `2c6a69e2`, registered calls at `10155943` and
[standalone client](../test/independent/KahlerIntegration.lean)
through `896141a3`. The original two projects, sources, locks and tests
remain intact. For rollback use the earlier tree as a unit. Keep the
upstream notices, adaptation map, support list and Lake targets together.

### Adapter and application coverage

Preflight against `a6d0c393` at `2dbfc965` failed on both readers.
Listing all 1,502 application modules as adapter roots no longer
matched the original 120 replacements. Five upstream De Giorgi
modules have no local declarations. Their import tables are real
dependencies. A retirement root requires a declaration. Even the
two expanded command strings alone would exceed GitHub's limit
for a single package report.

At `24d0d28d` the 120 adapter roots and both P7 retirement entries
match `5ef2f37e` exactly. Preserve the separate replacement builds,
clients, tests, declaration audits and dedicated logs. The expanded
[Lake target list](../external/differential-geometry/lakefile.toml)
contains **all 1,502 exact module names** as literal globs, including
those 120 roots. Check the whole import closure independently of
the adapter. The root job runs `scripts/check_external.py --build`
over every maintained module, inspecting local and private bodies
and traversing dependencies. Keep the complete log with the current
evidence. Require exactly five empty Qin declaration tables, checked
from the original nine imports as well. The five names under
`DifferentialGeometry.External.DeGiorgi` are Common, Foundations,
SobolevSpace, UnitBallApproximationCore and UnitBallApproximation.
Nothing was added to those modules. The maintained list limits the
supported imports even if Lake could resolve other files by prefix.

The repeat at `24d0d28d` passed **scope only** for both readers and
the ordered local merge. It covered 28,244 paths, all three active
projects, the two adapter retirements, five external scopes and main.
No trusted checker, workflow or registration rule was changed for
this correction. Recheck after further structural changes.

### Focused verification

The 47 new modules and 36 registered clients compiled with warnings
as errors against the original Qin pin and relocated lectures. The
[uniform criterion](../test/LeanGeometryTests/Kahler/Integration/VolumeCriterion.lean)
is shared by the registered tests. Preserve 137 original examples.
Six clients had disjoint omissions in their explicit inspection
commands. Twelve additional lines pair the 121 names with both
`assert_no_sorry` and `#print axioms`. A regular client inspects the
private bodies and dependency edges. Its first application also
passed through CalabiYau alone. Both counterexamples passed through
Disconnected alone. The five new topic probes use separate imports.

Of 432 original physical declarations, 430 have corresponding types
and bodies. The two omitted private helpers elaborate an unused local
notation in Scalar. Neither had a caller. The 462 focused records also
include 23 repeated syntax helpers, eight additional local instances
and a further generated congruence theorem. Compare compiler-generated
names by physical provider. Three congruence proofs moved to a different
part of their split. The added `KAWA.complexLaplacian.congr_simp` also
occurs in the parent. The focused comparison checked the generated
proofs and the instance changes using definitional equality. Of 212
original public types, 39 matched literally, 172 differed in binder
hygiene and one also used a definitionally equal finite-dimensionality
proof. All 3,117 old local and parent-private uses were recovered.
The nine additional edges comprise four instance uses and five uses
of generated theorems. With the explicit supplemental imports, 35
original entries recover 28,701 entry, provider and name combinations.
2,783 of these require a supplement. Recheck against the integrated
producer before relying on this result.

### P8.3 independent source decisions

Two fresh reviewers read the supplied Tosatti v5 PDF independently,
sealed their own expectations, then inspected the original and
relocated sources and clients before considering previous opinions.
Preserve the [participation disclosure](../papers/Tosatti-KAWA/docs/IndependentReview.md).
The original reviewer contributed to three helpers. These new
reviewers did not implement the mathematics. The following 21
judgments were matched to the [P8.0 inventory](../docs/p8-inventory.md),
actual declaring modules and independent axiom rows.

**Lemma 2.1, p. 4.** The reviewer accepted ten responsibilities
at `15c319a4` and checked the delta through `24d0d28d`.
Restriction uses genuine smooth primitives. The connected reduction
now receives the required solver, with a separate zero-dimensional case.
Existence gives one global potential. Uniqueness on all of X up to
one additive constant requires preconnectedness. The two-point and
doubled examples rule out a global constant without it. The representative
formula and injectivity give the comparison with real de Rham cohomology.
No finite-dimensionality claim follows here.

**Proposition 6.4, pp. 78–79.** The reviewer accepted eleven
responsibilities at `896141a3`. The mathematics and independent client
were unchanged at `24d0d28d`. For a given long-time solution, use one
positive bound before all nonnegative times. Multiplication by $n!$
relates the integral in the printed argument to the Riemannian volume.
The ray proof uses centered componentwise Poisson equations and
rigidity. It also applies to curves. The second mixed calculation
requires dimension at least two, and the first mixed calculation uses
positive dimension. Numerical growth does not assert abundance.
The statement supplies no long-time solution.

Both readers checked the same injective real comparison and the
private calls into ComponentPotential. I confirm these scopes as
integrator. The source verdicts do not certify a later build or a
retirement. Names below use the `KAWA` namespace.

| Review | Declaration | Provider below LeanGeometry |
| --- | --- | --- |
| Volume | `class_zero_of_bounded_kahler_ray` | [Geometry.Kahler.BoundedRay](../LeanGeometry/Geometry/Kahler/BoundedRay.lean) |
| Volume | `IsKahlerRicciFlowOn.bounded_volume_iff_firstChern_zero` | [KahlerRicciFlow.CalabiYau](../LeanGeometry/KahlerRicciFlow/CalabiYau.lean) |
| Volume | `IsKahlerRicciFlowOn.bounded_volume_iff_deRham_firstChern_zero` | [KahlerRicciFlow.CalabiYau](../LeanGeometry/KahlerRicciFlow/CalabiYau.lean) |
| Volume | `IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero` | [KahlerRicciFlow.CalabiYau](../LeanGeometry/KahlerRicciFlow/CalabiYau.lean) |
| Volume | `exists_componentwise_constant_trace` | [Geometry.Kahler.ComponentTrace](../LeanGeometry/Geometry/Kahler/ComponentTrace.lean) |
| Potential | `ddbar_two_point_counterexample` | [Geometry.Kahler.Disconnected](../LeanGeometry/Geometry/Kahler/Disconnected.lean) |
| Potential | `ddbar_disjoint_union_counterexample` | [Geometry.Kahler.Disconnected](../LeanGeometry/Geometry/Kahler/Disconnected.lean) |
| Volume | `IsKahlerRicciFlowOn.canonical_second_mixed_zero` | [KahlerRicciFlow.IntersectionGrowth](../LeanGeometry/KahlerRicciFlow/IntersectionGrowth.lean) |
| Volume | `nef_mixed_vanishing` | [Geometry.Kahler.Intersections](../LeanGeometry/Geometry/Kahler/Intersections.lean) |
| Volume | `nef_class_zero_of_trace_integral_zero` | [Geometry.Kahler.NefRigidity](../LeanGeometry/Geometry/Kahler/NefRigidity.lean) |
| Volume | `firstMixed_eq_zero_iff_of_nef` | [Geometry.Kahler.NefRigidity](../LeanGeometry/Geometry/Kahler/NefRigidity.lean) |
| Volume | `nefNumericalDimension_zero_iff` | [Geometry.Kahler.NumericalDimension](../LeanGeometry/Geometry/Kahler/NumericalDimension.lean) |
| Potential | `exists_exact_potential` | [Geometry.Kahler.Potential](../LeanGeometry/Geometry/Kahler/Potential.lean) |
| Potential | `ddbar_lemma_on_components` | [Geometry.Kahler.Potential](../LeanGeometry/Geometry/Kahler/Potential.lean) |
| Potential | `ddbar_lemma` | [Geometry.Kahler.Potential](../LeanGeometry/Geometry/Kahler/Potential.lean) |
| Potential | `ddbar_lemma_iff_preconnected` | [Geometry.Kahler.Potential](../LeanGeometry/Geometry/Kahler/Potential.lean) |
| Potential | `isExactForm_iff_exists_ddC` | [Geometry.Kahler.Potential](../LeanGeometry/Geometry/Kahler/Potential.lean) |
| Potential | `h11ToDeRham_injective` | [Geometry.Kahler.Potential](../LeanGeometry/Geometry/Kahler/Potential.lean) |
| Volume | `IsKahlerRicciFlowOn.bounded_topPower_iff_bounded_volume` | [Bridges.Kahler.VolumeNormalization](../LeanGeometry/Bridges/Kahler/VolumeNormalization.lean) |
| Potential | `exists_kahler_exact_restriction` | [Geometry.Kahler.ComponentPotential](../LeanGeometry/Geometry/Kahler/ComponentPotential.lean) |
| Potential | `exists_ddC_of_connected` | [Geometry.Kahler.ComponentPotential](../LeanGeometry/Geometry/Kahler/ComponentPotential.lean) |

Private record digests (SHA-256) in review order follow.

| Review | Record | Digest |
| --- | --- | --- |
| Potential | expectations | `5411965e3b7c9cfb57133f0666fae29d1b4bc48fed45cadf741d4143c64482c2` |
| Potential | old-review | `409414c98f5c18855dd353f1725cf8bf2ee017d640343ea566e29187498d5f4e` |
| Potential | relocated-initial | `94cfb784d13e00365d2bc2d85918148781955d5ee2f356aab87c23860703d145` |
| Potential | verdict | `0ea9622362852d77224cba5b8bc2ba399a64aaf6f00b8bd88f5c33a7e7058191` |
| Potential | delta-24d0d28d | `54691bda6f0c26bcad80e4a0928e52938517263aca3a8b8cd8bb2f07a4ffd551` |
| Volume | expectations | `4c919cc41d8eb8ba12e3cd783dd67be99fa9daa579ada1c2c989d9245247930f` |
| Volume | initial-review | `f85f4b12837da6720ff2988ef8cd595cfa104123feb5d4a96112c601083da862` |
| Volume | relocated-initial | `9f13e8f0065d42fccf1bcc07c707de5a0b454b96e9af74c4f33c5fdebe19a2c3` |
| Volume | relocated-review | `0cfb2f12c52e47a0b58e71fb14bbb57d9a23d570e15f0d1000c9c3de3affe8c8` |
| Volume | verdict-896141a3 | `370b52bcd98be7b12b7681b7e5c33c2dc25f3b47f51439978c4bd7448939be02` |
| Registry | review | `35abdd101e35c65dbdd0031d39e55fea96915ab932fc30721400765981fa7395` |

The separate registry review at `24d0d28d` checked the complete
Lake target set, twelve target mutations and thirteen malformed
audit controls. Synthetic audit output was used for the controls.

The post-repair run passed 193 Python tests, verification of all 13
skills and the five individual topic probes. Two isolated applications
used just the CalabiYau provider for failure of a positive uniform
bound and the Disconnected provider for both counterexamples, with
the usual inspection utilities where needed. Focused and integrated
dependency results must remain separate.

### Affine length and the tangent norm

The first strict expansion at `308fcd78` **failed** in
`Geometry.Geodesic.Reparametrization.Affine`. The earlier trial
changed priorities after loading Qin. Changing the actual declaration
priorities affects compilation inside Qin too. Affine has 87 transitive
importers in the new closure. The old theorem used the model norm and
omitted a section variable providing a Riemannian metric. With the
lower fallback priority the metric was selected while elaborating
the statement, making that omission impossible.

At `91c38b66` remove the unused section variable and its corresponding
omission, retaining the three others. The [length identity](../external/differential-geometry/DifferentialGeometry/Geometry/Geodesic/Reparametrization/Affine.lean)
still applies to a differentiable path on a closed interval, allowing
equal endpoints, and to a positive affine slope. There is no new
metric, finiteness, nonzero rank or manifold assumption. Original
and revised focused prints, including the reported axioms, have the
same SHA-256
`a570c19905198c7905c29ffb76bb2bd6f4750ee7896836a3deb96a04c32f3950`.
These are printed comparisons and can elide proof details.

Keep the failed run and diagnostic logs. All 134,072 products of
the approved lectures build still matched individually. Discarded
all 24,193 additional unverified products before the new strict run.
Its only reuse parent is the approved `7e71fa87` build.

### Radius of the local geodesic

At `91c38b66` the strict build passed Affine. It then failed in
`Geometry.Exponential.Intrinsic.Geodesic.Basic`. The original compiled
type of `exists_maximalGeodesic_local_properties` uses Qin's tangent
norm from the model space. The ascription of the initial velocity to
the model does not force this choice. Selecting the bundle metric
would contradict the original omission of that hypothesis.

At `9b4128b7` restore the original instance priorities for
[just this theorem](../external/differential-geometry/DifferentialGeometry/Geometry/Exponential/Intrinsic/Geodesic/Basic.lean).
The statement and proof text, the two actual calls and all omissions
remain unchanged. One positive radius at a given point works for all
initial vectors in the open model ball. For each such vector the
time interval contains the closed unit interval. The independent
source review checked 48 downstream bundle omissions across 12 files.
The focused printed comparisons with the original each gave 192,982
bytes and SHA-256
`f607111d3536cc50416c9a110bc90a9c0604fb72d1e8cff5c20411e8ae2b87a7`.
These probes contain hash-command linter notices. Check the complete
type expressions from the new producer separately.

The second failed build changed none of the 134,072 approved products.
Discarded its 24,913 additional products after checking the manifest
and every digest again. Preserve both failure logs. Restart from
the same approved lectures parent.

### Integrated build and Qin comparisons

The strict producer at `9b4128b7bb5e59c93326a2d99bd94deba9b93f24`
used `7e71fa87` as its verified parent. Its record SHA-256 is
`55d374ceb7c279b81fded47cc6334f652023efeda96a0e761b978e835b0b1db6`.
Build, test and external audit passed in 42m50s. The 161,016
product hashes were checked again around the import, sample,
independent client, library axiom and knowledge map checks.
The library audit covered 27,134 declarations including 16,347
private declarations in 1,812 modules. The five external scopes
accounted for 40,421 declarations including 11,751 private ones
in 1,571 modules. Both reported only `propext`, `Quot.sound`
and `Classical.choice`. The 193 script tests and 13 skill checks
passed. The narrow, disconnected and Calabi–Yau examples and
13 provider and order checks passed separately.

The first file scan missed a linked output directory in the private
build. The repeated comparison used all recorded index paths and
verified their digests. In all 1,502 maintained Qin modules the
25 renamed declarations and 92 resolved uses have their expected
owners and callers. The 30 adapted sources in the expanded closure
match the pin after reversing just the enumerated edits. All 1,383
original module declaration counts agree, totalling 30,996.
Keep the two tangent priorities at 70 for clients. The model norm
is unchanged in both repaired statements.

The public constant tables of those modules have 22,294 physical
rows with 22,161 public names. Compare types as expression graphs
with binder and universe information, including all implicit arguments.
The explicit name map pairs 25 declarations and their 33 generated
descendants. **22,229** types agree exactly after those substitutions.
Keep the raw failure on the other **65**. An independent second pass
classified every residual and ran 203 mutation checks. None affects
the 812 modules depending on the tangent norm definitions, including
that module itself. All 133 private-name rows in the public tables match.

- For 62 public rows only the numerical identifier before
  `_hygCtx` changes in generated binder names. There are 33
  one-to-one pairs of module and hygiene identifiers.
- For `concreteConn_leibniz`, `embedDeriv_smul` and
  `smoothVectorFieldToDerivation_smul`, Lean now projects the scalar
  action from Qin's module instance. The 22 underlying arguments
  agree. The projected action equals the explicit Qin action by
  `rfl`. Typed applications of all three theorems using that explicit
  action passed against the original and adapted imports, with
  matching axiom lists and `assert_no_sorry`. This comparison uses
  only Qin. The separate joint checks select the official Tau Ceti
  instances when both packages are present.

The type comparison covers the entire public table of each dependency.
Body comparisons below have a smaller scope. Neither result makes
a claim about arbitrary instance searches outside the tested clients.

### Integrated child comparison

The standalone witness in the nine Qin imports checked 75 physical
records. The integrated witness checked 88. The 47 direct names reach
the same 3,333 Qin constants through the same 22,420 internal edges.
The first comparison reported five body differences and 38 one-sided
owner entries. The corresponding 19 generated proof names belong
to renamed declarations. Pair them by full name, body reference and
provider inside the verified set of 33. Both original diagnostics
were reproduced before the correction. Seven mutation checks passed.
There was no remaining standalone difference. In the aggregate,
`KAWA.kahlerVolume.congr_simp` selects VolumeRatio in place of the
former SmoothFamily and `HasDerivWithinAt.congr_simp` selects Pow
in place of Add. The duplicate types and proofs agree.

All 432 original child rows are accounted for. The strict comparison
confirmed the [focused findings](#focused-verification) for all 430
retained types and bodies, the two omissions, all extra records and
the dependency comparisons. With explicit supplemental imports in
20 of the 35 entries, all 28,701 former public exposures are recovered.
See [narrow clients](../docs/kawa-imports.md#qinbridge-imports) and
[auxiliary probes](../docs/p8-inventory.md#auxiliary-targets-in-the-integrated-child).
The 21 [independent decisions](#p83-independent-source-decisions)
match the verified providers and results. The subsequent vendor
repairs did not modify the reviewed statements, proofs or clients.

The public export covers 1,812 entries, 7,871 modules and 446,280
physical records. All 1,765 previous entries preserve the selected
providers, type fingerprints and axioms for the 428,504 visible names.
The 213 new public rows have the same providers through their direct
entries and through PotentialAndVolume. The two old Lake projects
are still present. Retirement, hosted coexistence and final PR
certificates are separate checks.

## P8.4 · Coexistence and retirement

### Proposed replacements

P8.3 is preserved at `8fa2ce7c`. Keep both original projects at
[the historical tree](https://github.com/FilSid/LeanGeometry/tree/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA)
throughout coexistence. The original subtree ID
`ac7f9a15cdce8abdcb23f59bc73d7eca1e14d329` agrees at both
revisions. The original in-project kernel check replayed 3,060
safe declarations across 221 modules, including 2,203 theorems.
The transitive check found only the three standard axioms in
84,435 constants.

The [proposal at 964acf06](https://github.com/FilSid/LeanGeometry/blob/964acf06fa15c004892c6ff9d3a049e600c2815a/scripts/p8-proposed.json)
is separate from the deployed registry. It covers every historical
public row. Seven names have several physical owners. Keep all
1,728 rows when checking the 1,716 distinct targets.

| Owner | Historical inputs | Public rows | Live declaring modules | Registered tests |
| --- | ---: | ---: | ---: | ---: |
| KAWA | 357 | 1,516 | 187 | 166 |
| QinBridge | 71 | 212 | 47 | 36 |

The [original lecture](../LeanGeometry/KahlerRicciFlow/LegacyLecture.lean)
and [integration](../LeanGeometry/KahlerRicciFlow/LegacyIntegration.lean)
helper names have opt-in aliases in `KAWA.Legacy` at `08af16ba`.
Each of the 416 proof aliases has the original theorem as its body.
The two size functions preserve the original abbreviation hint and
reducibility. Both module inventories have exactly the intended rows.
The [ordinary client](../test/independent/KahlerAuxiliary.lean)
checks the original provider and exported alias, exact type, universe
parameters, body and historical axiom set. The [module client](../test/LeanGeometryTests/Kahler/Legacy.lean)
checks the public imports. The unchanged trusted and candidate literal
generators agreed on 19 focused batches for the 418 records. Both
readers accepted the outputs. An incorrect provider and duplicate
mapping were rejected. These checks preserve the original compiler
names without requiring direct references to them in certificates.

### Restoring verification

The [client runner](../scripts/check_kawa.py) checks the two
independent output streams against the import graph, including
physical duplicate declarations, axiom lists, private declarations,
source counts and dependency edges. It checks competing providers
through isolated imports and reruns the registered clients on stdin.
The original QinBridge edge filter recorded 3,111 relocated edges.
The independent comparison at `46602452` found and restored all
15 additional private references into the lecture modules. Thirteen
reach ComponentPotential and two reach UniformComparison. All previous
edges and non-edge output were preserved. The earlier log fails the
new cross-package check.

The [kernel port](../scripts/kawa/README.md) at `741d8609` derives
the actual closure, including private imports, from the given roots.
Keep original and relocated records, direct kernel results and
independent source recompilations separate. Check the raw logs and
each fallback. The local Git source comparison used the original
Qin release at `260d78bd`. All five source maps passed.

The [temporary workflow](https://github.com/FilSid/LeanGeometry/blob/964acf06fa15c004892c6ff9d3a049e600c2815a/.github/workflows/p8-rehearsal.yml)
has SHA-256
`e3bd271750db0a2b2d8b705de9ffb6b8d51e564bf36916dd375061c6bbe8b103`.
It checks matching parent and child toolchains and all nine parent
dependency records before reusing the completed parent's locked Git
dependencies. The two approved proposal digests for the rehearsal are
`30198c8edebb2bd5a23a66b2126531e5fcbb32ac49e2c06eed54707df53b3bc0`
and `b61af6d2253bcfca429369c71d3173788e372b64e5e19c768dbbdcafa2b556f0`
in table order. The deployed policy validated both historical and
successor inventories locally. The preflight at `964acf06` covered
28,258 paths for both readers and the ordered local merge. This was
a scope check only.

### Joint verification request

Both original text suites and their audit tables passed locally. The
relocated project replay matched the proposed 187 and 47 modules and
two import entries. It checked 3,513 safe records including 2,624
theorems and 84,887 transitive constants. This focused run used a
separate build of the two alias modules. The two external replays
are distinct checks.

This revision requests the hosted rehearsal. Check the exact event,
run, attempt, project and external transcripts before relying on
any results. Both original packages are still active.

[Run 52048844260](https://github.com/FilSid/LeanGeometry/actions/runs/52048844260)
at `bb82761e` passed deployed scope and failed on both runners before
any project build. Lake 4.36 fetches with `--filter=tree:0`. Its checkout
needed `501eafb7ebff36206265263f5ef70166d6d7f9c7`, the root tree of
the locked Mathlib commit. A filtered repository reproduced the failure
and the isolated fix. For the retry, only the three `lake env true`
preparation commands may fetch missing dependency objects. All policy
and verification steps still disallow lazy fetches and replacement
objects. Independent review confirmed command placement and the
workflow digest
`44108407c552ff9bf00e9339be1d67cc19878efd28ba850cd9315453ea421a61`.

### Frozen coexistence checks

Local verification used [155b3a78](https://github.com/FilSid/LeanGeometry/commit/155b3a78d3de597c22af5189459821dd336035ca),
tree `b07b08831946a052ba92c45ad3ddcb07c24142e4`. The deployed base
remained `a6d0c393`. The reviewed strict build record has SHA-256
`aee1fba8af49aee98994791f770692e6e23934e672f73bccfac0f444f4faac66`.
It used the approved P8.3 build. Only the two alias modules, the new
registered test and the test driver produced changed outputs. The
record covers 161,064 products. All three strict commands passed.

- Root audit, 27,552 declarations including 16,347 private in 1,814
  library modules. The test inventory has 352 modules. Both DLS clients
  and 29 knowledge-map imports passed.
- External audit, 40,421 declarations including 11,751 private in 1,571
  maintained modules across five source maps. Only the three standard
  axioms appeared in either audit.
- Both proposal records passed the four deployed replacement commands
  and complete log checks. KAWA covered 3,019 physical declarations in
  187 modules, QinBridge 494 in 47. Their combined log hashes in the
  same order were
  `2ba242f34aa4cfa317e3e1e47c91781f43f02368688de0328444daea0457b4f7`
  and `cd710c4291056b628eb8badc42fdd066b07769e2f6ce20815694a49fb9e9b5a7`.
  These runs exercise the proposals while the original owners are
  still active.
- All 202 relocated text and public clients passed. There were 12,164
  lecture edges and 3,126 integration edges including the 15 private
  calls. All 3,095 subject records and 418 aliases match the replacement
  audits. Direct project replay checked 3,513 safe entries including
  2,624 theorems across 236 modules with 84,887 transitive constants.
- The full diff and ordered local merge each contained 28,258 paths.
  Both readers agreed on coexistence, child alone, parent after child,
  joint removal, cumulative child and cumulative joint projections.
  Sequential and direct removal produced the same projected tree.
  Seventeen invalid changes were rejected, including a premature
  parent edit, parent-first removal and loss of a P7 record. These
  isolated Git projections establish selection and mapping behavior.

#### Provider and helper comparison

The independent reviewer reconstructed 1,728 historical public
occurrences before reading the relocation. The 1,310 ordinary entries
kept their names. All 418 alias decisions passed individually. Of
the forwarded originals, 336 retained literal types and bodies,
seven changed only names in bodies, and 75 changed binder names
in types. No helper required an instance substitution. The pre-exposure
manifest, per-alias review and verdict have SHA-256 digests
`4df1e592773cf3bb6df1636282b2cc9a22ee0b8c944858e6ca1c395ef803488b`,
`fea4a288ceb2182a1f2db7ac52a9863285e3c9ead436806c28cc6f2a7bd12f17`
and `e6d264791316330b5a42cc411598735a9e28da8fb2b9d847d5dbb1d09123abd5`.

Both readers verified 250 direct client batches. Each exercised the
advertised provider, printed signature, placeholder check and axiom
list. Keep the additional GreenIdentity provider for
`KAWA.complexLaplacian.congr_simp` alongside the two historical
providers of that name. The physical comparison covers 1,729 pairs
in 234 modules. It has SHA-256
`d63fa83859e209d7dc70c61781fea7e7046e4f3d0db9881c28e0b0863c355003`.
The deployed expansion gives 1,718 entries and the development reader
gives 1,716, with the same 1,716 distinct names. Only a comparison by
module and name can check every provider.

A separate grouping trial exercised 49 public clients, preserving
all 1,729 pairs and keeping each competing provider accessible through
its direct module. The largest client and Lean output together used
51,715 characters before report framing. The same globals printed
differently in 12 cases through the broader imports. Five comparisons
with `pp.all` enabled and `pp.notation` disabled reproduced the same
signatures and type expression representations byte for byte. The
differences were notation for differentiability and the manifold
derivative. Recheck actual certificate sizes, provider coverage and
the live PR separately at publication.

#### Offline retirement checks

At the coexistence revision, 203 Python tests, six pipeline checks
and verification of 13 skills passed. The first removal draft exposed
an incomplete CI fixture. It did not supply the relocated client
runner or its two tables. After fixing the fixture both projected
states passed 205 tests. The independent recording-tool checks rejected
all 46 forced project-command failures across the two drafts and
tested 150 workflow status combinations. With the live catalog port
the projected joint deletion passed 208 tests, 498 graph selections
and 549 source links. No deployed setting or repository branch was
changed by these projections.

The hosted [second run](https://github.com/FilSid/LeanGeometry/actions/runs/52049231169)
is bound to `155b3a78`. Verify the three job records and complete logs
at the same attempt. All preceding checks are local. Keep the original
projects active until full coexistence verification succeeds.

#### Original and relocated Qin replay

The original project tree at `8fa2ce7c` still matches `155b3a78`.
The preliminary relocated run completed but its final integrity check
failed. The Python parser had been tightened after launch. The
wrapper retained the old script, its diff and the failure. A new
uninterrupted run used all four frozen roots and checked both script
and Lean driver digests after completion. It verified the pinned Git
tree `260d78bde1734eea2c25ed8b015c254d680f481f` and all 1,383 source
and compiled header pairs, including 30 adapted files.

Both complete transcripts gave the following totals per provider.

| Method | Modules | Safe records | Theorems | Unsafe | Partial |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct replay | 1,362 | 29,975 | 24,576 | 3 | 14 |
| Source recompilation and full record comparison | 21 | 1,003 | 851 | 1 | 0 |

The 18 unsafe or partial generated records are outside direct replay.
There are 30,815 unique safe names and 163 identical duplicate
theorem records. Both transitive checks covered 115,297 constants and
only the three standard axioms. Each fallback was a deterministic
kernel timeout. The same 21 modules needed recompilation, with
different first declarations in `MetricCompatibility.Inverse`.
The private-object check located all 42 named records and checked
the module counts. All 21 affected source files were unchanged.
A different private proof, conflicting duplicate theorem, wrong
provider, incorrect count and an excluded record all failed their
respective controls.

| Local artifact | SHA-256 |
| --- | --- |
| Original verbose output | `f9fa9cdefefc46d8eb77cfbc6a43ad6dd86ee73d1e1eb4dc205e3cd714d6ca2a` |
| Frozen relocated output | `d5917c2655dc37a2f642a84f51147d86aa0e21c73c36999824fff2de4ae842b2` |
| Reconciled 42 timeout rows | `52784b4d7b5ff6ba7e9b8d6980b29e759ea0bff4f6e544cd4a4e79efd2c8e8d8` |
| Fresh relocated private-object check | `003a1bcb97ab57cc0acfb1e1c2fbfcf39d7fcd1c45dfea556e51dcc447205e19` |

#### Coexistence review and downstream client

The preservation reviewer recorded the original clients and statements
before seeing the relocation and recorded an initial judgment before
reading earlier reviews. Both projects passed that comparison at
`155b3a78`. The review includes all 49 proposed groups. It covers
the original Lean development and its restrictions. It gives no verdict
on a later removal, a hosted job or additional claims from the paper.

- All 2,628 original KAWA declarations and all 212 public QinBridge
  declarations survive. Of 220 private QinBridge rows, two unused
  syntax records disappeared. Both were axiom-free and had no incoming
  uses. The other 218 retained their types and bodies under the
  reviewed renamings and reflexive instance equalities.
- Nine of the 12 differently printed signatures still contained
  omissions with `pp.all`, although the underlying expression output
  was complete. Enabling deep terms and proofs and raising the print
  budget eliminated every omission. The five pairs of imports gave
  byte-identical output, 16,352,022 bytes on each side.
- A separate Lake client with just one direct dependency on the root
  verified the ten inherited Git pins and its actual search path.
  Both module modes passed for nine imports. These 18 invocations
  exercised 34 applications and 46 checks of declaring modules and
  axioms. The client used existing products without a build or cache
  restore. The reviewed build matched before and after the run.
  Repeat this client after rebuilding without the old projects.

| Local record | SHA-256 |
| --- | --- |
| Original expectation manifest | `6713b45e617ec3c6b3e9e405044b9259ce5ca2e311d1a095ec6702d41aa9dc1d` |
| Initial judgment manifest | `ac8480a21e66a97f77504bcfce88cfe2ecd4745a6dabc7b97932f28eedfc113b` |
| Preservation verdict | `e22bd54c445ca867fa2806f41788a849004f37a68b44669f64c4f524dafd620a` |
| Complete review manifest | `3c5748dc111a1e238fccc04d750f78763326f5ab297634c43d88357b4109ba8b` |
| Expanded comparison log | `15d539456c2a550e1dfad529d0e96ad1b9cceab361a3acf2b8a58fe4f26b6ef8` |
| Downstream client result | `014b3bac84984fb11ad2fc3da79ac3b878243e4c92986f0fb20dfc814e5fd564` |

#### Hosted results and outstanding readback

GitHub reported success for all three jobs of
[52049231169, attempt 1](https://github.com/FilSid/LeanGeometry/actions/runs/52049231169)
at `155b3a78`. The run and attempt-specific jobs responses had
SHA-256 `035bb8d576307ed16e1d69cdb71311fcbaafe85d22289daa45a6b479f02c97a8`
and `70b4b13bfe0ad2e17c8dfd9846a7c1596319fd7eb7e87e37a4b28b1a386a2fa4`.

| Job | Time | First readback |
| --- | --- | --- |
| [Deployed scope](https://github.com/FilSid/LeanGeometry/actions/runs/52049231169/job/160936059650) | 8 s | Complete log and policy markers |
| [Historical projects](https://github.com/FilSid/LeanGeometry/actions/runs/52049231169/job/160936119165) | 1 h 00 min 29 s | Complete log and independent fallback review |
| [Root and successors](https://github.com/FilSid/LeanGeometry/actions/runs/52049231169/job/160936119101) | 1 h 58 min 33 s | Step statuses only, full transcript still required |

The scope and paper logs received as UTF-8 have SHA-256
`bb13785e4348e3e2e8ec8050e6b3ff38c8c78c9371e22ea2d4e0d66cdcc51c65`
and `760ba47419e6f68eead8d2f38ee83a3d61681b60667ff8bb330f670de2d4f767`.
All 180 parent and 35 child test and audit markers matched in order
by project. The 221-module original project replay matched the local
transcript. All 1,383 original Qin modules were accounted for.
Independent review of the 21 fallback records matched each module,
declaration, count and original source. The per-fallback table has
SHA-256 `62bb8abf9c345174f94760c4155ed259e2500dc801488eff91d83ed8c81db7a7`.
This review covered the hosted transcript. Only the local run provided
objects for independent inspection.

The connector closed the root log transfer and the environment denied
the redirected download. The W3 reader rejected the incomplete set.
Keep the original projects active until the complete hosted logs pass
all checks. The local adapted replay is a separate control.

The revised offline projections at `d9dcc3cf` passed 205 and 208 tests
respectively. In the intermediate projection 159 links in the frozen
parent documentation need the historical tree. Each resolved at
`a6d0c393`. The drafts direct readers to that revision and restore
local documentation when the parent retires. The cumulative projection
had no missing local Markdown targets.

#### Complete joint readback

The maintainer authorized one isolated `actions: read` job to recover
[the original root log](https://github.com/FilSid/LeanGeometry/actions/runs/52049231169/job/160936119101).
[Reader 52062777988](https://github.com/FilSid/LeanGeometry/actions/runs/52062777988/job/160979437183)
ran once at `c8ea49b8`, with read-only Actions and metadata permissions,
no checkout and no candidate execution. It checked the job identity
and copied the original bytes. The reader was removed at `72a23abf`.
The resulting tree matches `dcde8e4c`. The reader provided no build
or acceptance verdict.

- Archive 17956359904 contained only the requested file. The verified
  archive digest is `104dc2719a8a802f9f4c4bbd90fdc3de4f0e135be61d3f553366402ee737a137`.
  The restored log has 13,775,455 bytes and SHA-256
  `8ea7eda67c87b83e6af2ca3d784b348b75ba869e6ef453083dd058f46558d76c`,
  matching the original job download receipt.
- The unchanged W3 reader verified the three complete logs, actions,
  attempt, event, commits, tree and pins at `155b3a78`. The first
  independent reader expected just two full audits. Two additional
  clients used the same summary format. The revised offline review
  checked all four summaries in their own command ranges, including
  349 named Ilmanen axiom checks and eight Q-valued checks. It bound
  seven UTF-8 segment starts to their exact offsets and runner
  timestamps. Original bytes and failed checks were retained.
- All 26,067 lines from 14 independent clients matched local output.
  The sorted external inventory matched in all 1,571 modules.
  The four phases for each of OpenGA, Qin, KAWA and QinBridge matched
  the trusted commands, exits, signatures and recursive audits.
  The two adapter scopes covered 163 and 4,079 physical entries.
  The two proposals covered 3,019 and 494. All 202 relocated clients,
  seven duplicate groups, 15 private dependencies and all 236 modules
  of the project replay matched.
- The hosted pair of Qin transcripts produced 42 fallback rows
  identical to the local pair, SHA-256
  `52784b4d7b5ff6ba7e9b8d6980b29e759ea0bff4f6e544cd4a4e79efd2c8e8d8`.
  The log comparison passed with SHA-256
  `7db28e02d44286b6377da742543e279211cdc013b3ffc5076f67638946037f45`.
  Keep the raw hosted transcript distinct from local product evidence.

The separate log reader (SHA-256
`758a77f5a8e1e4eed50cb9f482f1fbd1db8db0aeba3a61a42003c0c7d56453f2`)
passed eight test groups including 89 new negative controls.
Independent reconciliation confirmed the source IDs for all 1,383
modules per provider and all 21 pairs of fallback records. The
adapted transcript describes its hosted source basis separately.
As migration author, Codex confirms preservation at `155b3a78` under
the reviewed restrictions, including componentwise constants, the
given all-time solution and one bound for all nonnegative times.
This supplies the coexistence prerequisite only. Each retirement
still requires its own review, build and new reports.

### QinBridge retirement

The rollback point for the first retirement is `8f1040ee`. Commit
[58ab037c](https://github.com/FilSid/LeanGeometry/commit/58ab037c3c6118ddabfd6075f2df938fdc833dee)
removed 74 paths in the child, retired its build route and installed
the exact reviewed entry `b61af6d2253bcfca429369c71d3173788e372b64e5e19c768dbbdcafa2b556f0`.
The root now checks the registered client sources and the two integrated
audit tables. Both P7 entries and all 384 parent-owned files stayed
unchanged. The temporary hosted trigger and proposal code left the
tree after the joint review. No required check or trusted selector changed.

At main `a6d0c393` both readers selected the root and the still
active KAWA project on 28,332 cumulative paths, including the ordered
test merge. This compares scope only. The checkout passed 205 script
tests, six pipeline tests, the 13-skill check, lock, imports, source
maps and sample checks. The approved strict producer inherited
`155b3a78` with all 161,064 products identical. The active parent
also built under its own lock with no child project. Its 163 text
tests, 2,628 declarations and 12,164 dependency edges passed. Its
two tables matched the originals.

The new child successor record covers 494 physical entries, 249
private, in 47 modules. Its test replay differed only in seven Lake
progress counters. The 14 root clients, 202 relocated clients, 250
direct batches, 49 grouped import checks and ten expanded printing
runs passed. The integrated replay again checked 3,513 safe entries
in 236 modules. The 1,383 Qin modules again had 1,362 direct successes
and 21 complete recompilations. Only the current transcript digest
changed in the 21 private-record comparisons.

The new independent verdicts cover the 32 bridge aliases and all 213
physical routes, including GreenIdentity. As migration author, Codex
confirms the preservation claim at this revision with the same
restrictions as the coexistence review. These judgments do not clear
the removal of KAWA without a separate review of its new state.

| Child evidence | SHA-256 |
| --- | --- |
| Strict producer | `9a020414c8b59aebd8d581a5ae7ca62690a05748bd5be9efc52e256fca8a4c5f` |
| Active parent verification | `90edecaee9050c4313d1e7a1a2bc4801f1c6ccfcb85538fbcb9e3e337aa26d04` |
| Successor log | `d5899648ff188f3b2490fc94ff0535e7e6692562fdf97c7165a1f2f31645f2bc` |
| Private timeout comparisons | `3d0f8774b3cdb6cfdff14eee4e0dae07f1ea5e949c8366850c2e909eb67a4e66` |
| Alias review manifest | `4c852589c77b9801c4654bf846d5a0f2aa49bfafa0cb466664e90c98e623d218` |
| Preservation review manifest | `4920c708def824b60e9b730a7458c3de1bb944b31f76b0ed91f63fde5b481ff1` |

Seven current main certificates and one replacement report passed
both readers for the transition from `155b3a78` to `58ab037c`.
The largest main report has 54,096 characters. Physical coverage
is 212 mapped pairs and one additional pair in 47 providers, with
none outside scope. Real Lean replay matched. Omitting a provider,
claim, review, phase or required log failed the respective check.
The cumulative P7 and P8 reports against current main remain a
separate obligation at delivery.

The local archive `LeanGeometry-P8-4-child-evidence.zip` has 3,139
files and SHA-256
`a0294c0253cb25ced34e33180d09100d038b94dba7443e2901932792125319f4`.
All entries were read back and compared with the originals. The
archive includes the coexistence records, recovered hosted logs,
current producer, reviews, reports and test evidence. It excludes
compiled caches and the parked dependency trees.

### KAWA retirement and clean build inputs

[39205257](https://github.com/FilSid/LeanGeometry/commit/392052573474e8c5cdbb4981545afaf2fbb10e56)
retired the parent after the accepted child. The rollback is
`9b974387`. The 363 retiring paths include two moved explorer files.
The live [paper index](../papers/Tosatti-KAWA/README.md) retains
historical evidence, sources, limitations and references to the
integrated tools. The [catalog](../scripts/kawa/catalog.py) now
checks the integrated [public inventory](../docs/kawa-audits/axioms.tsv).
Both paper entries match the joint proposals. The two earlier entries
are unchanged.

The trusted and development readers selected only the root, with
four retirement scopes and all five external packages. Both actual
branch and ordered merge comparisons covered 28,709 paths at
`a6d0c393`. The scope record has SHA-256
`b331cdca2bcf9f170d6f0a72e4afbba46b8b67e817efeda0d4bf395b9997360f`.
The actual tree passed 208 tests, six pipeline checks, imports,
samples, skills, pins, source maps and the catalog tests with 498
graph items, 683 edges and 549 public source links.

The standalone build started on tree
`a95033f70dc7bcd02fe5e2aa982e0925ccff4a3a`. Only verified build
and configuration outputs from the child producer were released
after the archive check. The new checkout has its own ten locked Git
source directories with no object alternates. Neither paper has a
package configuration, lock, toolchain or local dependency directory.
The pre-build inventory was empty and all six separate build volumes
were new. The input check has SHA-256
`284bdb2273c999765c7b4dd359d2d008583b9543c1b859d0f1b0a77bd29dab2c`.
The producer was invoked without reuse. This records its starting
conditions only.

### Standalone build recovery

The first cold invocation at `39205257` failed in the root build
with a disk write error (ENOSPC). The first failing module was
`DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Defs`.
Lake exited 1. There was no test or external step, record, approval
or reuse. The preserved strict log has SHA-256
`609848dbab2b23824b35c85e813121177eafbde088bc875452e9b7c6563f29bc`.
Sizing from the child footprint missed 7,692 temporary compiler
inputs archived earlier. Full cold production recreates them.

We discarded the failed outputs, verified the empty inventory and
matched the ten locked sources, tree and toolchain to the original
preflight byte for byte. The retry started with three new dedicated
memory volumes and no parent. The separate parked project caches
were released after checking all 1,606 module traces, which were
retained. The 63 original Qin fallback products were matched to the
21 source comparisons and archived separately with SHA-256
`15448616e8b00d48e28e6fb802ad87c5d87782cfed9c0407fc1f5621917e64ca`.
Historical Git, source, logs and reviews remain available. The
standalone build receives no artifacts from these archives.

### Hosted cold verification

The maintainer authorized a temporary verification workflow and
parallel P8.5 development. [Run 52079336724](https://github.com/FilSid/LeanGeometry/actions/runs/52079336724)
uses a separate [workflow commit](https://github.com/FilSid/LeanGeometry/commit/13520f58e09cfd12356d3baefcdd3bb61f6a3f03)
on `verify/p8-cold`. Only the workflow differs from `39205257`.
The job checks out the latter commit and its exact tree. It checks
the cumulative scope with main at `a6d0c393`, uses read-only contents
permission and retains no checkout credentials. It installs the pinned
compiler, fetches locked sources and runs the strict producer without
a parent or downloaded build cache. The plan includes all four
replacement checks, current library audits, text clients, the project
and adapted Qin replays and a final product comparison. Collect raw
logs and digests as an artifact even on failure. Validate each artifact
against the GitHub run, job, revision and contents before relying on it.

The local invocation already underway can supply local products for
clients, independent review and incremental verification. Keep the
two runs separate. Do not transfer an approval by revision alone.
No additional local cold build is planned. The temporary workflow
is outside the integration history and confers no PR approval.

## P8.5 · Routine contributions and verification

### Review and check costs

The [contribution guide](../CONTRIBUTING.md#before-opening-a-pr)
starts from a statement, source and real application. At `83abef6e`
the branch checker and PR collector stopped requiring certificate
reports on ordinary main-library changes. The tested merge and both
GitHub PR identity reads remain mandatory. Independent mathematical
review is a separate condition of acceptance. A green receipt alone
cannot grant it. The existing main reader still governs this migration.

The W4 East comparison used the real three-path proposal at
`cbe38cf4` against `e703bd9f`, its independent judgment and an ordered
local merge. The six control scripts at `39205257` match the East base.
Five alternating timed pairs after warm-up gave these median wall times.

| Offline component | Control | Proposed at 83abef6e |
| --- | ---: | ---: |
| Branch check | 1.709 s | 0.792 s |
| Collector with simulated GitHub responses | 2.602 s | 1.134 s |
| PR metadata reads | 2 | 2 |
| Certificate comment reads | 2 | 0 |

The new draft needed no claim fields, issuance, separate comment,
link or replay. Each of ten controls failed as intended, covering
identity, status, metadata availability, description and CI coverage.
The control had invoked the build, tests and external verification
both at production and issuance. Warm runs can reuse work. These
numbers exclude proof and review time, hosted CI, the network, issuance
and replay. Other work ran concurrently. They measure the two readers,
not overall developer productivity. The local comparison manifest
covers 167 files with SHA-256
`6c46b2b69af6f5023cf0a6f46bf401385672a45d772d1378f395fe9b6b5964e1`.

### Independent findings on the first revision

The first combined script suite passed 216 tests. Independent review
of `79261dc1` nevertheless found two regressions on ordinary PRs.
A changed client could have no exercise, and private axiom traversal
would depend on candidate code alone. The review also reproduced a
pre-existing mismatch between a provider inside a permitted module set
and its actual occurrence in a local log.

- `1e18a977` retains live, distinct exercises. Recheck changed groups
  and all groups on an unknown predecessor. Ordinary edits can drop
  the old probe prefix. The syntax check cannot judge relevance.
- `37a05320` deploys the base auditor for root and vendor traversal
  on routine builds. The recorded-command test used the actual 1,571
  maintained modules, including both adapter sets. Substitution of the
  prepared auditor failed the digest check. That test did not run Lean.
- `86b10d69` keeps both Kähler applications intact. The base selector
  limits table generation to the transfer or an uncertain transition.
  The default path retains the exact comparison on this migration.

### New handoff

The private exercise started from `16af22a1`. The sealed task and
decision criteria have SHA-256
`098cb307df2e020b66c16ebac61d41f9076ee70be4391fe85bd24a04cfda25ac`
and `35ba0e746943b25061c1e3b3e35a5973f82c03fe7fe8b596de1f16470b724662`.
A fresh reviewer recorded a mathematical expectation first. In a
separate context gpt-6.1-terra proved the two-observation squared
distance identity in real inner product spaces. A fresh gpt-6.2-sol
recovered the uncommitted proof and test from an ordinary handoff
and proved the characterization of the global minimizer as the
midpoint, including coincident observations.

At private head `bfc33041cdf55e8ab41ca115ba3efbefe5effb2c`, the
independent client passed the exact statements, the midpoint as a
half-sum and the coincident case. The reviewer inspected the proof
and checked the axioms. The author confirmed the verdict. The branch
and draft checks passed. The trimmed checkout lacked compiled root
dependencies. Root, integrated verification and submission rehearsal
remain open. The experiment uses two models on one host. It supplies
no cross-vendor, longitudinal or hosted PR result.

### Second review and cumulative preflight

At [e9207b3f](https://github.com/FilSid/LeanGeometry/commit/e9207b3f)
the independent follow-up confirmed the two fixes, seven active
applications and ten no-sorry checks in the Kähler clients, and
208 distinct client and test sources within their groups. It exercised
the actual selector and worker shell steps with recording stand-ins.
Failure of any audit command or substitution of the prepared auditor
blocked the worker. A raw string could still simulate a client.
We reproduced the literal with Lean and the false positive with
the selector. At `df682141` the selector ignores the quoted text.
The real Git regression covers both one and two hash delimiters and
a subsequent live use. Structural matching cannot establish relevance.

The local readers now compare the exact mapped module and name pairs
in the verified retirement transcripts against the main reports. All
20 individual omissions across seven repeated names failed against
the joint logs. The eight genuine child reports and their log passed
both readers. The GitHub collector sees the signed-off log digest.
The byte comparison needs the actual local files.

At `e9207b3f`, 220 script tests, six pipeline tests, 13 skills, the
lock, 17 source anchors, five vendor maps, 1,571 maintained module
records and the import graph of 1,814 library and 352 test modules
passed. The deployed and proposed readers saw 28,715 changed paths,
the same ten scopes and four retirements, and one active root on
the proposal and ordered local merge. The offline scope check took
22.726 s and used 212,992 scratch bytes. Peak RSS was 65,152 KiB
for the reader and 84,576 KiB for its largest child. The packet and
the hosted PR still need their own checks.

The new handoff's six paths reproduced the exact proposed tree on a
local test merge. The branch and offline fork checks passed with the
actual draft at the original experimental base, two PR metadata reads
and no certificate or comment access. Ten changed or unavailable
metadata and build-coverage cases failed without a receipt. This
exercise simulated the GitHub responses. The mathematical verdict
has its own reviewer and scope.

### Keeping examples current

The [catalog generator](../scripts/kawa/catalog.py) at `67fa3118` can
update displaced line numbers from Lean's declaration index when
regenerating the lecture checklist and graph. It retains the provider
check. Read-only validation still fails on a stale link. Four tests
passed. A moved link with a simulated declaration span recovered the
exact ledger and both views. A separate live index recovered line 23
for the backward Gaussian. The graph test exercised 498 selections,
filters and 683 edges. The current views cover 549 declaration links.

For the [timing comparison](https://github.com/FilSid/LeanGeometry/actions/runs/52081715289),
a temporary read-only workflow at `4a96ae20` checks out `34951e73`
and prepares the import closure. It uses a Mathlib cache for timing.
It compares two proposed proof edits and their direct caller on
fresh outputs, separately from the cold verification. Retain edits
only after a measured improvement and independent review.

A reviewer then reproduced an ambiguous short name. In
`FlowClass.lean`, lines 57 and 120 declare different `class_eq`
results. At `54002484` a built index distinguishes them. A source-only
check can still check spelling and module membership without that
index. With a simulated full-name index the wrong line was rejected
and regeneration restored all three files byte for byte. The full
local run passed 221 script and six pipeline tests, skill checks,
pins, samples, import registration, vendor file checks and the
catalog and graph checks. The private handoff also passed the branch
and offline receipt checks at this reader, including ten rejections.

### Proof timing and scope

Run [52081715289](https://github.com/FilSid/LeanGeometry/actions/runs/52081715289/job/161039838168)
completed successfully. I checked the workflow and tested commit,
read-only permissions, all six sets of output and source hashes,
and recomputed the medians. The runner compiled with one Lean thread,
warnings fatal and auto-implicit variables off. A fresh output
directory for each set preserved the dependency from each module
to the next. The order was original, trial, trial, original, original,
trial. The setup and cache fetch are excluded.

| Ilmanen module | Original seconds | Trial seconds |
| --- | ---: | ---: |
| MaterialOldSlitNativeClosedPairs | 39.027 | 38.910 |
| MaterialEarlierSlitPrefixSplice | 34.176 | 4.014 |
| RegularBallActualRefinedSplice | 5.216 | 5.349 |
| Median total for the three | 78.479 | 48.390 |

The open-edge disjointness rewrite in the first module stayed within
measurement noise and was discarded. At `85f5e46d` only the second
change was retained. Equality of the two negated endpoint flags
recovers equality of the original signs by applying Boolean negation
once more. This avoids four cases and simplifying the entire geometric
context. Its three timed values were 3.970–4.080 seconds, compared with
33.753–34.263 before. Its maximum RSS in KiB changed from 2,439,168 to
2,335,152. The direct application retained the same shared witnesses.
The import check found 167 downstream modules and 23 test targets.
Retain the dedicated independent review and full type client on
the delivered revision. Include the revised theorem itself in
the main reports even with an unchanged public signature.

The separate [endpoint experiment](https://github.com/FilSid/LeanGeometry/actions/runs/52083419536)
uses the same base and includes a profiler trace. These runs measure
selected files. They do not estimate whole-library speedup or establish
acceptance on any new revision.

### Supplying the outgoing parameter

[52083419536](https://github.com/FilSid/LeanGeometry/actions/runs/52083419536/job/161045230486)
confirmed the Boolean proof change (56.588 to 6.258 seconds) but gave
no reliable gain from unfolding the endpoint at zero (76.169 to 75.167).
Discard that second experiment. The
[elaborator trace](https://github.com/FilSid/LeanGeometry/actions/runs/52086442252/job/161054886216)
located two expensive projection arguments in the proof of
`oldSlitSplice_retained_nativeClosedPairs`. Of 62.146 seconds,
31.643 and 29.970 were spent at the old and new ports respectively.
At `744b8f72` both applications give Lean the actual parameter
`inUnit ts` already used by the projected point. No new lemma,
split, changed interface or higher heartbeat limit was needed.

[52087929855](https://github.com/FilSid/LeanGeometry/actions/runs/52087929855/job/161059634900)
tested those two lines together with the Boolean proof change.
The read-only workflow at `15ff31e5` again started from `34951e73`.
All six sets passed with the matching source hashes. Medians from
the unprofiled runs, using the same order and settings as before:

| Module | Original seconds | Both edits, seconds |
| --- | ---: | ---: |
| MaterialOldSlitNativeClosedPairs | 51.878 | 4.444 |
| MaterialEarlierSlitPrefixSplice | 46.274 | 5.388 |
| RegularBallActualRefinedSplice | 7.190 | 7.279 |
| Median of the three-file totals | 105.342 | 17.121 |

Peak RSS across the three repetitions in each arm was
2,430,448 and 2,396,552 KiB respectively. Compare arms within this
job only. The caller was effectively unchanged. Require both edited
proofs in the final review, exact-type tests and physical coverage,
independently of the unchanged statements.

The in-flight local cold build kept all recorded paths while moving
1,296 completed compiler setup inputs to a private memory volume.
Each file passed byte and SHA-256 readback at its original path.
The cold producer still has to inventory all products. Historical P7
export duplicates and three unused tools were archived and checked
byte for byte before releasing the scratch copies. Keep hosted and
local provenance separate.

### Historical findings at the cumulative freeze

I reconciled the [104 distinct entries](p8-workflow.md#historical-dispositions)
with the P7 closing record, both saved audit branches, the main audit
and the #29 case. Each retains its original ID and disposition. The
following groups identify which evidence to use and what to repeat.

| Disposition | Evidence and delivery check |
| --- | --- |
| 15 resolved in P7 | Preserve the adapter maps, six PDE modules, opt-in PaperLib, original claim limits and provider checks. Recheck the actual diff, all 17 active sample anchors and current Gaussian clients. |
| 31 workflow changes | W1–W3 cover discovery, recovery, source fidelity, material omissions and fork delivery. Repeat known controls separately from the unseen handoff. The latest routine policy changes the mechanics of delivery, not the review of mathematical content. |
| 22 architecture changes | P8.0–P8.3 record the shared proofs and applications, 19 Compat entries, lecture ledger and adapter closure. P8.4 requires both transitions, all clients, physical providers and kernel checks. R12 is the measured proof work above. |
| 10 no longer applicable | Keep credit, language, earlier snapshots, compatible formats and working draft protection. Do not import a historical approval or count a known proof as a blind test. |
| 26 deferred | Retain the reasons in H06, H20, H24, M09 and L01–L22. L09's required Poisson closure was integrated. Further upstream activation, stronger mathematics and independent hardware trials have their own prerequisites. |

The [joint root run](https://github.com/FilSid/LeanGeometry/actions/runs/52049231169/job/160936119101)
supplied timings for all 1,814 modules. Median time was 2.6 seconds,
P99 was 12 seconds. The two consecutive proofs took 71 and 60 seconds.
All 178 heartbeat settings in 144 files have local scope. The three
highest limits corresponded to 3.6, 3.8 and 5.3 seconds. There are no
numbered Closure modules in the integrated library. This is why the
changes target argument inference and proof search in the two measured
files. The public mathematical contracts and heartbeat limits stand.

### Release evidence and rollback

Keep the reviewed head unchanged during verification. See the
[revision records](https://github.com/FilSid/LeanGeometry/blob/evidence/p8/README.md)
for subsequent outcomes, command logs and the current delivery status.
The exact target of each hosted run is the source revision checked
out by the job. Keep its workflow commit and tree identity alongside
the artifact digest. A later change to the source needs its own review.

If a proof edit fails, revert that edit and repeat the caller and
interface checks. The two commits are `85f5e46d` and `744b8f72`.
For a policy problem restore the affected worker, reader, tests and
guidance together against `39205257`. The policy series starts at
`83abef6e`. Keep the interleaved verification records. Restore the
parent before the child, using `9b974387` then `8f1040ee`. Earlier
rollback boundaries for P8.3 through P8.0 are `fdab607d`, `c6f446a5`,
`c8625d91` and `41b9f83f`. Preserve caller compatibility and source
credits at each boundary. Apply changes as reviewed commits and
verify the resulting tree. Previous evidence remains historical.

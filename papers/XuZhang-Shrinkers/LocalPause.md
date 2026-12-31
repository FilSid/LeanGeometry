# Local pause on 30 December 2026

The [31 December 2026 milestone](BranchPause.md) supersedes the
status and restart point below. This earlier record remains available
for its mathematical details, local files and historical checks.

**Wait for the author's next instruction.** For the current state read
[Current task](Roadmap.md#current-task) and the
[regular reduction handoff](ReductionPause.md). The last Lean revision
is `f2eee92afa0d4cf68214a069b37f5dab66906264`. The new handoff covers
the [calculation](ReductionPause.md#the-available-equations),
[remaining problems and drafts](ReductionPause.md#preserved-work-and-unproved-steps)
and [verification](ReductionPause.md#verification-at-the-pause).
All four original claims remain unfrozen. Only the current working
branch may be pushed. Do not open a PR or merge.

## Restoration

Wait for authorization. Read [AGENTS.md](../../AGENTS.md) first,
then [Current task](Roadmap.md#current-task) and the
[restart sequence](ReductionPause.md#restart-after-authorization).
Preserve the same branch, local work, dependency pins and five-slot
gate. Use Megaloogle. After compression return to Current task.
Use the original structural inputs before splitting.

## First unfinished proof

Prove the current equation (3.4) of Sun–Zhang on the ordinary quotient.
The smooth chart formula, transverse Jacobian and coordinate
Poincaré–Lelong identity are available. Establish the actual log density
transformation and divisor coefficient and control higher codimension
strata. See the [remaining gap](ReductionPause.md#the-gap-between-the-two-local-calculations)
and the [saved entry points](ReductionPause.md#preserved-work-and-unproved-steps).
Theorem 3.1 and the noncompact case of Proposition 3.10 remain open.

## Previous milestone on 29 December 2026

The rest of this file records the earlier state. Its restoration and
open-work lists are historical. In particular the scalar sign is now
proved in the Kähler setting. The first gap has moved to the current
on the quotient in Sun–Zhang Lemma 3.4.

**Paused at the author's request.** All assigned work has stopped. Keep
Theorem 1.2, Corollaries 1.3 and 1.4 and Theorem 1.5 unfrozen. The
authorized publication is a push to `feat/xu-zhang-kahler-shrinkers`
only. No PR or merge. Wait for new instructions before starting proofs.

The cloud handoff is [f054d378](Pause.md). The last Lean change in this
batch is `532e5a1b4b7c859ffd33dc02e8460ad0ffd55396`. Commit `6bb42dc9`
records supported Qin entry points. Further commits document the work.
The comparison base is `9e547bf38b6d9bc983cf9afde51b6927f2e76054`.
All paths starting with `../` in code spans are relative to the **Git
root** `LeanGeometry/`. The source PDFs, TeX, drafts and experimental
data live in its parent workspace.

## Restoration at the previous pause

1. After authorization, read [AGENTS.md](../../AGENTS.md) in the actual
   checkout. Open [Current task](Roadmap.md#current-task) after every
   context compression. Check the branch, HEAD, upstream and worktree
   before resuming. Keep Lean 4.36.0 and the pinned Lake dependencies.
2. Read [Expectations](Expectations.md), the [revised source order](Reviews/SourceOrderExpectationLocal.md),
   [focused verdict](Reviews/SourceOrderCurrentLocal.md) and
   [prerequisites](Prerequisites.md). Use `../references/manuscript.tex`
   with the accompanying PDF, `sun--zhang.pdf`, `berndtsson.pdf` and
   `li--zhang.pdf`. The source index retains the original locations,
   hashes and normalizations.
3. Check the shared five-slot Lean gate and the existing passive run
   `xz01`. Keep at most one orchestrator and eight workers or reviewers
   combined. Retain the author's model and assignment rules. No observer
   agent is needed. Local scripts `../scratch/xzbuild`, `xzcheck` and
   `withenv` use the gate. Check the saved toolchain prefix and Lean path
   before reuse on a different machine.
4. Start with the scalar problem below. The original proof order governs
   all later steps. The older [analytic route](Roadmap.md#earlier-analytic-route-through-96f3c171)
   is available for separate results and individual lemmas.

## Checked ingredients since 9e25759c

The batch changes 16 library files, including the shared Hamilton
identity, and adds 11 registered tests. Read the corresponding
`test/LeanGeometryTests/Shrinker*.lean` clients for the precise types.

| Commit | Result and limit |
| --- | --- |
| d57938bf | [MomentSublevel](../../LeanGeometry/Analysis/MomentSublevel.lean) controls nearby linear components by compact sublevels on a convex image. It needs a continuous moment map and convexity. |
| 3f609964 | [QuadraticMinimum](../../LeanGeometry/Analysis/QuadraticMinimum.lean) obtains a negative cutoff contact outside any prescribed core and transfers it to a smooth upper support. |
| 6ed87c0c | [ShrinkerFanoProduct](../../LeanGeometry/Bridges/Kahler/ShrinkerFanoProduct.lean) gives the direct answer to 1.4 using the current 1.2. |
| cd794ec2 | [Hamilton](../../LeanGeometry/Geometry/Kahler/Hamilton.lean) removes connectedness from local conservation. [ShrinkerScalarDrift](../../LeanGeometry/Bridges/Kahler/ShrinkerScalarDrift.lean) proves the real drift equation and the trace bound without a curvature sign. |
| a45c731c | [OrbitCovering](../../LeanGeometry/Topology/OrbitCovering.lean) and [OrbitCoveringLift](../../LeanGeometry/Topology/OrbitCoveringLift.lean) give lifting, stabilizer criteria, descent of covers and a fiber bijection. The geometric level hypotheses remain open. |
| 07f411cd | [IsometricFlowClosure](../../LeanGeometry/Topology/IsometricFlowClosure.lean) gives compactness from compact orbit closures, plus invariance and commutation. The Lie group and torus arguments remain open. |
| a91eaef8 | [ShrinkerDistanceSeed](../../LeanGeometry/Bridges/Kahler/ShrinkerDistanceSeed.lean) controls Ricci and the gradient on arbitrary compact sets and gives the closed-ball form. |
| d6760feb | [ShrinkerRealDrift](../../LeanGeometry/Bridges/Kahler/ShrinkerRealDrift.lean) identifies the chart drift with the real Levi-Civita drift. [ShrinkerDriftMinimum](../../LeanGeometry/Bridges/Kahler/ShrinkerDriftMinimum.lean) tests it at local minima. |
| 532e5a1b | [ShrinkerDistanceSupport](../../LeanGeometry/Bridges/Kahler/ShrinkerDistanceSupport.lean) and its Geodesic, Trace, Hessian and Calabi modules prove the smooth upper support estimate for Ric + Hess f ≥ a g. See the [adaptation record](Prerequisites.md#distance-comparison-at-532e5a1b). |

## Scalar problem at the previous pause

**Completed at 39344ee7.** The earlier task was as follows.

Prove nonnegativity of the scalar curvature without assuming
Ric ≥ 0. The following is the saved assembly plan. No Lean theorem for
the assembly is claimed.

* Put R = `hs.positive.realScalar`, twice the complex scalar, on a
  shrinker of complex dimension n and scale a > 0. The checked
  `hs.driftLaplacian_realScalar_le` gives n Δ_f R ≤ 2naR − R².
  The n = 0 case follows directly. For n > 0 use
  `driftLaplacian_eq_laplacian_sub_inner` and
  `laplacian_sub_inner_nonneg_of_isLocalMin` to exclude any negative
  local minimum. Match the real metric, gradients and smooth functions
  in the two conventions explicitly.
* On a connected component take r(x) = d(o,x), with compact sublevels
  by completeness. Feed a putative negative value to
  `exists_quadratic_cutoff_max_of_not_isLocalMin`. For all sufficiently
  small t > 0 obtain x outside the radius-three core with q = 1 − tr(x)
  positive and M = q²(−R(x)) ≥ δ > 0 uniformly.
* Supply the real soliton equation as the lower bound in
  `LeanGeometry.Riemannian.exists_weighted_distance_upper_support`
  with seed radius one. Its smooth germ ρ touches r from above,
  |∇ρ|² = 1 and Δ_f ρ ≤ C − ar at x. Supply the positive real dimension,
  boundaryless model, connectedness and σ-compactness required by
  [the client](../../test/LeanGeometryTests/ShrinkerDistanceSupport.lean).
* Apply `isLocalMin_add_div_sq_of_cutoff_max` then
  `laplacian_sub_inner_le_of_isLocalMin_add_comp` with
  φ(s) = M/(1 − ts)². At contact the proposed derivative bounds use
  φ′ = 2Mt/q³ and φ″ = 6Mt²/q⁴. The intended estimate
  M ≤ n(2t max(C,0) + 6t²) contradicts the fixed δ as t tends to zero.
  Check the neighborhood and denominator conditions before clearing q.
* With the sign proved, convert back to complex scalar and use
  [ShrinkerProper](../../LeanGeometry/Bridges/Kahler/ShrinkerProper.lean),
  `hs.isProperMap` and `hs.isCompact_sublevel`. Lift the shrinker with
  [ShrinkerCover](../../LeanGeometry/Bridges/Kahler/ShrinkerCover.lean).
  Apply the same growth result upstairs. The combination with
  `finite_fiber_of_isProperMap_comp` in [ShrinkerCoverTopology](../../LeanGeometry/Topology/ShrinkerCoverTopology.lean)
  would give finiteness. Simple connectivity requires a further argument.

## Remaining mathematics and paths tried

### Theorem 1.2 and the two external inputs

The original hypotheses include Ric ≥ 0 on the given connected complete
shrinker's Kähler metric. The goal includes the original potential and
a common compact soliton factor in the holomorphic isometric product,
including the extreme dimensions. The manuscript uses Sun–Zhang 3.1
at lines 259–303 and 539–550 and 3.10 at 778–784. Prove these structural
inputs without first obtaining the splitting. Preserve their generality
for complete Kähler–Ricci shrinkers of arbitrary Ricci sign. The
compact case needs its own treatment.

* **What was tried.** At [96f3c171](Review.md#joint-review-at-96f3c171)
  the whole-space mixed volume, weighted variance and saturation proof
  gives a smooth projection and parallel fields. The construction of
  the family uses those coordinates. The topology argument uses the
  auxiliary product on the universal cover. A single differential
  normalization fixes π = A ∘ Z. The downstream proof obtains the
  direct image, measures, both Bochner calculations, maximal leaves
  and aligned product for a holomorphically trivialized family.
  Separating these dependencies in the interface did not solve the
  source-order issue. Keep this work as an auxiliary result. In
  particular, constructing π from parallel coordinates and then
  rerunning the volume argument is excluded from the requested proof.
* **Torus and levels.** Complete the gradient and Killing flows and
  establish the isometric action, compact Lie closure, torus structure,
  Hamiltonians with the constants in Sun–Zhang (3.2), and an effective
  rational circle. The perturbation estimate in MomentSublevel
  requires convexity which still needs proof. On the Ric ≥ 0 branch
  alone the earlier proper homogeneous G suggests controlling
  dG(−Jη) first on {G=1} and then on all of {G>0}. This does not give
  the sign-free theorem. Compactness of the critical set, completeness
  of the perturbed flow and stability at high levels remain open.
* **Polarized fibration.** Handle locally free actions with stabilizers,
  the Kähler orbifold quotient, its log pair, polarization and klt
  condition, stabilization, semi-ampleness, homogeneous sections,
  extension and equivariant algebraization. Obtain a quasi-projective
  model of X with its analytic identification, a projective surjection
  π onto a normal affine Y, the structure sheaf identity, relative
  anticanonical ampleness, the vertex and the original torus and Reeb
  action. Supply the analytic connectedness and compactness of the
  fibers. Algebraic base point freeness, GAGA or Stein factorization
  alone cannot bridge these steps. Check the exact upstream revisions,
  supporting proofs and licenses before any port.
* **Exploratory alternatives for external results only.** The unverified
  note `../scratch/SZGlobalCandidates.md` proposes a compact circle cut of
  X × ℂ at u + |z|²/2 = t. It tracks the moment shift −1, the boundary
  E and a candidate ample class −K + (t−1)E. The chart, stabilizers,
  algebraization, divisor identifications and generation hypotheses
  are unproved. The note compares concrete MMP and Stacks signatures
  and contains a separate graded Koszul trace proposal after 3.1.
  The latter still needs algebraic lifts of deck transformations,
  equivariant sections detecting fixed points, vanishing, graded
  finiteness and exactness. Neither proposal supplies an input.
* **Topology.** For the reduced-level path in Sun–Zhang 3.10 use
  `../scratch/orbitcov-handoff.md`. Restrict the lifted action and
  covering to the correct level. Each stabilizer must fix the lifts.
  A single period of the circle is insufficient. Verify the fixed
  component and trajectory claims, connectedness of the upstairs
  level, descent of the covering and simple connectivity of the
  reduced space. Injection on a nonempty level and deck transitivity
  would finish the argument. The compact fixed-point obstruction
  already proved for a compact Ricci potential does not extend this
  conclusion automatically to the noncompact case.
* **Xu–Zhang's own steps.** Use that same π over the invariant regular
  base S with conull preimage. Supply charts for varying complex fibers
  and the rank-one anticanonical direct image in all base directions.
  Establish the actual fiber-integral density, curvature, JW invariance
  and orbit concavity. Carry out potential and current descent, the
  local differential lower bound, mixed volume expansion, fiber
  integration and local L¹ convergence. With d the complex base
  dimension, r = n−d, ε = exp(−2as), use $\mu=\pi_*(\omega^n/n!)$,
  $\mu_s=\varepsilon^{-r}\pi_*(\omega_s^n/n!)=\varepsilon^d\Psi_s^*\mu$
  and $\nu=V_F\beta^d/d!$.
  Prove μₛ = ν = μ as measures for every s ≥ 0 before eigenvalue
  saturation. Then follow the projection and real trace ΔG = 2ad,
  regularity, submersion, first Bochner argument, complete horizontal
  leaves and flat base, second Bochner argument, density and global
  de Rham splitting with simple connectivity. The [source checklist](Reviews/SourceOrderExpectationLocal.md)
  distinguishes general statements from their applications.

### Corollaries

**1.3.** Apply the source-ordered 1.2 and exclude k > 0 using positive
definiteness of Ricci at one point. The existing application and the
separate direct compactness argument are useful checks. The dependency
on 1.2 remains open.

**1.4.** Keep the original statement that a complete Kähler–Ricci
shrinker of constant scalar curvature is rigid. In the simply connected
setting the target is directly ℂᵏ × Nⁿ⁻ᵏ, holomorphically and
isometrically, with N compact Fano Kähler–Einstein. No group is part of
this statement or deduction. Obtain completeness of the flow from the
affine gradient identity, integrate the pullback and take the backward
limit to get Ric ≥ 0 before applying 1.2. On the same compact factor
Δℂ f_N = a(n−k) − c = 0, f_N is constant and Ric_N = aω_N. The
dimensions are complex and the real scalar is 2c. The direct theorem
retains f = a|z|²/2 + C and expresses c₁(N) in the Kähler cone.
[Independent review](Reviews/SourceOrderCurrentLocal.md) accepts this
deduction given 1.2. Recheck the entire chain when 1.2 changes.

### Theorem 1.5

[The cone review at e7c2ab90](Review.md#theorem-15-at-e7c2ab90) covers
the zero-dimensional and positive-dimensional cases on the same
polarized cone with the original metric and action. The convention uses
complex points, equivariant Cartier data and regular-locus truncations
for the non-pluripolar product. There is no separate equivalence with
an abstract scheme presentation or a recursive Bedford–Taylor
definition. Preserve the singular argument and check those conventions
at author review. The only changed file within the 192 local imports
since that review is `Geometry/Kahler/Hamilton.lean`. The three
registered clients, toolchain and Lake pins are unchanged. The replay
below is a technical check, with final source review still pending.

## Local work preserved

The workspace `../scratch/` remains intact. Its dated subdirectory
`pause-2026-12-29/` holds copies of the research notes, selected Lean
drafts, review records, test lists, run logs, orchestration scripts and
`SHA256SUMS`. Use the originals for relative paths. Drafts are outside
the Lake graph. The Git history contains the checked library and tests.
No unfinished theorem was added to the library.

* `SZGlobalCandidates.md`, `SZ-page-4.txt` through `SZ-page-12.txt`,
  `orbitcov-handoff.md` and `isoClosureClient.lean` cover the remaining
  structural questions. The isometry client still takes isometry as
  input. Source extracts stay local.
* `DistanceAdaptation.md` records source selection and the worker's
  first checks. `distsupp_generate.py` is an extraction draft.
  The checked files include later fixes. Do not regenerate over them.
  See `scalardrift*.lean`, `realdrift*.lean`, `ricciseed*.lean`,
  `momentslice*.lean` and `orbitcov*.lean` for probes and tests.
* `projection/Route.md`, `real-bridge.md`, `variance-handoff.md`,
  `primitive-handoff.md` and `D-backward.md` describe earlier attempts,
  including rejected directions. Read the current source criteria first.
* `schedule.jsonl` retains the task breakdown, draws, actual assignments,
  handoffs and dispositions. The passive records in
  `../experiment/runs/xz01/` stay outside Git. All parallel assignments
  ended before this checkpoint. The collection was synchronized, with
  no missing status and 46 missing usage records at the first closing
  sync. Do not impute usage or treat these records as complete.

## Verification

Local incremental checks used the pinned Lean commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Lake used
`--wfail`. Focused checks used `-DautoImplicit=false` and
`-DwarningAsError=true`. The independently registered clients retain
the options from `scripts/check_independent.py`. Counts overlap.

| Scope | Strict build and transitive audit |
| --- | --- |
| Distance supports | 5 modules, 120 declarations including 62 private. The typed client now directly imports the trace and geodesic modules and checks all 23 public theorems with `assert_no_sorry`. |
| Joint Xu–Zhang | 824 library modules and 765 registered tests. 9,605 declarations including 6,162 private. |
| Theorem 1.5 dependencies | 192 local modules. 2,323 declarations including 1,134 private. |
| Full repository | `lake build --wfail @ @/LeanGeometryTests` passed, including both roots. 2,583 library modules and 1,119 test modules including the roots. 36,162 declarations including 22,207 private. |
| Maintained external sources | 5 source maps and 1,571 modules. 40,421 declarations including 11,751 private. Provider checks passed. |

Every audit above ran `test/independent/LibraryAxioms.lean` on the
specified list or the whole library and found only `propext`,
`Classical.choice` and `Quot.sound`. The new 11 test files are
registered and contain 83 `assert_no_sorry` checks. An initial
distance-test warning under Lake was fixed by adopting the module
system and importing the directly tested helpers. The complete strict
build was replayed after the fix. The 15 locked packages, import checks,
221 repository unit tests, six pipeline pure tests and 13 repository
skill metadata checks passed.

### Callers and reproducibility

The reverse import closures below include the changed modules and the
registered test root. They were computed with `scripts/check_imports.py`
using `../scratch/integrate/pausereverse.py`. The files
`../scratch/{pausebatch,pauselocal,pausedest}.{lib,tests,clients}`
retain the exact lists. They fit the full strict build and independent
client inventory. The current batch's 314 non-root tests also fit
the joint Xu–Zhang build.

| Comparison revision | Library | Registered tests | Independent clients |
| --- | ---: | ---: | ---: |
| 9e25759c, latest batch | 303 | 315 | 64 |
| f054d378, local research | 561 | 560 | 73 |
| 9e547bf3, main | 819 | 973 | 76 |

Use `../scratch/fullcheck joint200` with the saved lists for the joint
build and audit. For the full checks, start from the repository's
[verification instructions](../../docs/agent-feedback.md) and
[CI driver](../../scripts/ci_project.sh). The latest local results
are in `joint200.{build,audit}`, `project200.{build,audit}`,
`cone200.audit` and `vendors200.log` in the scratch directory.

**Caller replay completed.** All 87 independent clients passed, including
73 Xu–Zhang clients and the historical Kähler helper. The first routine
attempt had read an unavailable object file during the Hamilton rebuild.
After the strict build stabilized, `../scratch/integrate/pauseclients.py`
ran the full inventory in parallel, with the compiler pin check, the
same individual Lean commands and the named Gaussian audits from
`scripts/check_independent.py`. The separate library driver was run as
above. `../scratch/integrate/checkpause.py` compared exit records with
all three caller inventories and the joint and cone audit lists. No
affected caller was missing. The direct 1.4 check also inspected 8,217
transitive imports and excluded the four legacy rigidity and real
quotient modules. The subject index passed for 42 entries via 41
imports, the 17 active upstream samples passed, and the starter example
passed both locally and in the separate Mathlib-only configuration.

### Open verification and publication gates

See [the current validation record](ReductionPause.md#verification-at-the-pause).
The following list is from 29 December.

* The KAWA lecture and integration audit passed again. Both generated
  tables match the earlier local audit. An extra comparison with the
  historical retirement tables in `docs/kawa-audits/` differs for
  FiberAtlas, HolomorphicSubmersion, ComponentPotential and RealMetric.
  Axiom sets agree for all shared module and declaration pairs. The
  [routine checks](../../docs/acceptance.md) omit the dated comparison.
  Retain the historical tables. Investigate this difference if running
  the retirement workflow.
* This is an incremental local verification. No clean-room rebuild,
  PR-head certificate, upstream CI, approval to freeze, or approval to
  open a PR is recorded. The contribution check against `origin/main`
  reports missing main-library evidence for this branch, which changes
  both the upstream entry list and library code. The two untracked
  Finder files were excluded for this check only and left untouched.
  Recheck the current destination and obtain the required evidence at
  the actual final head before a single PR.
* Independently review the latest supporting statements. After restoring
  the requested argument, repeat source review, public applications,
  dependency checks and transitive audits for all four claims. The
  current reviewer approved only the deduction specific to 1.4, given
  1.2. Author confirmation remains withheld.

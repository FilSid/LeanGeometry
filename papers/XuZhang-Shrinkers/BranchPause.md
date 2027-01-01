# Xu–Zhang local pause on 1 January 2027

**Paused by request after SZ106.** Wait for the user's next instruction.
All seven workers and the reviewer have finished. The shared service is
off. There are no open assignments. Keep this work local. No push,
publication, merge or freeze is authorized.

Continue on `feat/xu-zhang-kahler-shrinkers` in the existing worktree.
The [return from SZ81 through SZ106](SZ106Pause.md#integration-on-the-research-branch)
preserves the last Lean revision `d39c433f` of the collaborator's branch.
Read [the current task](Roadmap.md#current-task)
and [the local handoff](SZ106Pause.md) for the [reviewed commits](SZ106Pause.md#results-and-independent-judgments),
[checks and their limits](SZ106Pause.md#verification-at-the-pause),
[drafts](SZ106Pause.md#saved-work) and [restart commands](SZ106Pause.md#restart-only-on-instruction).

The old SZ80 overlap has been treated for the stated pairings.
[Analytic descent](Reviews/sz04/OrbitDescent.md) and [SZ106](Reviews/sz04/BoundedExtension.md)
give scalar descent and local extension across a principal zero set.
The [first open question](SZ106Pause.md#first-unresolved-question)
concerns extension across a general thin analytic subset and gluing.
Normality, ordinary currents and all four conclusions remain open
under the requested proof order. The [§4 gaps](#section-4-in-manuscript-order)
are unchanged.

## Earlier checkpoint of 31 December 2026

The remainder records the earlier state through SZ80. Its
branch, restart commands, verification receipts and former permissions
are historical. The local pause above supersedes them.

**Paused at the author's request.** The branch is
`feat/xu-zhang-kahler-shrinkers`. The starting commit was
`b169b3d341431c5113019b78e3a0a8b0e5eca444`. The last Lean change is
`a95afa1f378a3759d8ce9181c1bf5a9fdb334280`. Later commits in this
batch only record the handoff and reviews. An earlier push authorization applied
only to that branch and has no force here. No PR, merge or freeze.
Wait for a new instruction before resuming research.

## What the four claims still need

* **Theorem 1.2.** Xu–Zhang use the associated polarized Fano fibration
  and simple connectivity before the splitting. The older analytic
  construction already uses parallel fields. Its verification cannot
  supply these two prerequisites in that order. See the
  [original dependencies](Roadmap.md#required-milestones) and
  [generality check](Reviews/SourceOrderCurrentLocal.md).
* **Corollaries 1.3 and 1.4.** Both still depend on the new proof of 1.2.
  Retain the same projection, compact factor, metric and potential.
  The [1.4 client](../../test/independent/XuZhangFanoProductClient.lean)
  uses the direct Kähler product in complex dimensions k and n−k.
  Keep the edge dimensions. The general Riemannian quotient comparison
  is a separate question.
* **Theorem 1.5.** Both dimension cases have checked conclusions under
  the [documented conventions](Reviews/sz03/Theorem15/Reconciliation.md).
  The argument in the existing callers uses homogeneous equations for
  the cutoffs, restricted smooth tests, Hamilton's identity and a
  direct energy argument. The requested proof must use the steps in
  Xu–Zhang §4. This batch proves several of these steps separately.
  The public endpoints still use the earlier dependencies.

The [source record](Expectations.md), [earlier release of the local
calculations](ReductionPause.md#the-available-equations) and
[older analytic work](LocalPause.md#remaining-mathematics-and-paths-tried)
remain relevant. The dates and revision limits there are historical.

## Ordinary quotient and ramification

Use the supplied Sun–Zhang v2, pp. 5–12, together with Xu–Zhang lines
259–303, 539–552 and 778–784. The [item ledger](Roadmap.md#regular-quotient)
records SZ56–80. The [reviews](Review.md#resumption-from-b169b3d3)
give the hypotheses and comparison for each revision. The proofs preserve
an arbitrary complete shrinker up to the stated local hypotheses, without
using a Ricci sign or assuming the soliton field itself is periodic.

1. The [regular level client](../../test/LeanGeometryTests/ShrinkerCircleRicciRestriction.lean#L37)
   fixes one effective Hamiltonian circle. A nearby-level section equation
   is initially available only near the central lift. Shrinking the
   invariant slice keeps the same representation, section, height and
   form family. The actual derivative then exists at every remaining lift.
   The unshrunk family has no such guarantee.
2. Fix a reflecting hyperplane D. Its generic order r is the cardinality
   of the pointwise fixing subgroup, embedded into the given circle.
   Extra stabilizers and intersections are null for Haar measure on D.
   On an isolated power chart q, the pushed-forward lifted metric density
   is r times the ordinary density. Both the density and its logarithm
   are locally integrable. The logarithm has a continuous remainder
   minus (1−1/r) log |w|² in the normal target coordinate. The derivative
   of q degenerates on the branch. The proof uses the holomorphic
   adjugate and zero divergence in both real and imaginary directions
   to transfer both derivatives without division on that set.
3. [SZ68](../../LeanGeometry/Bridges/Kahler/ShrinkerCircleBranchRicci.lean#L134)
   and its [unit-scale client](../../test/LeanGeometryTests/ShrinkerCircleBranchRicci.lean#L83)
   keep that same measure, r, level derivative and correction pulled
   back from the orbit quotient. For compactly supported real C² tests
   and each pair of directions, the coefficient is +2π(1−1/r). The
   smooth term is the adjugate pairing upstairs divided by r. The
   branch calculation uses positive transverse dimension. The separate
   smooth calculation permits zero transverse dimension.
4. SZ71–80 count distinct hyperplanes once, with multiplicities r−1 on
   the cover. Coordinate changes preserve all incident germs and their
   embedded fixing groups. Osgood's theorem and one-variable removability
   give analytic descent through a normal power. Changes between ordinary
   [power charts](../../test/LeanGeometryTests/ShrinkerCirclePowerTransition.lean#L71)
   are biholomorphic. The full analytic product vanishes on the union
   of the hyperplanes. Its log squared norm agrees with the sum of the
   logarithms almost everywhere. The convention for log 0 prevents
   treating this last equality as a pointwise identity on the union.
5. SZ56 and SZ70 fix a common exponent on each compact regular level
   before choosing the charts. The transitions yield a continuous
   [complex line bundle and Hermitian metric](../../test/LeanGeometryTests/ShrinkerCircleOrbitLineBundle.lean#L118).
   The multiplier in [a power chart](../../test/LeanGeometryTests/NormalPowerDescent.lean#L85)
   is holomorphic and nonvanishing. This leaves holomorphic descent on
   the full quotient, the rational Cartier class and (3.16) open.

### First open use on resumption

This was the SZ80 starting point. See the [current status](SZ106Pause.md#first-unresolved-question).
The earlier work stopped at the actual overlap in the [SZ80 client](../../test/LeanGeometryTests/RamificationProductTransition.lean#L66).
Retain the same A, the two lifts and their whole neighborhoods.
Compare the squared-norm logarithm of the unit with
`C.eventually_det_reducedMatrix_transition` in
[SZ59](../../LeanGeometry/Bridges/Kahler/ShrinkerCircleReducedDeterminant.lean#L77).
The [SZ78 client](../../test/LeanGeometryTests/ShrinkerCircleRamificationVolume.lean#L60)
compares the full potential with the lifted ordinary volume on an
isolated power chart. [SZ79](../../test/LeanGeometryTests/RamificationProduct.lean#L81)
tests the whole product against the smooth lifted Ricci identity.
The missing application is to descend these compatible potentials and
their currents to the same normal quotient, with actual complementary
test forms, correct degrees, the full divisor and no residual mass above
intersections and nonreflection strata. A single power chart excludes
other reflecting hyperplanes. A null set in a hyperplane does not
exclude a current supported there.

Keep two source issues visible. Sun–Zhang p. 6 below (3.3) prints
complex codimension two in X. The transverse fixed hyperplane gives
complex codimension one, since reduction removes two real dimensions
from the smooth stratum and from X. Page 8 uses both gradient signs.
The choice η = J∇u on p. 6 implies ∇u = −Jη. No textual correction has
been adopted. Check the regular-interval identifications, cone angle,
klt property, canonical and orbit classes, positivity and the full
algebraic construction before using Sun–Zhang 3.1. The noncompact
case of 3.10 and compact Fano algebraicity remain open. Then return to
the varying regular fibers of that fibration, direct image, mass
equality, saturation, Bochner identities, complete leaves and global
splitting in the [required order](Roadmap.md#required-milestones).

## Section 4 in manuscript order

The [singular ledger](Roadmap.md#the-original-singular-argument) uses
the manuscript's labels. The following are reusable steps, with
their remaining inputs. No additional assumption has been inserted
into a paper endpoint.

* **C41, lines 862–914.** [The cutoff test](../../test/LeanGeometryTests/LogDivisorCutoff.lean#L50)
  starts with a proper map, a regular lift and a continuous nonnegative
  squared norm smooth away from the exceptional set. One rescaling
  works near the compact preimage. The convex profile gives smooth
  zero extension and locally uniform convergence to one off the divisor.
  The first missing geometric input is the resolution and its
  exceptional Cartier divisor with metric. TauCeti's blowup gives an
  effective Cartier pullback, properness and an isomorphism off the
  center. One blowup need not have smooth source. The dimension-one
  and toric results found in the search do not cover these cones.
  C41L is an unstarted estimate. The Levi lower bound, closed positive
  mixed current, local mass and vanishing energy limit are still needed.
* **C42, lines 917–1005.** [The compact caller](../../test/LeanGeometryTests/SingularLocalEnergy.lean#L91)
  obtains local Dirichlet energies from locally bounded values and
  drift, before identifying κ. It uses the squared cutoff times the
  function, Caccioppoli, compact smooth representatives and Fatou.
  It still needs the outer cutoff with finite energy and the inner
  cutoffs with energy tending to zero. The weak formula for all bounded
  compactly supported locally Lipschitz tests of finite energy is open.
  For approximation see `DiracVolume.lean` line 149 and the local source
  `DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.LinearEquivApproximation`.
  Its compiled module was absent. Chart transfer remains unverified.
* **C43, lines 1008–1081.** Only the existing caller was inspected for
  C43M. In the [frame test](../../test/LeanGeometryTests/ShrinkerCanonicalPotential.lean#L37)
  keep the log-density equality currently discarded with the same frame
  and weight. Its flow law uses one chart at both ends. The intended
  extension compares ratios between different charts, then uses short
  time increments and the flow law. For frame weight r and power m the
  proposed exponent is −2r/m. The target measure is the pushforward
  by the **negative** time map. See `../scratch/xz03/C43MNotes.md`.
  This remains a plan. C43D, the divergence identity from that same
  character and Cartan normalization, has not started.
* **C45M and C45K.** [The moment estimate](../../LeanGeometry/Analysis/PotentialMoments.lean#L180)
  uses θ and fθ in that order. It gives ∫ f = nμ(X) and
  ∫ f² ≤ n(n+1)μ(X). [The volume test](../../test/LeanGeometryTests/PullbackMass.lean#L70)
  uses this first moment, the volume character, the flow derivative of
  φ and finite nonzero mass. FTC and Fubini on the signed pullback
  yield κ = 2n. The test identities and character must still come
  from C42 and C43 for the actual cone.
* **C45F and C45P.** [The positive-part client](../../test/LeanGeometryTests/PotentialEnergy.lean#L58)
  needs integrability on strict sublevels as well as the test identity.
  A Lean integral equality alone cannot supply integrability. The
  global bound is ∫ |∇f|² ≤ 2nμ(X). The
  [exponential tests](../../test/LeanGeometryTests/HarmonicPotentialEnergy.lean#L63)
  use θ_R exp(−aφ), first R→∞ and then a↓0. They give ∫ |∇φ|² =
  2nμ(X) and zero total energy of the difference, conditional on the
  indicated tests, local energy and normalization. The passage to
  constancy on the connected regular locus and reintegration into the
  two endpoints are outstanding. Keep the analytic Cartier presentation
  and the regular-locus extension convention explicit. An equivalence
  to a separate recursive Bedford–Taylor product has not been proved.

## Verification at a95afa1f

The comparison starts at b169b3d3, the actual local and remote base on
resumption. The compiler was Lean 4.36.0, revision
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The toolchain, Lake
configuration and manifest did not change. All project tests used the
local strict wrappers and shared five-slot gate.

| Scope | Result |
| --- | --- |
| Batch | 36 new library modules and 36 new registered tests with 179 `assert_no_sorry` commands. The sole previously tracked Lean file changed is the aggregate registration. The new modules account for 518 declarations including generated and private declarations. |
| Affected callers | The Lean import parser found the 36 test modules, no further static project test and no affected standalone client. The import check covered 2,719 library and 1,226 test modules including roots. |
| XZ03Joint attempt 1 | Strict build passed for the 36 modules, the 36 test clients and their 302-module production closure. The joint transitive audit checked 4,458 declarations including 2,060 private. Exact scope and input digests were checked again. |
| Roots and project | The separate two-root build passed with 25,677 jobs. The default library and test driver passed with 25,717 jobs. The whole-project audit covered 37,952 declarations including 23,091 private in 2,719 modules. |
| Additional strict callers | The four existing independent files XuZhangJointSmoothClient, XuZhangJointSmoothEdges, XuZhangFanoProductClient and XuZhangCone and 11 isolated reviewer clients passed. This samples the existing 73 Xu–Zhang independent files. |

Both joint and whole-library audits reported only `propext`,
`Classical.choice` and `Quot.sound`. The two pre-existing utility files
`scripts/megaloogle/Interface.lean` and `scripts/megaloogle/Match.lean`
are outside the LeanGeometry library and test graph. These tools and
the local workflow edits remain outside the mathematical commits.
Existing test-root changes made earlier per-item snapshots historical.
The final joint record includes the complete registry.

The [independent judgments](Review.md#resumption-from-b169b3d3) have
limited scopes. Fresh reviewers recorded the source expectation,
initial assessment and reconciliation separately. The platform supplied
some prior project history. In particular the §4 and Theorem 1.5
reviewers saw an earlier generality warning. Treat those judgments as
supplementary and obtain unexposed review before a freeze. The geometry
and source-order gaps above remain open. There was no clean toolchain
installation, external-package requalification, final four-theorem
acceptance, author confirmation, migration certificate or PR/merge CI.

## Saved files and restart

Paths here are relative to the checkout. Keep the earlier scratch
directories and the worktree. The committed source and registered tests
are authoritative. Drafts may have obsolete imports or combined tests.

* `../scratch/xz03/SZ*.lean` includes the proof drafts, combined probes
  and tests. `Join.lean` is the initial lifted determinant comparison.
  `SZ68Ricci.lean`, `SZ78.lean` and `SZ80Test.lean` locate the last
  applications. The PDF extraction and page renders stay local.
* `../scratch/xz03/C41*.lean`, `C42*.lean`, `C45*.lean` and
  `C43MNotes.md` preserve the §4 work. C43M was exploratory.
  C41L and C43D were scoped only. There is no outstanding worker proof
  to merge at this pause.
* The six directories `../scratch/R-XZ03-{49-55,Volume,Line,Arrangement,Theorem15,Section4}/`
  preserve each independent record, client and available raw log.
  The committed versions of the reviews are under
  [Reviews/sz03](Reviews/sz03). Local client links are shown as paths.
* `../scratch/xz03/pause/` contains the revision, source hashes, impact
  lists, checks, project logs and scripts. The main machine record is
  `.lake/checks/XZ03Joint/attempt-1/{result.json,build.log,audit.log}`.
  The additional archive in `../scratch/xz03-pause-2026-12-31/` keeps a
  copy of the drafts, reviews, check records, the uncommitted inventory
  and SHA-256 manifest. The original paths remain in place.
* Original local changes to research instructions, workflows, discovery
  and verification tools, including the earlier edits to the three
  handoff files, are preserved. They are not part of the branch push.
  The local wrappers and `scripts/focus.py` and `scripts/check_batch.py`
  belong to this prepared worktree.

Only after renewed authorization, start with the checkout's
[AGENTS.md](../../AGENTS.md) and run
`python3 -B scripts/focus.py --role lead papers/XuZhang-Shrinkers`.
Read the [restart sources](ReductionPause.md#restart-after-authorization)
and use the [local workflow](ReductionPause.md#local-checks). Inspect
the worktree and the latest branch tip. Preserve local files. Use the
[first open use](#first-open-use-on-resumption) and the [§4 inputs](#section-4-in-manuscript-order)
to select the first missing mathematical call. Keep the same witnesses
through the actual clients. No collaboration, preview process or
compilation needs to remain active while paused.

To inspect the final verification on this worktree without rerunning
Lean, use `python3 -B scripts/check_batch.py status XZ03Joint --details`.
A changed source, wrapper, registry, artifact or log can invalidate it.
For a replay preserve existing logs first and stop the preview service
before a build. The batch commands used were

```sh
../scratch/withenv python3 -B scripts/check_batch.py affected --base b169b3d3 --json
../scratch/withenv python3 -B scripts/check_batch.py verify --base b169b3d3 --item XZ03Joint --jobs 4
../scratch/xzbuild +LeanGeometry +LeanGeometryTests
../scratch/xzbuild @ @/LeanGeometryTests
../scratch/xzcheck --run test/independent/LibraryAxioms.lean
```

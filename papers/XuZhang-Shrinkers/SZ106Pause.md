# Local handoff after SZ106

**Paused on 1 January 2027 at the user's request.** All seven workers
finished SZ106A–G. The independent reviewer completed reconciliation.
There are no outstanding assignments, running checks or pending edits
to integrate. No further proof has been assigned. Wait for explicit
instructions. No collection, push, PR, publication, merge or freeze.
The inherited publication history confers no permission here.

## Integration on the research branch

Resume from SZ106 on `feat/xu-zhang-kahler-shrinkers`. The research
changes apply to `6a9d8e3e`. The 49 commits from `a6e9fc18` to `3eb16710`
are preserved locally under `refs/handoffs/xuzhang/sz106` and in the
returned Git bundle. The hashes in the [review table](#results-and-independent-judgments)
refer to that history. The formal library and tests match the returned
tree byte for byte. The original worktree retains its own tools and drafts.

On macOS with Lean 4.36.0, the strict build of both libraries and the
test root passed. The import check covered 2,868 library modules and
1,375 test modules. Use the local receipts in `.lake/checks/`.

* `SZ80Return` rechecked the original overlap and its registered caller.
* `SZ106Return` checked the 149 new modules and 149 registered clients.
  Their transitive audit gave the same 5,255 declarations in the same
  406 modules as the sender. The combined import and all 23 independent
  clients also passed separately, using the exact reviewed files.
* The whole-library audit covered 39,259 declarations (23,830 private)
  in 2,868 modules. Both audits found only `Quot.sound`,
  `Classical.choice` and `propext`.

The source digest below matches when computed over the same inputs.
The local receipt additionally hashes the build and check wrappers.
The two existing Megaloogle scripts outside the library are unchanged.
These checks preserve the [limits of the independent reviews](Review.md#local-reviews-from-handoff-base).
The four endpoints remain open. No upstream CI or publication was requested.

## Sender's snapshot

| Return from WSL2 | Reference |
| --- | --- |
| Branch | `handoff/xuzhang` |
| Base | `handoff-base` at `a6e9fc189633e6c6e907a440da783dca0f4a6603` |
| Last Lean commit | `d39c433f8b923a3ec0998e3cfcc2ebdb28b60f7b` |
| Reviewed tree | `9ca92308f6c91b3dbdba4ca98b45f9284d2cc0ba` |
| Independent review record | `6614dfa3` |
| Proof and client sources | `24b95e98f275539b7c1491606290a322f6852919fafd6f5a1233dc914c1a8728` |

The final two commits after the last Lean change contain documentation
only. The sender's environment passed the SZ80 setup check. The later
checks below apply to the mathematical changes.

## Results and independent judgments

Each link gives the scope of the independent review for that group of
changes. See the [individual tasks](Roadmap.md#overlap-tasks) for the
dependencies of the worker drafts. Only the last row belongs to the
closing proof batch.

| Review | Lean commit | Result within the stated hypotheses |
| --- | --- | --- |
| [SZ81–82](Reviews/sz04/RegularReduction.md) | `ebc11516` | Ramification densities on overlaps and lifted weak logarithms |
| [SZ83](Reviews/sz04/Ratio.md) | `9589af05` | Positive ratios on whole overlaps and changes of potential |
| [SZ84](Reviews/sz04/TestForms.md) | `a61d4d5d` | Complementary test forms and generic branch fibers |
| [SZ85–86](Reviews/sz04/LiftedRicci.md) | `e5196422` | Lifted Ricci identity on the full hyperplane arrangement |
| [SZ87](Reviews/sz04/ChangeOfCover.md) | `9a5d093c` | Normalized logarithmic pairings under a change of cover |
| [SZ88](Reviews/sz04/SeparateTerms.md) | `5f78f98c` | Separate comparisons of the smooth and ramification terms |
| [SZ89](Reviews/sz04/LiftedTests.md) | `a363b5d9` | Compact support on both lifts of an overlap |
| [SZ90–91](Reviews/sz04/Partition.md) | `66eaa52f` | Finite partitions smooth on lifts and independence of the sums |
| [SZ92](Reviews/sz04/Representatives.md) | `3201669f` | Compatibility on the free part and localization after pullback |
| [SZ93](Reviews/sz04/BranchIntegral.md) | `4fbc76e5` | Measurable representatives of branch orbits |
| [SZ94](Reviews/sz04/BranchPieces.md) | `c0cc73ff` | Absolutely convergent integrals on ordinary pieces |
| [SZ95](Reviews/sz04/BranchPartition.md) | `d3bf4271` | Partitions and linear parameters on the generic locus |
| [SZ96](Reviews/sz04/BranchCoordinate.md) | `53f80525` | Exceptional images in compatible branch coordinates |
| [SZ97](Reviews/sz04/CoordinatePartition.md) | `c2ccdf32` | Countable ordinary coordinates on a branch |
| [SZ98](Reviews/sz04/WeightedBranchIntegral.md) | `408628c7` | Two families of charts for a common ambient test |
| [SZ99](Reviews/sz04/FiniteRicciFormula.md) | `873bc2e1` | Weak formula with the actual level derivative and orbit norm |
| [SZ100](Reviews/sz04/OrdinaryCutoffs.md) | `6b8e5aa9` | One sequence of cutoffs for three specified pairings |
| [SZ101](Reviews/sz04/OrbitMoments.md) | `b43d7738` | Topological embedding by orbit polynomials |
| [SZ102](Reviews/sz04/OrbitDifferential.md) | `3133e8ea` | Differential kernel and recovery of local parameters |
| [SZ103](Reviews/sz04/OrbitEquations.md) | `c3c4272c` | Finite polynomial equations for the chart image |
| [SZ104](Reviews/sz04/OrbitPolarization.md) | `c811877e` | Mixed orbit sums and Cauchy denominator powers |
| [SZ105](Reviews/sz04/OrbitDescent.md) | `9162268b` | Stabilizer invariant scalar germs in the embedded quotient |
| [SZ106](Reviews/sz04/BoundedExtension.md) | `d39c433f` | Change of lift and bounded extension off a principal zero set |

## Arguments tried and their limits

**The weak formula.** On the same compact regular level in positive
transverse dimension, keep the effective perturbed action and the
normalization fixed. Comparing ratios away from the branch did not
by itself control a distribution on the branch. The full product of
the reflecting factors gives an integrable logarithm on the lift.
Changing covers and differentiating the whole weighted test permits
separate comparison of the smooth and ramification terms. The
[actual application](../../test/LeanGeometryTests/ShrinkerCircleFiniteRicciFormula.lean)
retains the level derivative on shrunk charts, the quotient correction
and one exponent $N$ killing the stabilizers on the level. The powered
orbit norm accounts for the factor $N$ in the curvature calculation.
On the free locus the local representatives must agree after pullback.
Their ambient spaces and the two partitions may differ.

A single isolated power chart cannot contain all intersecting branches.
On each branch the ordinary integrals on countably many pieces account
for generic order $r$, with coefficient $+2π(1-1/r)$. Keep $r$ distinct
from the order of a chart group and the stabilizer at an intersection.
Null exceptional images suffice for those integrals. They do not
exclude an arbitrary current supported on a deeper stratum. The
[common cutoffs](../../test/LeanGeometryTests/ShrinkerCircleOrdinaryCutoffs.lean)
recover the weak logarithmic, smooth and branch pairings and their
finite sums. Smoothness upstairs alone is insufficient. For $w=s^2$
the smooth invariant function $|s|^2$ descends to $|w|$.

**The analytic structure.** Orbit moments separate orbits. Their
differential has the kernel of the sum over the point stabilizer.
Recovery gives a local left inverse at free points and a tangential
one along ordinary branches. Newton identities, integrality and the
Nullstellensatz yield the exact image on an ambient open subset.
Even an embedded zero set and a homeomorphism leave a gap, as the
cusp parametrization illustrates. Polarization gives every mixed
orbit sum in the same coordinates. On a polydisc separating the
orbit the Cauchy integral counts precisely the stabilizer. This gives
[analytic descent](../../test/LeanGeometryTests/ShrinkerCircleOrbitAnalytic.lean)
at arbitrary lifts without a full inverse at a ramification point.

**The closing batch.** For a nonzero analytic germ $h$ the center
can itself be a zero. SZ106A–D find a line and a common circle under
small translations, remove isolated zeros in one variable and prove
analytic dependence of the circle average. SZ106E gives cancellation,
SZ106F compares arbitrary lifts and SZ106G averages over the point
stabilizer. The [division test](../../test/LeanGeometryTests/BoundedAnalyticExtension.lean)
recovers local divisibility from a bounded ratio. The
[quotient test](../../test/LeanGeometryTests/ShrinkerCircleBoundedExtension.lean)
uses the actual projection. The independent client allows different
charts to witness the hypotheses and combines all-chart analyticity at
the center with uniqueness as a germ downstairs. The local bound holds
on the complement. No value on the zero set is prescribed. Uniqueness
does not determine an ambient function off the embedded image.

## First unresolved question

No work on this step has started. **Only after a new instruction**,
read the [verified interfaces](Roadmap.md#sz106) and the
[independent judgment](Reviews/sz04/BoundedExtension.md). The first
missing use of SZ106 is the extension criterion for the ordinary
analytic structure on the same quotient. A possible argument, still
unverified, is the following.

1. On an open set, take a closed nowhere dense analytic subset and
   a locally bounded holomorphic function on its complement. Identify
   a local defining function whose germ is nonzero at the chosen point.
   Check the local equations, the lifted thinness and the bound on the
   neighborhood being used. The chosen zero set may be strictly larger.
2. Apply `exists_analyticAt_all_charts_of_bounded_off_zero` and compare
   with `exists_analyticAt_comp_proj_of_bounded_off_zero`. Recover
   agreement at the extra zeros in the original complement by density
   and continuity. Establish uniqueness on actual intersections and
   glue over the open set. A valid test must allow varying charts,
   several local defining equations and nontrivial stabilizers.
3. Relate the resulting functions, restrictions, gluing and local
   algebra to the analytic structure of the embedded chart. Give a
   precise criterion for normality, including the link to integrally
   closed local rings if using that definition. The present scalar
   statement alone does not finish this argument.

For (3.4) the outstanding identification requires intrinsic smooth
tests of bidegree $(m,m)$ on a quotient of dimension $m+1$, the
ordinary Ricci current, the global prime components with their generic
orders and the exclusion of residual terms on deeper strata. Check
dimension zero separately. Track the cone angles, klt assertions,
holomorphic descent of the orbit line power, the relevant rational
Cartier and canonical classes, positivity and (3.16). Regular interval
identifications, critical levels, stabilization, generation,
algebraization, equivariant embedding and Stein factorization remain
to be justified where required.

Sun–Zhang p. 6 prints complex codimension two below (3.3). The transverse
fixed hyperplane has complex codimension one, hence real codimension
two. Page 8 uses both signs for the gradient. With $η=J∇u$ one has
$∇u=-Jη$. Neither passage was amended. Retain the [source record](Expectations.md)
and [source comparison](Reviews/sz04/Ratio.md#expectation-from-the-sources).

## Longer dependencies still open

* For 1.2, first obtain the actual polarized Fano fibration of
  Sun–Zhang 3.1 and simple connectivity in 3.10 without assuming a
  Ricci sign, splitting or whole-space rigidity. Compact Fano
  algebraicity needs separate attention. The earlier construction
  using parallel fields has the wrong dependency order here. Return
  to the varying regular fibers of that same fibration, direct image,
  descent, mass equality, saturation, Bochner identities, complete
  leaves and global splitting. See [the required order](Roadmap.md#required-milestones).
* For 1.3 and 1.4 retain the same projection, metric, potential and
  compact factor, including the limiting dimensions. Recheck the
  direct Kähler product conclusion with the new dependency on 1.2.
* For 1.5 the previous callers for both dimensions use a different
  argument. No §4 work was added in this batch. See the [full ledger](BranchPause.md#section-4-in-manuscript-order).
  C41 still needs resolution, the exceptional Cartier divisor and
  metric, the Levi estimate, positive mixed current, mass control
  and vanishing cutoff energy. A single blowup gives no general
  smooth resolution. C42 needs the bounded locally Lipschitz weak
  tests and an energy approximation. C43M remains exploratory.
  Compare the same frame and weight across charts under the
  negative-time pushforward. C43D and the divergence identity are
  open. The conditional C45 moments and energies still need those
  inputs, sublevel integrability, constancy and both final applications.

## Verification at the pause

The sender stopped the shared service and used `handoff-base` throughout.
The first attempt of `SZ106Extension` started from `8514e3ef` with
the Lean changes already in the working tree. The reviewed tree is
exactly the tree of `d39c433f`. The status command also covered all
nine new library modules and their nine tests explicitly.

| Check | Result |
| --- | --- |
| Strict build and affected callers | Exit 0. 298 changed library and test modules. The reverse import closure comprised 149 library modules and 149 registered clients. No other Lean paths or unsupported changes. |
| Import registration | Passed for 2,868 library modules and 1,375 test modules. This check reads the import graph. |
| Joint import | All 149 registered clients compiled together in `.research/drafts/SZ106Joint.lean`. |
| Independent clients | All 22 earlier clients passed again. The new independent client passed byte for byte. These 23 checks ran separately from the static graph, whose independent count is zero. |
| Joint transitive axiom audit | 406 production modules, 5,255 declarations including 2,555 private. Only `Quot.sound`, `Classical.choice` and `propext`. |
| Source integrity | All 1,708 entries of `../SOURCES.sha256` passed. The original five references and earlier scratch files remain in place. |
| Independent review | [Three stages complete](Reviews/sz04/BoundedExtension.md). The final judgment is limited to the local scalar claims. |

The sender’s receipt is `.lake/checks/SZ106Extension/attempt-1/result.json`,
with `build.log` and `audit.log` beside it. The branch index was refreshed
after the build. No full build of the unrelated modules or the entire
`LeanGeometryTests` root, whole-library axiom audit, destination check
or upstream CI was run for this revision. The joint import covers the
affected clients only. None of the four requested endpoints has final
source-order acceptance, a final independent judgment or author
confirmation. Earlier checks in other environments retain their
original scope.

## Saved work

Paths below are relative to the root of the research checkout.

* `../scratch/SZ106Return/drafts/` holds the 191 returned Lean drafts,
  including `SZ106A.lean` through `SZ106G.lean`, `SZ106Joint.lean` and
  the integrated `SZ106.lean` (SHA-256 `9b5c4ef3251cb3546d55b6dff649ebf539170ccf236b080de1d23bbd7f7f7a12`).
  For new work, copy only the required drafts to `../scratch/xz03/`.
  The formal modules and registered clients are authoritative.
* `../scratch/SZ106Return/independent/` holds the 23 final clients,
  including `IndependentSZ106.lean`. The hashes in the [reviews](Reviews/sz04)
  identify these versions. Paths beginning with `.research/` in those
  reports refer to the sender's checkout. The evidence archive preserves
  the six earlier versions separately.
* `../references/` contains the supplied PDFs and manuscript TeX.
  Keep `../scratch/xz03/`, in particular `Join.lean`, `SZ80Test.lean`,
  `C41*.lean`, `C42*.lean`, `C43MNotes.md` and `C45*.lean`, the six
  `../scratch/R-XZ03-*/` directories and the other inherited drafts.
  The [previous inventory](BranchPause.md#saved-files-and-restart)
  describes their origin. No research file needs to be overwritten.

## Restart only on instruction

From the existing checkout, read [AGENTS.md](../../AGENTS.md) and
follow `../WORKFLOW.md`. The lead can recover the checkpoint and check
the local receipt with the following commands.

```bash
python3 -B scripts/focus.py --role lead papers/XuZhang-Shrinkers
git status -sb -uall
../scratch/withenv python3 -B scripts/check_batch.py status SZ106Return --covers \
  LeanGeometry.Bridges.Kahler.ShrinkerCircleBoundedExtension \
  LeanGeometryTests.ShrinkerCircleBoundedExtension
```

Read [Current task](Roadmap.md#current-task), [BranchPause](BranchPause.md),
the [last review](Reviews/sz04/BoundedExtension.md), the
[registered application](../../test/LeanGeometryTests/ShrinkerCircleBoundedExtension.lean)
and the independent client above. Start at the [first unresolved
question](#first-unresolved-question). The SZ80 starting point is historical.
For a fresh comparison of this return use `6a9d8e3e` as the local base.
For subsequent work use the integrated revision as the new baseline.

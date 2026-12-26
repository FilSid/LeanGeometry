# P2.5 · Reviewing a mathematical contribution

The [review standard](../docs/acceptance.md#one-standard-for-both-readers)
covers the mathematics. The [PR procedure](../docs/acceptance.md#before-merging-into-main)
covers submission and evidence.

## How much of an outside review should we repeat?

Under [P2.5.7](../docs/acceptance.md#receiving-a-contribution), a contributor's
independent review can suffice if it meets the
[source-first requirements](../docs/acceptance.md#independent-source-review)
for its scope. Distinguish the account that posted it from
the person or agent that examined the mathematics. A contributor can relay
a review from a fresh agent on the same account. A second account copying a
verdict adds no mathematical evidence. Look for what the reviewer derived
from the source, tried as a caller and found about the actual scope.

### Restricting a varifold

Suppose a PR promises that for every measurable region `U` we can restrict
the measure on position-plane pairs and then take its spatial weight, or
take the weight first and restrict it to `U`. Both must give the same measure.

In a local exercise the contributor and independent reviewer used the same
declaration name, `weight_restrict`, throughout. The reviewer wrote a client
from the specification before seeing either implementation. Its key line was
`weight_restrict V hU` with `hU : MeasurableSet U`.

1. The first version required `IsOpen U` and `OpensMeasurableSpace E`. Its
   certificate correctly covered only that special case. Local replay and
   the offline PR collector succeeded. The intended client exposed both
   extra requirements. A separate call on the real line isolated one of
   them, since `{0}` is measurable but not open. The receiver returned
   this failed call to the contributor.
2. The contributor passed `hU` in place of `hU.measurableSet` to Mathlib's
   [`Measure.restrict_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Restrict.lean#L329-L334)
   for the first projection, keeping the same reversal of the equality.
   Both extra assumptions disappeared. The original client and the singleton
   call passed. The reviewer can reuse the projection analysis and focus on
   the changed assumptions and proof. The new head needs its own independent
   verdict, verification and certificate.

The statement concerns restriction of measures. It makes no claim about
regularity of the restricted varifold or openness of a geometric domain.

**Library decision.** The corrected statement passes the mathematical
comparison. Use [Mathlib directly](../docs/knowledge-map.md#varifold-restriction)
in the library. The same goals, including evaluation on an arbitrary set,
retaining both atoms over an included point and restriction to a non-open
singleton, passed with just the basic varifold import. The demonstration
declaration stays outside the library. A roadmap covering this identity
can cite the application and move on to the missing geometry.

For example, when `U` is measurable, the restricted measure satisfies
[`IsOn U`](../LeanGeometry/GMT/Varifold/Basic.lean#L25-L29) exactly when
`U` is open and the original weight is finite on every compact subset of
`U`. The restriction gives zero mass to the complement and preserves the
weight of each such compact set. The singleton in the exercise satisfies
the weight identity and fails the openness condition. This distinction
was checked in an isolated Lean client. A reusable domain lemma would
need a geometric use of its own.

## P2.5.11 · What earns a public name?

Apply the [library criteria](../docs/architecture.md#when-a-public-name-helps)
when planning and reviewing a result. Compare calls under the same
hypotheses. The following decisions illustrate different benefits.

- **Finding a result.** If only the search vocabulary changes, a subject
  link and a tested call may suffice, as for restriction above.
- **Using a definition.** The existing [`weight_apply`](../LeanGeometry/GMT/Varifold/Basic.lean#L31-L33)
  also has a one-line proof. It lets [first variation](../LeanGeometry/GMT/Varifold/FirstVariation.lean#L103)
  and [comparison with PaperLib](../LeanGeometry/Compat/Varifold/Basic.lean#L47)
  rewrite spatial mass without unfolding its implementation. Given
  `h : weight V A = 0` and `hA : MeasurableSet A`, the command
  `rw [Measure.map_apply measurable_fst hA] at h` needs `weight` unfolded
  first. Keep `rw [weight_apply V hA] at h` available to these callers.
- **Removing a mathematical obligation.** The one-line
  [`IsDLSLipschitzDomain.sameTrace_iff`](../LeanGeometry/GMT/QValued/DLSTheorem08.lean#L42-L46)
  obtains the [two required scalar trace results](../LeanGeometry/GMT/QValued/DLSBoundaryDirichlet.lean#L107-L113)
  from bounded Lipschitz geometry. For Sobolev maps at exponent two with
  given traces, [pasting on a ball and annulus](../LeanGeometry/GMT/QValued/DLSAnnulusPaste.lean#L151-L181)
  uses both directions of the equivalence. The geometric assumptions now
  suffice at each call.
- **Sharing a construction.** [`SmoothMaterialCover`](../LeanGeometry/Geometry/Submanifold/MaterialCover.lean#L21-L38)
  fixes the charts independently of the immersion and time. It serves
  [classical flow](../LeanGeometry/Huisken1990/ClassicalFlow.lean#L211-L231)
  and [general smooth flow](../LeanGeometry/MeanCurvatureFlow/Material.lean#L26-L41).
  Their evolution equations can stay separate. Look for such a common
  choice or invariant, and check that each application retains its full
  hypotheses and conclusion.

### Simplifying a repeated step

In [material variation](../LeanGeometry/Geometry/Submanifold/Variation/MaterialVariation.lean#L23-L27),
[vector transport](../LeanGeometry/Geometry/Submanifold/Variation/VectorTransport.lean#L29-L33)
and Ilmanen's [first variation](../LeanGeometry/Ilmanen1995/VectorFirstVariation.lean#L155-L159)
and [Gaussian variation](../LeanGeometry/Ilmanen1995/FixedGaussianChartVariation.lean#L202-L206),
the same argument split into cases inside and outside an open set.
Searching by the two mathematical steps sufficed. `ContinuousOn.mul` gives
continuity of the product on the open set. By `tsupport_mul_subset_left`
the topological support of the product lies in that of the cutoff, so
`ContinuousOn.continuous_of_tsupport_subset` gives global continuity.
The four private statements and imports stay in place, including the
[use from a fifth module](../LeanGeometry/Ilmanen1995/FrozenChartVariation.lean#L48).
The shortened proofs and callers build together.

### When to revisit a short interface

Consider `weight_restrict` again if geometric arguments repeatedly have to
unfold `weight`. First compare with a local equality. In the `IsOn` example
above, one `have` using `Measure.restrict_map` serves both the complement
and compact-set arguments. If separate callers eventually need a shared
rule, try equality of measures before adding more specialized corollaries.
The same equality lets one evaluate on any set and transfer an almost
everywhere assertion. Only the restricting set needs to be measurable.

Even similar calls can concern different objects. The
[ball](../LeanGeometry/Ilmanen1995/UnitComponentArea.lean#L114-L122) and
[chart](../LeanGeometry/Ilmanen1995/MarkedProjectedGraph.lean#L93-L96)
proofs use [surface planes](../LeanGeometry/Ilmanen1995/SurfaceVarifold.lean#L17-L23).
Mathlib's projection formula applies to both plane models. A lemma for
`OpenGA.Grassmannian E 2` alone cannot be applied directly to the surface
model.

[`toPaperLib_weight`](../LeanGeometry/Compat/Varifold/Basic.lean#L35-L38)
identifies spatial measures before and after converting planes to
orthogonal projections.
Both [density](../LeanGeometry/Compat/Varifold/Stationary.lean#L20-L25) and
[Brakke flow](../LeanGeometry/Compat/Brakke/PaperLib.lean#L42-L44)
use that equality without repeating the comparison.

For comparison, Mathlib checks for [more general existing theorems](https://github.com/leanprover-community/mathlib-landing/blob/cbc15149f0efd02010e23883950fad2bb53420ed/community/templates/contribute/pr-review.md#L489-L503)
and values [useful rewrites and known applications](https://github.com/leanprover-community/mathlib-landing/blob/cbc15149f0efd02010e23883950fad2bb53420ed/community/templates/contribute/pr-review.md#L694-L705).
Formal Papers [keeps paper-specific helpers local](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/AGENTS.md#L25-L29).

## What does an executable property check?

The test is a mathematical statement that Lean checks again when its inputs
change. It can use a noncomputable definition. For spatial weight, forget
the plane but keep the position. For every measurable region `A` the answer
must be the mass of all pairs whose position belongs to `A`.

Consider two candidates for the spatial weight of a measure on positions
and planes over the real line. Both are additive and preserve total mass.

- Push forward by `(x, P) ↦ x`.
- Push forward by `(x, P) ↦ -x`.

Isolated Lean 4.36 runs gave identical printed types and axiom lists
for both laws. An independent reader who saw the specification and the two
implementations suggested testing a unit atom at `(1, P)` against the
singleton `{1}`. Lean verified mass one in the first case and zero in the
second. This distinguishes the two candidates. A candidate that is right at
`1` could still be wrong elsewhere.

The [existing client](../test/LeanGeometryTests/VarifoldVariation.lean#L14-L20)
uses [`weight_apply`](../LeanGeometry/GMT/Varifold/Basic.lean) in one
direction and Mathlib's [`Measure.ext`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean#L143-L146)
in the other. A measure satisfying this law on every measurable set
is uniquely determined. Once the law itself matches the mathematical
source, further point tests for that same question are unnecessary.

## When to reopen a comparison

The [optional local comparison](../docs/acceptance.md#locating-a-changed-definition)
uses the existing LeanAFskills driver. In a four-way trial the additivity
and total-mass statements and their axiom lists stayed fixed.

| Change from the projection `x` | Change to local statement inputs | What settles the issue |
| --- | --- | --- |
| Rewrite the additivity proof only | None detected | Check the changed proof. Keep unaffected statement analysis. |
| Use `-x` | Definition body changed | The unit atom witnesses a different measure. |
| Use `-(-x)` | Definition body changed | Lean proved equality with the projection for every input measure by double negation. |

These were isolated experiments. A change calls attention to the affected
definition. The mathematical check determines its significance.

## Four tests that change a decision

1. **Can a wrong definition also pass?** Both the first marginal and the
   constant zero measure preserve addition. A unit point mass must give
   spatial mass one on the whole space. Test that prediction independently
   of the definition. In the library the [Brakke plane test](../test/LeanGeometryTests/BrakkePlane.lean#L13)
   distinguishes loss from creation at the endpoint of the same interval.
2. **Can all premises hold together?** Unpack custom structures and typeclass
   arguments. [`IsOn U V`](../LeanGeometry/GMT/Varifold/Basic.lean) forces
   zero weight outside `U`. Adding positive exterior mass makes every
   conclusion vacuous. For a suspect interface, seek one nondegenerate
   joint instance or a construction from the source assumptions. Failure
   to find a witness alone does not prove inconsistency.
3. **What has the caller already supplied?** Look for the desired conclusion
   hidden in a field. The [atlas inverse](../LeanGeometry/Ilmanen1995/RelativeImmersedSurfaceSlice.lean#L27)
   also illustrates a subtler issue. Evaluating `inverse 0 (0, 0)` forces
   `M` to be inhabited. The [public theorem](../LeanGeometry/Ilmanen1995/SmoothMaterialLocalCurvatureEstimate.lean#L133)
   handles the empty case separately. Likewise, check integrability before
   interpreting a totalized integral and finiteness before using `toReal`.
4. **Do the local inputs give the whole conclusion?** In the
   [component client](../test/LeanGeometryTests/IlmanenUnitComponents.lean#L125)
   the subsequence works for all labels in a ball. It can depend on the
   ball. A global claim still needs a common choice and assembly.

Keep a missing proof in an isolated draft. A proved conditional result
can stand on its own when the new hypothesis is explicit, independently
meaningful and useful. Keep the stronger claim open. If the source itself
fails, retain its wording and give the counterexample and corrected scope.
For [Ilmanen Theorem 3](../papers/Ilmanen1995/README.md), the disk at
`ε = 13` refutes unrestricted positivity. The proof for `0 < ε ≤ 1`
does not establish that this range is sharp.

## An example of review reuse

The [pointwise density client](../test/LeanGeometryTests/TangentConeCompat.lean#L15)
can reproduce the invocation in an earlier review. It cannot renew an old
certificate or establish almost-everywhere existence. For a new revision
[review the changed inputs](../docs/acceptance.md#reusing-a-review),
including the definition of the tangent and normalization of density.

## Precedents and a trial

- [LeanAFskills](../.agents/skills/lean-statement-audit/SKILL.md) reconstructs
  the target from the source and inspects definitions. Reserve the full
  procedure for frozen claims under the [project workflow](agent-workflow.md).
- [Mathlib's review guidance](https://github.com/leanprover-community/mathlib-landing/blob/cbc15149f0efd02010e23883950fad2bb53420ed/community/templates/contribute/values.md#L69-L85)
  gives definitions special attention. Its [real volume theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L53-L71)
  identifies two constructions via translation invariance, normalization
  and uniqueness.
- [Formal Papers](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/AGENTS.md#L39-L42)
  checks joint witnesses and guards on totalized operations.
  [PaperLib](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Geometry/GeometricFlow/AllardRegularity.lean#L745-L800)
  tests unit density on planes of two multiplicities. Its [projection examples](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/MeasureTheory/Geometric/ProjectionGrassmannian.lean#L657-L726)
  accept a coordinate projection and exclude the identity in dimension two
  when rank one is required.
- [Tau Ceti Review](https://github.com/TauCetiProject/TauCetiReview/blob/c4fad1e9b1139dd19b49cd283e8b612834a227dc/REVIEWING.md#L162-L190)
  records distinct author and publisher accounts as coverage metadata.
  It [tracks where an earlier decision came from](https://github.com/TauCetiProject/TauCetiReview/blob/c4fad1e9b1139dd19b49cd283e8b612834a227dc/runner/casefile.py#L45-L117)
  and separates two optimizations. A reviewer taking over can defer
  repeating earlier positive checks while another issue blocks the PR.
  Stale checks must run before approval. A green check on the same head
  and merge base can be reused if there is no conflicting local finding.
  Separately, the original reviewer can carry an approval across commits
  for the same patch digest and rubric version. LeanGeometry borrows the
  scheduling idea, keeps the original review reference and requires
  [a fresh verdict for each new head](../docs/acceptance.md#reusing-a-review).
- [Lean 4.36](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Check/Compare.lean#L67-L87)
  follows constants referenced in types during structural comparison.
  That principle helps identify review scope. Source fidelity still
  needs mathematical judgment.

## P6 follow-up

- [ ] Confirm on GitHub what reruns when a PR is edited to link certificates.
  The [workflow](../.github/workflows/lean.yml) handles `edited` and recomputes
  the scope even for the same head. Local plan replay cannot confirm a hosted run.
  Keep the [library audit](../docs/architecture.md#import-checks-and-verification)
  and the two independent topic checks. The Ilmanen and Q-valued scans each
  reached every source in their topic through their own imports and printed
  named axiom dependencies. The library audit discovers sources independently,
  including modules outside the root import. The DLS intrinsic check tests a
  different restriction on proof dependencies.
- [ ] Before integrating the development branch, check the full diff
  against the then-current upstream `main`. At `5d7be8b` the comparison
  with `2b22c85` spanned 244 files. The cutoff review covered only the
  four private rewrites and five named callers. Check the remaining
  mathematical scope and obtain current evidence for the final head,
  including the [separate report and log](../docs/acceptance.md#separate-packages)
  for `examples/starter`. The initial report covers `0a5a969` only.
  Reuse [unaffected analysis](../docs/acceptance.md#reusing-a-review).
  See the [P6 sequence](README.md#p6-integration-and-recovery).
- [x] Support independent review of
  [an instance in another namespace](../LeanGeometry/Imports/Bundles.lean#L42)
  or [upstream imports](../LeanGeometry/Imports/Riemannian.lean).
  The [public client](../docs/acceptance.md#who-provides-the-result)
  checks exports and defining modules in Lean. A local declaration retains
  its own name. Upstream evidence covers reuse through the reviewed import.
  Include both in the scope review even when no `LeanGeometry.*` name was added.
- [ ] After rollout, test real fork contributions and [evaluate review reuse](#evaluating-review-reuse-after-rollout)
  using the records below.

### Evaluating review reuse after rollout

Use real PR discussions, CI artifacts and later corrections. For a fixed
intake period and equal follow-up time, report how many merged mathematical
PRs relying on contributor review later needed a confirmed correction to
their accepted scope or mathematics, out of all such PRs observed for that
long. Separate foundational changes from routine results and distinguish
defects already present at merge from later dependency changes. Record
issues caught before merge separately. Count a PR once per measure.

Where available, compare actual receiver effort for similar contributions
and note what a further review caught. Treat missing time as unknown.
Undiscovered errors and the choice of which PRs to recheck limit inference.
This is an observed correction rate. It cannot establish the true error
rate or the causal effect of reuse. Exclude simulations and require no
additional contributor report.

After rollout, test a fresh fork with Codex, Claude Code and Copilot.
Check what each actually loads, preview a mixed-package change offline
and compare it with upstream CI. On authorized test PRs, check a prose
change, a mathematical claim, a stale report after a push and its
replacement. Compare review time and missed changes on a proof rewrite
and a definition change with the same printed theorem type.

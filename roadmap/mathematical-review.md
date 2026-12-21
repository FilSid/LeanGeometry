# P2.5 · Reviewing a mathematical contribution

The [review standard](../docs/acceptance.md#one-standard-for-both-readers)
covers the mathematics. The [PR procedure](../docs/acceptance.md#before-merging-into-main)
covers submission and evidence. The question below concerns how much work
the receiving project should repeat when a contributor supplies an
independent review by their own agent.

## How much of an outside review should we repeat?

**P2.5.7 remains open.** An independent mathematical judgment is required.
The open question is when the receiving team needs to repeat work. Consider
three distinct questions about an outside review.

1. Who published the evidence? A GitHub account can post a report for an
   entire team. Even a signed CI artifact would identify a machine run.
2. Who actually reviewed the result? An author renaming a session or asking
   it to defend its own proof is still self-review. A fresh agent on
   the same account can reconstruct the target independently if it did
   not help produce the result. Account names and model choices alone
   cannot show who participated in the proof.
3. What can we check? Use the source, revision, comparison and client
   already provided. A reviewer who derived the expected endpoint from
   the source and checked it against the implementation leaves useful
   evidence. That detail alone cannot authenticate the reviewer.

**A low-cost option to try.** Check the actual change against the
[existing PR evidence](../docs/acceptance.md#before-merging-into-main).
When scope, independence and the relevant checks are clear, reuse the
review. If one point matters, identify the smallest question that would
change acceptance. For example, must a single subsequence work
simultaneously on every ball? Recheck that point and its consequences. A new public
foundation may warrant a fresh source comparison even with good evidence.
If independence is unresolved, keep the affected result pending and
seek a genuinely independent review. This proposal requires no private
chat transcripts, legal names, second GitHub account or additional form.

Before adopting a rule, compare how much receiver time a repeated review
takes and what it finds beyond the submitted evidence on the same revision.
Keep the existing review standard in force. Use ordinary PRs and existing
logs when available.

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
  and can carry some approvals across revisions. LeanGeometry retains
  [a fresh verdict for each new head](../docs/acceptance.md#reusing-a-review).
- [Lean 4.36](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Check/Compare.lean#L67-L87)
  follows constants referenced in types during structural comparison.
  That principle helps identify review scope. Source fidelity still
  needs mathematical judgment.

After rollout, test a fresh fork with Codex, Claude Code and Copilot.
Check what each actually loads, preview a mixed-package change offline
and compare it with upstream CI. On authorized test PRs, check a prose
change, a mathematical claim, a stale report after a push and its
replacement. Compare review time and missed changes on a proof rewrite
and a definition change with the same printed theorem type.

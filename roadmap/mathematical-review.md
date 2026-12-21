# P2.5 · Reviewing a mathematical contribution

The [review standard](../docs/acceptance.md#one-standard-for-both-readers)
covers the mathematics. The [PR procedure](../docs/acceptance.md#before-merging-into-main)
covers submission and evidence. The question below concerns how much work
the receiving project should repeat when a contributor supplies an
independent review by their own agent.

## How much of an outside review should we repeat?

**Proposal for discussion.** Decide by the mathematical impact and the
evidence available. Apply the same standard to project members and forks.
Use the existing comparison and client. No second GitHub approval or
standing review panel is needed.

| What the receiving reviewer finds | Suggested action |
| --- | --- |
| Routine result using familiar definitions, traceable independent review and a working client | Reconstruct the intended use. Replay that client and check the diff against the evidence. Reuse the matching analysis. |
| New foundation, changed meaning, a major theorem or a correction to the source | Have an independent project-side reader reconstruct the relevant definitions and target before reading the submitted comparison. Check the decisive example and affected uses. Reuse other verified parts. |
| A disagreement confined to a hypothesis or one implication | Isolate the first disputed point and recheck the conclusions that depend on it. Keep unrelated findings. |
| Missing evidence, uncertain independence or unbounded impact | Keep acceptance pending. Obtain the missing review or reconstruct the affected result in full. |

For each decision distinguish what the submitted report says, what the
receiver reproduced and what remains uncertain. A different agent label
alone cannot establish independence. A reproducible trace can be a link
to the reviewed revision, the independent comparison and the actual client.
A private conversation transcript is unnecessary.

## A test of the proposal

Consider two candidates for the spatial weight of a measure on positions
and planes over the real line. Both are additive and preserve total mass.

- Push forward by `(x, P) ↦ x`.
- Push forward by `(x, P) ↦ -x`.

Two isolated Lean 4.36 runs gave identical printed types and axiom lists
for both laws. An independent reader who saw the specification and the two
implementations suggested testing a unit atom at `(1, P)` against the
singleton `{1}`. Lean verified mass one in the first case and zero in the
second. This distinguishes the two candidates. To establish the definition
in general, check its value on every measurable set, as in
[`weight_apply`](../LeanGeometry/GMT/Varifold/Basic.lean).

A single failed proof by `rfl` would only show that this direct check
failed. The measured discrepancy proves the mathematical difference.
This was a controlled comparison with no acceptance verdict.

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
- [Formal Papers](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/AGENTS.md#L39-L42)
  checks joint witnesses and guards on totalized operations.
  [PaperLib](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Geometry/GeometricFlow/AllardRegularity.lean#L745-L800)
  tests unit density on planes of two multiplicities.
- [Tau Ceti](https://github.com/TauCetiProject/TauCetiReview/blob/eeddcfde3c314377cd57a589244165f45d5cb51e/REVIEWING.md#L112)
  reuses complete reviews at the same head. Its
  [review rubric](https://github.com/TauCetiProject/TauCetiReview/blob/eeddcfde3c314377cd57a589244165f45d5cb51e/rubrics/_common.md#L41-L74)
  focuses comments on actionable findings.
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

# P2.5 · Reviewing a mathematical contribution

Discussion draft. [Review and formal acceptance](../docs/acceptance.md)
sets the current requirements. The ideas below can use the existing
comparison, tests and PR evidence. They introduce no new form or service.

## What exactly is being accepted?

Start from the cited version or the user's specification. Independently
write down the conclusion an ordinary caller should get, with only the
inputs available at that point. Then compare the submission and the prior
review. An independently typed `example` can catch an extra hypothesis
that `#print sig` and `assert_no_sorry` alone would leave to the reader.
Inspect the definitions on both sides. A client written entirely in terms
of the contributor's new predicates can share the same mistake.

Compare the actual diff with the claims in the reports. Follow changed
definitions, instances and exports into the affected uses, including
other packages. CI can establish that a package has a report. One report
for one result cannot vouch for an unrelated theorem in that package.
For a separate package, read its build, test, client and axiom logs.
The root build of the starter file, for instance, uses the root environment.

An author can arrange a review by another agent. The maintainer should
be able to trace the review to a separate participant, its inputs, the
comparison and the exact head. If independence or coverage is unclear,
obtain an independent review of the unresolved scope before merging.
Different names in unsigned text give insufficient evidence by themselves.
The same test applies to maintainers and outside contributors.

## Where should review time go?

| Contribution | Suggested use of independent review |
| --- | --- |
| New foundational definition, changed instance or convention | Check meaning first. Try an instance that separates plausible definitions. Retest affected callers. |
| Requested theorem, standalone lemma, major intermediate result or correction | Check the exact claim, including every deviation, and its proof and use. For key source statements retain early review and author confirmation before freezing. |
| Routine lemmas supporting the same claim | Examine them with their caller. Give each shared construction one review within the milestone. |
| Proof rewrite or module move | Confirm the interface and reachable definitions still agree. Inspect the changed proof or exports, replay clients and renew the verdict for the head. |
| Pure tooling, tests or prose | Use CI verification. Recheck any actual change to a mathematical claim, even if it appears only in a source index. |

Resolve a wrong definition, missing source hypothesis or broken client
before polishing proofs. For each material objection give the location,
the first failing use or mathematical reason and what would resolve it.
Group repeated consequences of one issue. Link existing evidence.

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

## What can be reused?

On the same revision, check the source, target, evidence and scope before
reusing a complete independent verdict. Reopen a disputed point and its
consequences. A source correction can matter even if the code is unchanged.

On a new revision, cite the earlier comparison in the existing review.
Check the source passage, dependencies, definitions, instances, pins,
proof and intended client for drift. Reuse unaffected reasoning. Recheck
the changed parts and their consumers. If the impact is uncertain,
reconstruct the affected claim from the source. Always require a current
independent verdict and rerun the checks for a new head. For example,
replaying [the pointwise density client](../test/LeanGeometryTests/TangentConeCompat.lean#L15)
can confirm the old use. It cannot renew an old certificate or establish
almost-everywhere existence.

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

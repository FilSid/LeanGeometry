# Unit tangent transfer in LeanGeometry

**One new main-library claim passed review and local issuance** at
[0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2](https://github.com/FilSid/LeanGeometry/commit/0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2).
[Certificate](certificate.md) · [Independent comparison](review.md) ·
[Replay](checks/replay.log) · [Earlier recovery and cost analysis](../f64c56c75e61dfc8f7d93c225814347c4bb7e6a3/README.md).
**Merge status remains NOT READY.** This record covers the [nine-path delta](checks/paths) from
`f64c56c75e61dfc8f7d93c225814347c4bb7e6a3`. It does not reissue any historical claim.

## Mathematical decision

Use [`LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff`](https://github.com/FilSid/LeanGeometry/blob/0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2/LeanGeometry/GMT/Rectifiable/TangentTransfer.lean)
for Borel sets N ⊆ M with finite area near x. The omitted area in open balls must be
little-o of rᵐ at positive radii tending to zero. Transfer keeps the point, plane, multiplicity one
and convergence on every signed continuous compactly supported test. It admits m = 0 and imposes
no membership premise. The [original type](../pilot/harness/Target.lean) is the file called
`original/pilot/harness/Target.lean` in the review.

The [first proof](../pilot/labs/78d344/project/Transfer.lean) separates the change of radius
from convergence. The [second proof](../pilot/labs/a4d5ed/project/Transfer.lean) isolates the
unscaled integral error. Retain the latter estimate for arbitrary measures on real normed
spaces and the former limit argument for an arbitrary nonnegative extended mass function.
Both are private to the theorem. Their exact witnesses are proof choices. Promote a helper
at its own mathematical level if a later application needs it separately. The API has one
public name and no dependency on Tau Ceti's rectifiability theorems.

The [registered client](https://github.com/FilSid/LeanGeometry/blob/0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2/test/LeanGeometryTests/TangentTransfer.lean)
checks the frozen type, density, isolated origin with an added ray, punctured line with an extra
point and transverse lines. A second line adds exactly 2r, giving density two. In the other
direction, [deleting half a line](checks/NoInclusion.lean) makes the one-sided error zero but
destroys the unit tangent ([Lean check](checks/NoInclusion.log)). This additional regression
uses the existing half-plane result and remains outside the public library.

For a Borel piece of a locally finite Borel carrier the test adapts Tau Ceti's closed-ball
estimate by monotonicity and Euclidean volume scaling. It transfers **an existing** unit
tangent almost everywhere on the piece. The [next task](https://github.com/FilSid/LeanGeometry/blob/0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2/roadmap/gmt-and-mcf.md#resuming-the-tangent-plane-problem)
is unit blow-up on suitable pieces. Neither a pointwise cone bound nor this transfer implies
the general almost-everywhere existence theorem.

## Evidence and independent replay

* [Early statement](statement.md), [verdict](review.json), [reviewer client](reviewer.lean)
  and checks of [direct import](reviewer.log), [root](reviewer-root.log) and
  [both source files](reviewer-sources.log). The reviewer used a fresh context and a separate
  mathematical reconstruction, on the same infrastructure. The two anonymous pilot decisions
  are historical.
* [Locks and static checks](checks/static.log) include module and test registration, workflow
  tests and skill checks. The local link scan used [the archived scanner](../2173b9e75bf482a6f8d441514309a97cc5674baa/fresh/links.py).
  It checks paths and line bounds, not external sites or the meaning of an anchor.
* [Joint strict build, seven checks, topic imports and root client](checks/combined.log).
  [Issuance](checks/issue.log) reran the official build, test and transitive audit.
  Both used the prepared checkout. All 23,919 library declarations in 1,538 modules, including
  14,960 private declarations, used only the standard axioms. The test library and private
  scratch examples are checked separately from that count.
* [Focused rebuild](checks/clean.log) with empty root and local package outputs, private
  cache directory and artifact cache disabled. This compiled the six required local modules
  including OpenGACompat. All six public/private/server artifacts of the two changed modules
  matched. This used prebuilt external dependencies on the same machine. It does not certify
  their production history or establish a full cold rebuild or independent-machine recovery.
* [Negative controls](checks/controls.log) rejected the old `f919e7f` certificate 1, omission
  of the report and an uncovered density claim. CI, independent release retention, revision-specific
  reissuance for the entire refactor and upstream PR review remain outstanding.

Export and check the evidence snapshot as described in the [root index](../README.md).
From the trusted clean source at the reviewed revision, prepare the locked packages as in
`scripts/ci_project.sh` and the root CI job. Set `W` to the absolute path of this directory
in the verified export. Read the source and independent comparison before relying on any record.

```bash
set -euo pipefail
test "$(git rev-parse HEAD)" = "$(cat "$W/final-head")"
sha256sum -c "$W/checks/locks.sha256"
lake build --wfail LeanGeometry LeanGeometryTests
for client in "$W/reviewer.lean" "$W/checks/Root.lean" "$W/checks/NoInclusion.lean"
do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$client"
done
lake env lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean
lake env python3 scripts/check_knowledge_map.py
python3 -B scripts/check_contribution.py --base f64c56c75e61dfc8f7d93c225814347c4bb7e6a3 \
  --report "$W/certificate.md" --expect LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff --replay
```

For a separate local production check run `bash "$W/checks/clean.sh"` with `W` exported.
Reissuing against the same record is possible with `python3 -B scripts/acceptance.py "$W/review.json"`.
Keep new outputs separate. A changed revision requires a current decision.

## P6 disposition

P6.1 closes the historical scope at its reviewed commits, with this implication as a separate
addition. P6.2 demonstrates usable Git recovery and same-host continuation. A lost chat leaves
checked results, decisions, counterexamples and named gaps, but no uncommitted ideas, caches or
live proof state. P6.3 has reproducible local evidence. Keep the source ID, evidence ID and
independently held digest together. A movable branch cannot guarantee multi-year delivery.
P6.4 closes one feasibility pair. Neither deployment on a second host nor a causal estimate
of research acceleration has been established.

The simplification pass kept the 43-line project rules and 22-line geometry skill as routing
guides. The active workflow shed 60 lines by linking the frozen protocol. The map locates a
name, the paper index describes scope, and the topic roadmap identifies the next gap. Keep the
checker for rapid strict edits, the proof assistant's interactive tools for exploration and the
issuer for revision-specific evidence. No measurements support starting two services by default,
adding a scheduler or replacing independent review with a passing local check. A possible later
simplification is sharing the joint library/test invocation between CI and issuance after checking
driver semantics, log compatibility and warning controls. Changes to trust decisions need separate
review. Git deduplicates identical blobs. Preserve earlier records in place.

Proceed to P6.5 for public theorem scope, errata, attribution and citation, release retention,
first use and final documentation cleanup. Defer the release decision to P6.6.

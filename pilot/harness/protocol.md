### P6.4 unit tangent transfer trial

**Prepared, not run.** Use the [proposed transfer lemma](gmt-and-mcf.md#resuming-the-tangent-plane-problem),
a project question motivated by [GMT-stack](../papers/GMT-stack/README.md#local-gmt).
The exact type is recorded as `protocol/Target.lean` in the P6.2 recovery
archive under the source commit. Its SHA-256 is
`4337d1c53bafd17075085d616ff13280723e3ff8c8a2013268f67be1783fcb90`.
The common mathematical baseline is `f919e7f61f1fae4f7d07147ffc618a57dd9202ae`.
Keep its source, docs (including the existing hint), dependency pins and
Lean 4.36.0 fixed. Before timing, record the approved question, test
criteria, protocol revision and both environment identities outside the
working copies. If a matching result is already available, flag reuse
and reassess novelty before interpreting this as proof discovery.

**Statement.** Use the [existing predicate](../LeanGeometry/GMT/Rectifiable/TangentPlane.lean)
in any finite-dimensional real inner product space with its Borel structure.
For any natural `m`, Borel sets `N ⊆ M`, point `x` and given `m`-plane `P`,
assume `μHE[m]` restricted to `M` is finite on some neighbourhood of `x`
and `HasUnitTangentAt N x P`. The last hypothesis is convergence to zero
in `ℝ≥0∞` of the area of `(M ∖ N) ∩ Metric.ball x r` divided by
`(ENNReal.ofReal r) ^ m` as real `r` tends to zero from above.
Require `HasUnitTangentAt M x P`. Include `m = 0`. No membership at
the centre, global local finiteness, rectifiability or subsequence
assumption. Do not turn infinite area into zero by premature conversion.
Borel measurability matches the intended carrier application. The source
definition allows Hausdorff-measurable sets and assumes local finiteness
throughout. Here only finiteness near the centre is required.

**One paired pilot.** Randomize order and record the draw. Use separate fresh
contexts of the same model, reasoning effort and network policy, one
researcher per arm at a time. Both get the same question, local sources,
references, restrictions and acceptance criteria. A uses ordinary Lean,
Lake and text search. B may also use the research skills, Beam and shared
checker. Both may read the same index and documents. Record actual tool use. Keep all
services private to their arm and terminate them on interruption. No
cross-arm files, answers, caches or messages. Use identical independent
4-vCPU, 16-GiB Linux instances, three Lean threads and empty project caches,
with the same toolchain and pinned upstream inputs preinstalled. Allow 120
minutes per arm from task receipt through
independent pilot review and rework, including restart. Record initial
provisioning and later repository release checks outside this window.
Record outages, retries and deviations. If conditions differ, report a feasibility run only.

**One interruption per arm.** Stop after the first strictly checked
nontrivial estimate controlling the omitted term for compactly supported
tests, before the final limiting argument. An alternative route may stop
at its first checked substantive intermediate result used in the proof,
with the main result still open. Record the exact gap. An import, restatement
or already solved example does not count. If no such checkpoint occurs,
record no recovery observation. Count a paired recovery only when
both arms use a substantive pre-interruption result in the final proof
and add a new step after restart. Transfer only the base, pins, selected
tracked and untracked work, last check and open goal via a verified Git
snapshot or bundle. Test a stale base and a truncated copy separately.
Start a new context on another machine from durable inputs, without old
tool sessions. Recheck the prefix and require a new checked step in the
final argument. Include abandoned attempts and report both timeouts and completions.

**Blind acceptance.** Independent reviewers first reconstruct the goal, then
receive anonymized results and the same rubric. Require strict Lean
clients for the general type, transfer to a linear plane enlarged by a
nonempty set at positive distance, and a dimension-zero application.
Require written mathematical checks of why adding a distant closed disk
to a line can destroy global local finiteness of one-dimensional area,
and of the failure of dropping inclusion (line to ray at its endpoint)
and of replacing little-o by
big-O (two crossing lines). A failed tactic alone proves neither.
Require independent mathematical review, strict build, direct import,
`assert_no_sorry`, transitive axiom and source checks at the recorded
revision, and [formal acceptance](../docs/acceptance.md) for delivery.
Do not give the second arm feedback from the first.

Time first localization, setup, first successful check, proof, blocked
verification, recovery, repeated work and acceptance. Report wall time
without double-counting overlaps, CPU seconds, available model usage and
failed attempts separately. Divide A's time to equal acceptance by B's
only for comparable completions. Report censored runs as such. If only
B succeeds, the A cutoff divided by B’s time gives a lower bound under
the same fixed conditions. Neither a tool microbenchmark nor one pair
establishes a general 100× gain.


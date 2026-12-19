# How quickly can an agent check a proof edit?

[P2 proposal](../roadmap/agent-workflow.md) · [Skill sources](../.agents/UPSTREAM.md)

For repeated work on one proof, keeping Lean open saved more time than
starting a fresh process for each edit. For a one-off check, the cost of
opening a file can outweigh the benefit. This was a local experiment.
No persistent service or automatic integration was enabled.

## What we measured

We used [b22f375](https://github.com/FilSid/LeanGeometry/commit/b22f375133528fb309797bba795d33e906e29ebf)
with Lean 4.36.0, built dependencies, a four-CPU quota and 16 GiB of memory.
We ran each method on two temporary clients. The first used the
[Gaussian example](../examples/starter/GeometryStarter.lean). The second
appended a density-one example to the [tangent-plane test](../test/LeanGeometryTests/TangentConeCompat.lean).
Each client had an initial check followed by five changes to its last proof.
Each sequence included one type error and its repair. All four methods
detected both errors and accepted both repairs.

| Check method | Median of ten edits after opening | First checks of the two files | Sum of all twelve check calls |
| --- | ---: | ---: | ---: |
| Start `lake env lean` each time | 3.764 s | 8.26 s, 4.15 s | 50.15 s |
| Resolve `lake env` once, start Lean per check | 1.480 s | 1.36 s, 1.64 s | 17.60 s |
| Scott's `lean_check.py check --json` with a local daemon | 0.105 s | 9.00 s, 6.10 s | 16.28 s |
| Experimental direct calls to the same checker's `Session.check` | 0.0152 s | 8.82 s, 5.46 s | 14.42 s |

The last column sums time from each check request to diagnostics. It
includes opening files, and excludes edits, the outer launcher and
shutdown. The single-environment batch took 20.37 s including its launcher.
The CLI baseline and daemon requests alternated order. The other methods
ran later, so filesystem caches may favor them. The daemon had one worker
slot and kept both files open. Direct calls checked successive document
versions in one Python process, avoiding client startup and mailbox polling.
This internal API is experimental. It does not include agent communication.

Against a fresh `lake env lean` per edit, the daemon reduced median warm
latency by about 36× and the direct prototype by about 248×. Including
both first loads, the ratios of total check time were 3.1× and 3.5×.
Against running Lean in an already resolved Lake environment, the warm
ratios were about 14× and 97×. These samples cover
small edits late in a file. They do not measure a changed public definition,
a proof search, parallel throughput or time to an accepted result.

## What is available today

| Component | What the checked-in code provides | What remains to do |
| --- | --- | --- |
| Task coordination | [Task descriptions](../.agents/skills/lean-orchestrator/references/packets.md) and a [capacity estimate](../.agents/skills/lean-orchestrator/scripts/pipeline/prover_limit.py) | A host would have to implement [launch, ownership, quotas and recovery](../.agents/skills/lean-orchestrator/references/build-and-landing-pipeline.md#L338-L365). |
| Interactive checks | [One Lean language server per checkout](../.agents/skills/lean-orchestrator/scripts/pipeline/lean_check.py#L533-L590) with a shared index and per-file workers | Bound the lifetime to trusted work, refresh built imports, and report errors, warnings and stale dependencies separately. |
| Build concurrency | [Compile gate](../.agents/skills/lean-orchestrator/scripts/pipeline/compile_gate.py) limits concurrent compiler processes | Measure contention first. It does not schedule agents or limit language-server workers. |
| Integration | [Landing script](../.agents/skills/lean-orchestrator/scripts/pipeline/land.py#L695-L736) tests candidate changes in sequence on an integration branch | Its [sample configuration](../.agents/skills/lean-orchestrator/scripts/pipeline/pipeline.example.json) assumes a different layout. Adapt the trusted dependency check for the two local compatibility packages. Retain project tests, full audits, review and branch protection. |

Two controls explain why the fast path cannot grant acceptance.

- An unused parameter produced `ok: true` and one warning in the daemon.
  The same file failed with `-DwarningAsError=true`. Separate checks on
  the saved, integrated revision are still needed.
- The [import fingerprint](../.agents/skills/lean-orchestrator/scripts/pipeline/lean_check.py#L165-L207)
  tracked generated sources but missed existing build traces for 119 Qin
  and 7 OpenGA compatibility modules reachable from the root. Their build
  directories live at the package roots. One affected module was used by
  the tangent-plane client. Rebuild affected imports and reopen clients
  after such changes. Test this behavior before wider use.

## Next experiments

1. Compare edits near the start and end of a proof file, a changed import
   and a shared definition with downstream clients. Include a stale-import
   control. Track first loads, reopenings, memory and complete session time.
2. Compare starting from the topic handoff with starting from a historical
   log on matched tasks. Count repeated searches and time to the first
   verified use of a relevant result. Record when discovery avoids an
   entire proof.
3. Test the intended consumer before distributing a proof. Compare rework
   from late changes to assumptions. Give independent tasks disjoint files
   and compare one worker with two at the same resource limit.
4. Compare accepted outcomes at the same review standard. Count research,
   review, repairs, integration and waiting once each on the critical path.
   Report aggregate worker time separately. Avoid multiplying speedups from
   overlapping stages.

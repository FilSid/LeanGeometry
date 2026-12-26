# Which tools earned their upkeep?

I reviewed Git history from `2b22c85` through `bd30a18`, the Lean 4.36.0
sources and [archived evidence](https://github.com/FilSid/LeanGeometry/tree/5046501c6917de84c3ed6d3d2c6f55991253511c).
Git records maintenance activity. Neither commits nor test counts tell us
usage frequency, hours spent or savings.

| Component | Observed use and maintenance | Decision |
| --- | --- | --- |
| Formal evidence | The four scripts for issuance, package reports, local checking and PR collection account for 769 added lines across 16 commits. [PR 27](../bd30a18bb0b18f50246950ae7875d183c7bd6527/hosted/README.md) used 27 main certificates for 107 named claims and one Starter report. The [batch log](../bd30a18bb0b18f50246950ae7875d183c7bd6527/formal/logs/issuance) shows one shared build, test and audit and 27 separate clients. | Retain the shared parser and independent scope check. Check repeated claim lines in the existing validator. Repetition was checked separately on this PR. |
| Proof reader | The Lean extractor, Python renderer and HTML added 567 lines across four commits. I found one tracked [example](https://github.com/FilSid/LeanGeometry/blob/6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f/examples/proof-view/README.md), tests for graph exports and no measured reader demand. | Keep optional. Lake's module imports cannot distinguish constants in a theorem's type from those in its proof. The source graph records yet another question, the intended mathematical argument. |
| Shared checkout tools | Seven commits touched the upstream pipeline. [Pool review](../bd30a18bb0b18f50246950ae7875d183c7bd6527/last-code-review.md) documents two fixes for lost drafts. The integration queue ran on a fixture. I found no measured production landing rate. | Preserve recovery tests. Keep the queue off by default. The pilot used Git bundles for handoff. |
| Interactive feedback | Arm B logged four direct `lean_check.py check` calls. Neither arm used Beam. In the separate [six-edit trial](../pilot/post/compare.txt), the shared checker took 15.62 s total, versus 15.18 s with one resolved Lake environment and 29.64 s with six Lake invocations. | Prefer existing sessions for repeated edits. For short independent batches use fresh Lean processes with a common verified path. No Beam speed estimate follows. |

The first two rows account for 1,336 of 1,942 non-test additions under
`scripts/` (`git diff --numstat 2b22c85 bd30a18 -- scripts/`, excluding
`scripts/test_*`). Commit counts use `git log 2b22c85..bd30a18 -- <paths>`.

## Simplify now

Keep the lesson and anchor in [the workflow](https://github.com/FilSid/LeanGeometry/blob/6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f/roadmap/agent-workflow.md#first-parallel-proof-trial).
Link to the [archived table and traces](../f64c56c75e61dfc8f7d93c225814347c4bb7e6a3/parallel/README.md)
instead of maintaining a second table. I reran its read-only `report.py`.
Wall time fell from 61.677 to 56.370 seconds while aggregate worker time
rose from 60.156 to 110.849 seconds. The archive lacks the failed drafts.
The separate replay supports a shared proof with weaker hypotheses.

Lake 4.36's `Package.test` builds the configured library driver, so CI
already shares a build for both targets. Changing the issuer's recorded
commands would also change certificate parsing. Preserve compatibility.

## Recovery and the next measurement

[Cold replay](../pilot/recovery.md) and [both continuations](../pilot/README.md)
shared a host. Separate directories, processes and sessions cannot establish
machine independence. The [archived procedure](../f64c56c75e61dfc8f7d93c225814347c4bb7e6a3/README.md)
needs a separate clean host, an isolated researcher, a checked unchanged
prefix, new mathematics using it, a strict client and independent review.
If the old development branch is unavailable, verify the baseline's ancestry
against the archived merge `dd0a3ff`. The published solution rules out reusing
the question as an unseen speed trial. Use new tasks of differing difficulty,
include failures and review, and compare time to the same accepted outcome.

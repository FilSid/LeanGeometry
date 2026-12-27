# LeanGeometry P8 verification records

Each directory refers to a full source commit. Verify published files
with `sha256sum -c SHA256SUMS`. The [development record](https://github.com/FilSid/LeanGeometry/blob/refactor/p7-upstreams/roadmap/p8-results.md)
describes the mathematical scope, independent reviews and test limits.
The [handoff](https://github.com/FilSid/LeanGeometry/blob/refactor/p7-upstreams/roadmap/p8-architecture.md#current-task)
lists the delivery conditions. Only the maintainer can approve and merge.

## Current task

The cumulative delivery remains open. Verify the standalone parent
transition at `39205257`, including the
[cold build](https://github.com/FilSid/LeanGeometry/actions/runs/52079336724).
Separately verify both proof changes, the ordinary contribution path
and the cumulative release at its own head. Keep private trials out
of the release. Both published run data and independent mathematical
judgments are needed. Actions status alone cannot close the transfer.

## P8.4

- [Coexistence](https://github.com/FilSid/LeanGeometry/actions/runs/52049231169)
  at `155b3a78` passed all three builds. The
  [log retrieval](https://github.com/FilSid/LeanGeometry/actions/runs/52062777988)
  recovered the original root transcript.
- [QinBridge successor log](58ab037c3c6118ddabfd6075f2df938fdc833dee/papers-Tosatti-KAWA-QinBridge.log)
  at `58ab037c` covers the replacement after removing the child.
  Seven main records and one package report passed for that transition.
  The local child archive has SHA-256
  `a0294c0253cb25ced34e33180d09100d038b94dba7443e2901932792125319f4`.
  It retains the detailed reviews and the authenticated joint logs.
  KAWA still existed on that revision.

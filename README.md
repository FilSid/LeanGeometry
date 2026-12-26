# LeanGeometry P6 evidence

## Integration and limits

[PR 27](https://github.com/FilSid/LeanGeometry/pull/27) merged on 2026-12-24.
The maintainer merged `dd0a3ff` at 11:32:15 UTC. The reviewed head
`bd30a18`, the successful replacement test merge and the actual merge
share tree `b0ecbc1d9922c04fa1ab81e1050a1fd1523f315e`.
[Main CI](https://github.com/FilSid/LeanGeometry/actions/runs/51576098176)
passed. The final hosted verification and archival work were retrospective.
They cannot fill in a missing pre-merge handoff.

The [107 targets](bd30a18bb0b18f50246950ae7875d183c7bd6527/formal/claims66.txt) include 103 local declarations
and four explicit upstream uses in 27 certificates. Starter is separate.
The earlier inventory of 106 describes a different revision. The
[original provenance record](bd30a18bb0b18f50246950ae7875d183c7bd6527/formal/provenance.md) identifies 5,299
Mathlib cache archives without a full mapping to their producers' strict
build logs. The formal provenance requirement remains unmet for those
archives. Earlier certificates retain their original wording and scope.

- [LG4 first start at `6230611`](6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f/README.md)
- [Local follow-up at `61a8186`](61a81860f80d983dfd59dd83dbf190501ea47804/README.md) including the public API
  comparison, migration, trial proofs and outstanding checks. This branch
  descends from the historical evidence snapshot
  `5046501c6917de84c3ed6d3d2c6f55991253511c`.

## Records for the merged source

[PR 27, first deployment and main verification](bd30a18bb0b18f50246950ae7875d183c7bd6527/hosted/README.md) · [GitHub verification record](bd30a18bb0b18f50246950ae7875d183c7bd6527/hosted/verification.md)

[Formal acceptance at bd30a18 before hosted verification](bd30a18bb0b18f50246950ae7875d183c7bd6527/formal/README.md) · [Certificates](bd30a18bb0b18f50246950ae7875d183c7bd6527/formal/certificates) · [Starter](bd30a18bb0b18f50246950ae7875d183c7bd6527/formal/starter/starter-report.md)

[First use, final development and P6.6 preflight at bd30a18](bd30a18bb0b18f50246950ae7875d183c7bd6527/README.md) (no new certificates)

[English documentation, KAWA data and GitHub rendering at 2eec32e](2eec32e617d0ad7977b848c3fe5435e3ebd61aef/README.md)

[GitHub math display follow-up at 8eb0d15](8eb0d155dc708fb48904d155ed40ebc2534762be/README.md)

[Homepage, corrections and subject reviews at 618b71b](618b71b62787d45ae313a9860275edde3a96647c/README.md) (documentation review)

[Unit tangent transfer, review and replay at 0e54ddf](0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2/README.md)
· [Certificate](0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2/certificate.md)

[Remote history audit and independent-machine procedure](f64c56c75e61dfc8f7d93c225814347c4bb7e6a3/README.md)
· [Research time and reuse](f64c56c75e61dfc8f7d93c225814347c4bb7e6a3/efficiency.md)

Find the folder named by the **full source commit**. Keep the evidence commit separately.
For historical P6.1 use the [fixed scope](f919e7f61f1fae4f7d07147ffc618a57dd9202ae/claims.txt).
A newer tree can contain older records. Check the revision in each report. Historical analyses
describe their own dates. In a full clone after fetching both branches, with a separately
verified evidence commit in `EVIDENCE`, run in Bash

```bash
set -euo pipefail
snapshot=$(mktemp -d)
git archive "${EVIDENCE:?supply the full evidence commit}" | tar -xC "$snapshot"
(cd "$snapshot" && sha256sum --quiet -c SHA256SUMS)
```

## Historical snapshots

[Remote recovery and replay](pilot/recovery.md) · [P6.4 unit tangent transfer, a paired feasibility study on one machine](pilot/README.md)

At the P6.1 checkpoint the initial scope review had closed. Recovery,
replay and the decision to merge were still pending at that time.
Each snapshot describes its own source revision.

- [P6.2 checkpoint recovery, P6.3 replay and P6.4 problem](2173b9e75bf482a6f8d441514309a97cc5674baa/README.md) at `2173b9e75bf482a6f8d441514309a97cc5674baa` includes two mathematical continuations and independent reviews. Earlier certificates remain tied to their original revisions.
- [Joint D and E review and reassessment of the entire scope](f919e7f61f1fae4f7d07147ffc618a57dd9202ae/README.md) at [f919e7f](https://github.com/FilSid/LeanGeometry/commit/f919e7f61f1fae4f7d07147ffc618a57dd9202ae) includes [101 entries](f919e7f61f1fae4f7d07147ffc618a57dd9202ae/scope.tsv), [five additional attribution and reuse decisions](f919e7f61f1fae4f7d07147ffc618a57dd9202ae/extra.tsv), 26 main library certificates, Starter and [independent replay](f919e7f61f1fae4f7d07147ffc618a57dd9202ae/checks/replay.log).
- [Second joint review, historical comparisons and replay](70cde24f2620bbc169cbec83bab87d159147cfd9/README.md) at `70cde24f2620bbc169cbec83bab87d159147cfd9` retains the preceding records at their original revisions.
- [First joint review, counterexamples and replay instructions](f2d5ae9cb53fabfc375861db1970cb97fe18b293/README.md) at [f2d5ae9](https://github.com/FilSid/LeanGeometry/commit/f2d5ae9cb53fabfc375861db1970cb97fe18b293).
- [Six earlier certificates and Starter evidence](0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b/README.md) apply only to [0a5a969](https://github.com/FilSid/LeanGeometry/commit/0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b).
- [Separate research materials](research/README.md) include static-plane Brakke flow, migration of three upstream entry points and candidate-version patches. These experiments were outside the main library acceptance scope.

Use a repository or saved Git bundle containing this snapshot. The remote
`evidence/p6` branch contains historical evidence. To verify the local
follow-up, use the `evidence/audit-follow-up` ref from its bundle. Check
the evidence commit against an independent record before using its hash
as `EVIDENCE` above. For the historical full review, check the entry with
`git cat-file -e "$EVIDENCE":f919e7f61f1fae4f7d07147ffc618a57dd9202ae/README.md`.

Replay each check at its source commit with its matching lock. Digests check
file integrity. Branches can move. Keep the evidence commit and a separate
export. A protected long-term archive and recovery on a different machine
remain open. Historical materials retain their original
languages, timestamps, paths and author names. Inspect paths and inputs
before using historical scripts to reconstruct an experiment.

The project confirms Apache 2.0 for original contributions. See `LICENSE`
and `README.md` in the source tree. Upstream materials retain their own
licenses and credits.

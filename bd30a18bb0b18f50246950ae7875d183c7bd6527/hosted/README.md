# Hosted verification of LeanGeometry PR 27

[Pull request](https://github.com/FilSid/LeanGeometry/pull/27) · [Formal local acceptance](../formal/README.md) · [First deployment review](../formal/audit/rollout.md) · [Independent review of live results](independent.md)

GitHub recorded the maintainer merge on 2026-12-24 at 11:32:15 UTC. The proposed and integrated source trees match. The formal certificates remain bound to the reviewed head.

| Revision | Git object |
| --- | --- |
| Original main, first parent | `2b22c85444be823e052204b37bd1d9298de13c69` |
| Reviewed head, second parent | `bd30a18bb0b18f50246950ae7875d183c7bd6527` |
| [Test merge and parent check](merge) | `9060b41754101dec6e82cbc53d577b7d1feefb18` |
| [Actual merge](https://github.com/FilSid/LeanGeometry/commit/dd0a3ff9f3a15ac7e389c6ecf06b932ae013e105) | `dd0a3ff9f3a15ac7e389c6ecf06b932ae013e105` |
| Tree of the head and both merges | `b0ecbc1d9922c04fa1ab81e1050a1fd1523f315e` |

## First deployment

The [opening run](https://github.com/FilSid/LeanGeometry/actions/runs/51550793865) was cancelled when the PR description was updated with the evidence links. The [replacement run](https://github.com/FilSid/LeanGeometry/actions/runs/51551415729), attempt 1, passed planning, both build jobs and the [required check](https://github.com/FilSid/LeanGeometry/actions/runs/51551415729/job/159360718892). The [log excerpts](hosted.log) show the three projects, toolchain, audits, token permissions, bootstrap warning and artifact digest. GitHub ran the proposed checker because the base had none. We checked the code, scope and ordered parents independently. The [effective rules](rules.json) required a PR and `check` from GitHub Actions app 15368. The required number of approving GitHub reviews was zero. Review independence and mathematical correctness require separate evidence.

## Compare the evidence

The [verification record](verification.md) is the unmodified Markdown from [artifact 17758710792](https://github.com/FilSid/LeanGeometry/actions/runs/51551415729/artifacts/17758710792). Its SHA-256 is `423141d1644ac8def96832fa7b2d4421ce74fc2b5833b3226a88fee628e7363e`. The downloaded ZIP matched the upload log and GitHub digest `8c39ad8c24c817f13c94abdc62d78ad66f37fb06e3985207e9e86c323b00b20b`.

The [read-only collection](collection.log) from the open PR reproduced all 29 files byte for byte. For the 28 comment texts, use the [digest table](digests.tsv) with file paths relative to [the formal archive](../formal). Read as UTF-8, replace CRLF with LF, strip outer whitespace and encode as UTF-8. Each result matched the corresponding artifact file and live comment. The [pre-merge comparison](verified.log) and [post-merge checks](after.log) cover the 107 distinct targets, 28 references and unchanged PR text. The Starter digest refers to the raw [combined log](../formal/starter/starter.log). Comments can change without triggering CI. These records preserve the observations independently of artifact retention.

## Integration

The [main push](https://github.com/FilSid/LeanGeometry/actions/runs/51576098176) repeated the full three-project verification successfully. Pushes omit PR collection. The subsequent [PR 28](https://github.com/FilSid/LeanGeometry/pull/28) changed only README.md. The [push at 6230611](https://github.com/FilSid/LeanGeometry/actions/runs/51620464497) passed the documentation checks and skipped Lean as planned. No new mathematical certificate was issued for either merge.

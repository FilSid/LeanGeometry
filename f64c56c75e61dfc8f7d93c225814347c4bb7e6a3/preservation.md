# Recovering the P6 record from Git history

**The selected arguments, checkpoints and review files are recoverable.** This was a fresh-context, same-host static audit using only the three downloaded refs in `fromhub` and the supplied export `original`. I read the source instructions without using an earlier development tree or chat. I did not run Lean, repeat timed trials, authenticate historical authors or verify an independent host, external retention or CI. Merge status remains **NOT READY**.

## Where the research stands

Follow `refactor/architecture-and-workflow` at `f64c56c` through `roadmap/README.md`, `roadmap/gmt-and-mcf.md` and the GMT-stack index. The snapshot of `main` alone lacks the P6 entry. The design keeps static GMT usable independently, links smooth geometry through a comparison theorem and leaves PaperLib opt-in. The `research/` plane example and upgrade patches are separate experiments.

- For GMT-stack 14.6.2, the registered private tests `FixedTimeSlice.lean` and `SliceRectifiability.lean` retain the argument from the carrier checkpoint `5add7ee` through the ambient plane extension. Compact slices have Borel, countably rectifiable images of finite area at each time, endpoints included. Injectivity at that time gives a Borel plane field continuous on the image. Its graph still uses pushforward induced area. Next compare the Euclidean chart Jacobian with the Gram density to establish the embedded area formula. Sheet counting obstructs the general immersion shortcut. Unit blow-up, joint spacetime witnesses, curvature, transport and the full equality remain open.
- Both pilot solutions transfer an existing unit tangent from a Borel subset to its superset under a local finiteness assumption and omitted mass $o(r^m)$ in open balls, including m = 0. They live outside the library. Prove blow-up on chart pieces and compare the omitted area before inferring almost-everywhere existence. The half-plane edge defeats the pointwise cone converse. The half-weight whole plane tests integrality over time. These are different obstructions.
- Historical acceptance uses `2b22c85` → `f919e7f` with evidence `b69f52c`. The [static reader](preservation-replay.log) reproduced the archived audit and mapping across four revisions, including 44 overlapping certificates and two Starter reports. The last 26 certificates cover 106 claims. Starter has a separate report. Use the fixed claims list. Two early replay scripts derive scope from surviving reviews, allowing paired deletions to shrink coverage. The current source differs on 12 paths including a registered test, while the library, root import and four lock inputs match. Reissue at the final revision.

## Recovery checks and repairs

1. [All seven evidence trees](preservation-check.log) passed their own manifests, complete inventory and Git blob and executable checks. All 1,030 current files match the supplied export. Four fresh repositories containing only the baseline history each fetched one pilot bundle and passed strict full fsck. Arm A follows `f919e7f → 4117b9a → 5fc756f`. Arm B follows `f919e7f → 9e8ab83 → 6bf0370`. Changed paths, file bytes, exact proof prefixes and anonymous review inputs match. [Frozen fixture and three derived summaries](preservation-detail.log) reproduced. The four broken relative links among 407 scanned local Markdown destinations all belong to the frozen protocol excerpt. Link its original `2173b9e:roadmap/agent-workflow.md` from the surrounding guide. Preserve the hashed excerpt.
2. A depth-one checkout of `f64c56c` lacks the pilot prerequisite. A regular clone usually has `origin/evidence/p6`, with no local `refs/heads/evidence/p6`. Use a full clone, fetch both histories, verify separately recorded IDs and export by commit. The reader correctly rejects today's refs. The following replay uses historical refs in an empty copy. It needs Bash, GNU coreutils, Git, tar, jq and Python 3.11+.

```bash
set -euo pipefail
# R is the absolute path to a trusted full clone containing both histories.
cd "$(mktemp -d)"
m=2b22c85444be823e052204b37bd1d9298de13c69
h=2173b9e75bf482a6f8d441514309a97cc5674baa
a=6f00d7545ccb92cb8e6bdca5033fa4c3c9674d12
p=5f13d4957be2f9ca9d61eeef247a6edd44f224b4
git init -q recovered
git -C recovered fetch -q --no-tags "$R" \
  "$m:refs/remotes/origin/main" \
  "$h:refs/remotes/origin/refactor/architecture-and-workflow" \
  "$a:refs/remotes/origin/evidence/p6"
mkdir snapshot latest
git -C recovered archive "$a" | tar -xC snapshot
git -C "$R" archive "$p" | tar -xC latest
(cd latest && sha256sum --quiet -c SHA256SUMS)
cp -R latest/pilot/reader .
(cd reader && bash restore.sh)
```

3. The optional `f919e7f…/checks/recover.sh` fails after a detached checkout because it constructs `refs/heads/` from an empty branch name. In a disposable clone, `git switch -c replay-reviewed f919e7f61f1fae4f7d07147ffc618a57dd9202ae` succeeded through bundle, clone, fsck and lock checks. This comparison still requires prepared artifacts. For the pilot, use the root workspace preparation in `docs/paperlib-integration.md` and the narrow import in `pilot/README.md`. Historical harness paths are machine-specific. Even `pilot/harness/create` reads a local repository for author email.

## Long-term preservation

The 1,030 paths use 825 distinct Git blobs. Repeated placements account for 303,836 of 3,767,750 uncompressed bytes. Git stores identical blobs once. Keep original review copies and logs. Maintain one short locator by source, evidence commit, scope and first replay command. Preserve frozen records by reference and append corrections. Commit `5f13d49` updated four pilot narrative or derived files as well as the two root indexes.

A [scratch bundle with all three histories](preservation-archive.log) restored into an empty repository with strict fsck, matching refs, export, and historical migration bases. All seven evidence commits are unsigned. Keep exact IDs and a verified bundle digest independently, preserve an authorized off-site copy and retest it on another host before retiring the source branch. Keep permitted toolchain and upstream inputs with provenance. The earliest nested ZIP deliberately omits one GMT-stack chapter. Its hash and fetch route survive in `2173b9e…/logs/sources.sha256` and `pilot/reader/public.sh`. Future access to that chapter, dependencies and binaries remains a separate risk.

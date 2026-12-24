# Recovery and research cost at f64c56c

[Source](https://github.com/FilSid/LeanGeometry/tree/f64c56c75e61dfc8f7d93c225814347c4bb7e6a3)
and [pilot](https://github.com/FilSid/LeanGeometry/tree/5f13d4957be2f9ca9d61eeef247a6edd44f224b4/pilot)
after the [atomic push](push1) of two development commits and three evidence commits.
[Remote IDs](refs1) and [independent inventory](preservation-check.log) agree.
The observer used the remote histories, with a fresh context. All baseline statements in
[the observer's report](preservation.md) refer to this pre-integration snapshot.
It includes a tested historical replay procedure and explains the deliberate failures of
shallow and detached-ref lookups. The [original protocol with working links](https://github.com/FilSid/LeanGeometry/blob/2173b9e75bf482a6f8d441514309a97cc5674baa/roadmap/agent-workflow.md#p64-unit-tangent-transfer-trial)
matches the archived excerpt. See [the time analysis](efficiency.md) for the pilot and older varifold trial.

## Outstanding independent-machine test

The available cloud interface enumerated runnable saved configurations. It exposed controls
for the current instance and task attachments, with no remote task launcher or second running
machine. Local agents share a host. This follow-up used static retrieval and historical record
checks only. The earlier cold experiment remains [same-host evidence](../pilot/recovery.md).
An independent-machine continuation still needs the following test.

On a separate empty Linux host, use a coordinator with no cached workspace or Lean installation.
Use Git, Python 3.11+, Bash, jq, standard build tools and Elan. Obtain the expected IDs independently.
Stage the checkpoint in a repository containing only the baseline history. Keep the full archive,
the completed arms, the integration and the original chat inaccessible to the researcher.
Below `scratch` is a new absolute staging directory. Run in Bash.

```bash
set -euo pipefail
scratch=$(mktemp -d)
cd "$scratch"
git clone --no-checkout https://github.com/FilSid/LeanGeometry.git history
base=f919e7f61f1fae4f7d07147ffc618a57dd9202ae
ev=5f13d4957be2f9ca9d61eeef247a6edd44f224b4
git -C history fsck --full --strict
git -C history merge-base --is-ancestor "$base" origin/refactor/architecture-and-workflow
git -C history merge-base --is-ancestor "$ev" origin/evidence/p6
mkdir snapshot
git -C history archive "$ev" | tar -xC snapshot
(cd snapshot && sha256sum --quiet -c SHA256SUMS)
git init -q prefix
git -C prefix fetch --no-tags "$scratch/history" "$base"
b="$scratch/snapshot/pilot/record/16333b.bundle"
git -C prefix bundle verify "$b"
git -C prefix fetch --no-tags "$b" HEAD
test "$(git -C prefix rev-parse FETCH_HEAD)" = 4117b9a20031fcc58b996c2bee3ce5f7b40a9cab
git -C prefix switch -c resume FETCH_HEAD
test "$(git -C prefix rev-parse HEAD^)" = "$base"
git -C prefix fsck --full --strict
cp snapshot/pilot/harness/Target.lean Target.lean
echo '4337d1c53bafd17075085d616ff13280723e3ff8c8a2013268f67be1783fcb90  Target.lean' | sha256sum -c -
```

Give the new researcher only `prefix/`, `Target.lean`, the question and the common constraints.
A fresh account or separate worker should see no coordinator directories or shared caches.
Check `RESUME.md` and its pins first. On that worker, from `prefix/`, prepare the workspace
using the pinned CI steps. The former `bench` launcher is unnecessary.

```bash
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
c=$(mktemp -d)
export LEAN_NUM_THREADS=3 LAKE_CACHE_DIR="$c/lake" MATHLIB_CACHE_DIR="$c/mathlib"
elan toolchain install "$(cat lean-toolchain)"
test "$(lean --githash)" = "$(jq -er .project.lean_revision docs/upstreams.json)"
python3 scripts/check_dependency_lock.py
python3 scripts/prepare_paperlib_checkout.py
lake exe mathlib/cache --cache-from=master get
lake build --wfail +LeanGeometry.GMT.Rectifiable.TangentPlane
git diff --exit-code HEAD -- lean-toolchain lakefile.toml lake-manifest.json docs/upstreams.json Transfer.lean
paths=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$paths:."
lean -DautoImplicit=false -DwarningAsError=true -o Transfer.olean Transfer.lean
lean -DautoImplicit=false -DwarningAsError=true ../Target.lean
```

Record machine separation, upstream availability and setup failures, time to identify the gap,
prefix recheck and first new checked mathematical step. Require the prefix to be used, an actual
limit argument, a separate strict client and an independent review. Then compare with the archived
continuation. A replay of a known answer establishes restoration only. A blind continuation on this
now published problem cannot establish a fresh paired efficiency result. Use the historical reader
in [the report](preservation.md) on the coordinator and replay historical clients at their own
source commits after the blind step. Check the P6.1 claim list separately from the new theorem.
No private files or prior session services should be required. The commands above are instructions
for the pending test.

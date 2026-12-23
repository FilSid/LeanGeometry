set -euo pipefail
cd "$W/handoff"
scratch=$(mktemp -d)
git -C receive bundle verify "$PWD/checkpoint.bundle"
base=f919e7f61f1fae4f7d07147ffc618a57dd9202ae
commit=5add7ee93f56201e39d7fdb7827ec9896fe3961b
test "$(git -C receive rev-parse HEAD)" = "$commit"
git -C receive fsck --strict --full
test -z "$(git -C receive status --porcelain)"
grep -F "Base $base" receive/RESUME.md
sha256sum checkpoint.bundle receive/*.lean
if grep -F "Base 70cde24f2620bbc169cbec83bab87d159147cfd9" receive/RESUME.md; then exit 1; fi
echo 'Expected source f919e7f confirmed, stale 70cde24 rejected by base comparison'
head -c -120 checkpoint.bundle >"$scratch/cut.bundle"
if git -C receive bundle verify "$scratch/cut.bundle"; then echo 'Header / prerequisites still pass on truncated pack'; fi
if git clone -q "$scratch/cut.bundle" "$scratch/bad"; then exit 1; fi
echo 'Clone of truncated checkpoint rejected'
git clone -q -c advice.detachedHead=false checkpoint.bundle "$scratch/good"
git -C "$scratch/good" fsck --full --strict
cmp "$scratch/good/SliceRectifiability.lean" receive/SliceRectifiability.lean
echo 'Complete checkpoint cloned with identical prefix'

# LG4 first start on the published configuration

On 2026-12-26 a separate task inherited the published LG4 environment.
The source and latest published configuration both identified
`cecfgver_6b2f40dd14d881a3a64a674f0c62cf36`. The preparation ID printed by the
setup was `307597b4fa1d436895851fdb069a9143`. The checkout was clean on
`main` at `6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f`. This is the
README-only follow-up to the merge of PR 27.

The [original console output](lg4-first-start.log) records the first checks
before any edits or restoration. Both scripts exited zero. All 18 locked
packages were accounted for. Lean 4.36.0 accepted the prepared library and
test outputs with rebuilding forbidden. The combined import, strict hot build
and test passed. The file inventory of 21,565 compiled outputs and cache
archives retained its paths, sizes and modification times.

Run on the same published configuration before changing the checkout.

```bash
set -euo pipefail
cd /workspace
git -C LeanGeometry status -sb
git -C LeanGeometry rev-parse HEAD
echo 'b07aecdcbbd9cb6506205c2b0072d4689ae01d4c1e8eaa9606c4c9699ddbf837  setup-lean-geometry.py' | sha256sum -c -
echo 'e03ef8e512cc39ee6bf6c6d02d962e036239034fac302eab96c138d060003212  accept-lean-geometry.sh' | sha256sum -c -
python3 setup-lean-geometry.py --check
bash accept-lean-geometry.sh
```

This observation concerns the published image and its prepared root project.
It gives no independent producer diagnostics for Mathlib, no evidence about
a separate physical host and no result for a later checkout. An earlier
recovery simulation used a different setup. No LG4 configuration or
installation was changed in this check.

## Earlier preparation

The [preparation archive](preparation.tar.gz) was already present on the
host. It contains historical logs, checksums, the setup diff and a receipt.
These represent the image builder's earlier tests. After the first-start
check I also [verified](inventory.log) all five checksums from that archive,
including the compressed prebuilt package. No compiler binaries or build
cache are included in this evidence. The package is specific to this
prepared environment.

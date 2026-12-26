# Independent review of the first variation trial

**Pass for the scratch goal.** Before reading the trial, I compared `GMT/Varifold/{Basic,Surface,SurfaceVariation,FirstVariation}.lean` with `Compat/Grassmannian/Surface.lean` under `LeanGeometry`. For a finite-dimensional real inner product space E, the existing isometry sends an OpenGA two-plane to its projection. The required map in the opposite direction is T(x,P) = (x, range P), using `(surfacePlaneEquiv E).symm`. The trial uses this exact map.

- The surface integrand is tr(DX ∘ P), while the general integrand at T(x,P) is tr(P ∘ DX). `tangentialDivergence_surfacePlaneEquiv_symm` uses cyclicity of trace, with no assumption that the operators commute. The sign and normalization agree.
- With just a measurable structure on E, T is a measurable embedding. `weight_map_surfacePlaneEquiv_symm` preserves the first marginal. `firstVariation_map_surfacePlaneEquiv_symm` applies change of variables on the joint measure for arbitrary V and X. This equality uses Lean's totalized derivative and integral. It does not establish integrability for arbitrary fields.
- With the Borel structure, `isStationaryOn_univ_map_surfacePlaneEquiv_symm_iff` identifies abstract stationarity with **both** compact finiteness of V and surface stationarity. On the whole space both tests are precisely compactly supported C¹ fields. The general definition also requires compact finiteness of the weight. Compact sets project to compact sets, and compact spatial sets lift to compact sets because the plane factor is compact. These two facts justify both directions. No global finite mass or rectifiability hypothesis occurs.

The finiteness condition matters. For example, on the Euclidean plane take infinite mass at one position and plane. Lean's `integral_smul_measure` with scalar ∞ makes every totalized first variation zero, yet the spatial singleton has infinite weight. This is an informal check on the distinction. The trial treats stationarity on the whole space only.

The fresh client checks all four public types and derives the usual equivalence assuming compact finiteness. It runs `assert_no_sorry` and `#print axioms` on all four names. Both strict commands exited 0. The only dependencies reported were `propext`, `Classical.choice` and `Quot.sound`. This was a fresh scratch compilation against the current working tree’s existing library artifacts (Lean 4.36.0). It does not establish a clean project build or formal acceptance.

## Verification and time

Independent review on 2026-12-26 UTC, measured with `date -u`. Start 05:52:58, end 05:53:45, active elapsed 47 seconds including verification. Checks ran from 05:53:16 to 05:53:25. Trial compilation took 2.147 s and the client took 2.299 s. Both copies matched their sources byte for byte.

```bash
set -eu
cd /workspace/LeanGeometry
name=bridge
src=/workspace/scratch/$name-trial
d=/workspace/scratch/trial-review/$name
mkdir -p "$d"
cp "$src"/{Trial,Client}.lean "$d/"
date -u
lake env bash -euc '
d=$1
flags=(-j1 -DautoImplicit=false -DwarningAsError=true)
date -u
time lean "${flags[@]}" -R "$d" -o "$d/Trial.olean" "$d/Trial.lean"
date -u
time LEAN_PATH="$LEAN_PATH:$d" lean "${flags[@]}" "$d/Client.lean"
' _ "$d"
cmp "$src/Trial.lean" "$d/Trial.lean"
cmp "$src/Client.lean" "$d/Client.lean"
sha256sum "$d"/*.lean
date -u
```

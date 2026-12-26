# Independent review of the subset trial

**Pass for the scratch goal.** I first read `GMT/Rectifiable/Surface.lean` and `GMT/Rectifiable/SurfacePatches.lean` under `LeanGeometry`. The cone inequality is eventually required for all secants ending in the carrier. Restricting the endpoint set must preserve the same base point, plane and aperture. The library's everywhere-tangent theorem then needs a measurable good set. Its conclusion only requires countably many Lipschitz charts from subsets of ℝ × ℝ covering up to a Hausdorff two-null remainder.

- `HasStrongSurfaceTangent.mono` has exactly that pointwise direction for every finite-dimensional real inner product space. It requires neither base point membership nor measurability.
- `isCountablySurfaceRectifiable_subset_of_ae_strong_tangent` adds a Borel measurable space, `B ⊆ A`, measurability of B and existence of a plane at almost every point for Hausdorff two-measure restricted to A. The plane can vary with the point. A may be nonmeasurable. There is no hidden finiteness or measurable choice hypothesis.
- The proof encloses the bad points in measurable N with restricted measure zero. Consequently N ∩ A is Hausdorff two-null even when A is nonmeasurable. It applies the pointwise result on B ∖ N and correctly adds the missed part of B to the null remainder of those charts. The result makes no claim for approximate tangents, which also require positive lower density.

The client checks the two general types, the specialization B = A for measurable A, and both `assert_no_sorry` and `#print axioms` for each theorem. Both strict commands exited 0. The only dependencies reported were `propext`, `Classical.choice` and `Quot.sound`. This was a fresh scratch compilation against the current working tree’s existing library artifacts (Lean 4.36.0). It does not establish a clean project build or formal acceptance.

## Verification and time

Independent review on 2026-12-26 UTC, measured with `date -u`. Start 05:52:00, end 05:52:57, active elapsed 57 seconds including verification. Checks ran from 05:52:31 to 05:52:40. Trial compilation took 1.581 s and the client took 2.121 s. Both copies matched their sources byte for byte.

```bash
set -eu
cd /workspace/LeanGeometry
name=subset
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

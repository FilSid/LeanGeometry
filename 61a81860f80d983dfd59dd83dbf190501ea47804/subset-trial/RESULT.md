# Restricting strong surface tangents

Started 2026-12-26 05:49:17 UTC. The final client passed at 05:50:55 UTC, 98 seconds from the start including inspection, proofs and one correction from `MeasurableSet.sdiff` to `MeasurableSet.diff`.

In any finite-dimensional real inner-product space, `HasStrongSurfaceTangent.mono` restricts the secant bound from A to any subset B at the same point and plane. On the Borel space, `isCountablySurfaceRectifiable_subset_of_ae_strong_tangent` proves countable two-rectifiability of every measurable B ⊆ A given strong tangent planes almost everywhere for two-dimensional Hausdorff measure restricted to A. A itself need not be measurable.

The existing theorem in `SurfacePatches` needs tangents everywhere. Enclose the exceptional points in a measurable set N of restricted measure zero. Each point of B ∖ N retains a tangent by the first lemma. Apply the existing theorem there and reuse its charts on B. The additional missed points lie in N ∩ A, which has Hausdorff measure zero.

Both strict checks passed. The independent client checks both types, specializes to B = A, runs `assert_no_sorry` on both names and reports only `propext`, `Classical.choice` and `Quot.sound`. See `checks.log` for three successful invocations including scratch module compilation.

```bash
cd /workspace/LeanGeometry
p=/workspace/scratch/subset-trial
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$p/Trial.lean"
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true -R "$p" -o "$p/Trial.olean" "$p/Trial.lean"
lake env bash -c 'LEAN_PATH="/workspace/scratch/subset-trial:$LEAN_PATH" lean -j1 -DautoImplicit=false -DwarningAsError=true /workspace/scratch/subset-trial/Client.lean'
```

This scratch trial used the current checkout's cached modules with Lean 4.36.0. Both surface source files were untracked at inspection. No project rebuild, independent human review, formal acceptance or comparative speed benchmark was performed.

Report completed at 2026-12-26 05:51:18 UTC.

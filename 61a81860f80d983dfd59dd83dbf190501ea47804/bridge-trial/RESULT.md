# Surface first variation in plane coordinates

Scratch trial against LeanGeometry `6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f`, with Lean 4.36.0 and prebuilt imports. The relevant definitions are in `GMT/Varifold/SurfaceVariation`, `GMT/Varifold/FirstVariation` and `Compat/Grassmannian/Surface`. The existing PaperLib comparison concerns a different measure and trace convention. I found no equivalent bridge for the Ilmanen surface model.

For a finite-dimensional real inner product space, send each position and projection to the same position and the projection's range. The two traces differ by cyclic order, so tangential divergence agrees pointwise. The coordinate map is a measurable embedding. Change of variables gives equal first variations for every measure and field under Lean's totalized integral convention, without implying integrability. The spatial marginal is unchanged.

For Borel measures, stationarity on the whole space in the general model is equivalent to **both** surface stationarity and finiteness on compact sets. Indeed compact sets project to compact sets, and compact spatial sets lift to compact sets because the plane factor is compact. The two test classes then coincide.

This was a small compatibility problem. Most of the work was identifying the correct order of composition, the change-of-variables lemma and the additional finiteness clause. It used existing API and no new framework. Times include concurrent build load. This single trial cannot measure a speedup. No project files changed, and there was no root build or formal acceptance for this scratch result.

## Reproduction

Run from `/workspace/LeanGeometry` with the imports available.

```bash
S=/workspace/scratch/bridge-trial
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$S/Trial.lean"
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true -R "$S" -o "$S/Trial.olean" "$S/Trial.lean"
lake env bash -c 'export LEAN_PATH="/workspace/scratch/bridge-trial:$LEAN_PATH"; lean -j1 -DautoImplicit=false -DwarningAsError=true -R /workspace/scratch/bridge-trial /workspace/scratch/bridge-trial/Client.lean'
```

## Timing and checks

On 2026-12-26 UTC the trial started at 05:49:10. The strict source check passed at 05:50:57 and the separate client passed at 05:51:35. That is **145 seconds** through verification, including search, writing and retries. The successful commands took 6.939 s, 12.108 s and 7.350 s respectively. An earlier source run (13.249 s) flagged `letI` in a proof. An earlier client run (9.478 s) needed a named finiteness instance in the extra corollary. Both issues were corrected.

`Client.lean` imports the scratch module, checks all four public types and derives stationarity equivalence assuming finite mass on compacts. Each `assert_no_sorry` passed. Each `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`. The successful runs are recorded in `checks.log`. Compiled files are disposable, and all three commands above can be repeated.

Report completed at 05:51:47 UTC.

# Integration and elliptic equations for the KAWA lectures

This package uses the parent package's definitions of complex manifolds, closed real (1,1)-forms and flows. It connects the real metric to [DifferentialGeometry v1.0.0](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f). Both packages use the same Lean 4.36.0 toolchain and Mathlib commit. The additional dependencies here are pinned separately in [lake-manifest.json](lake-manifest.json). Each upstream repository distributes its own third-party source files and binary caches.

## Reproducing the checks

Run these commands in order from `papers/Tosatti-KAWA/QinBridge`. Since the parent package is imported by relative path, it is best to run the two Lake builds sequentially. The first build from source compiles many geometric analysis modules.

```sh
lake exe cache get
lake build --wfail
lake test --wfail
lake test
lake env python3 ../scripts/check.py --jobs 1
LEAN_NUM_THREADS=1 lake env lean -j1 -s65536 -DwarningAsError=true --run ../scripts/ReplayImports.lean --project-only LeanWorkspace.KAWA KAWANegative KawaQin
lake env python3 ../scripts/ExternalReplay/verify.py
```

Use `import KawaQin` for the [public entry point](KawaQin.lean). See the [full-type client calls](checks/), [axioms by declaration](../docs/qin-axioms.tsv) and [dependency edges](../docs/qin-edges.tsv). The file `inspect.txt` runs `assert_no_sorry`, `#print axioms` and a transitive axiom allowlist check for each declaration. The file `edges.txt` records direct dependencies within this package and on KAWA. [Local kernel replay](../scripts/ReplayImports.lean) checks declarations in both packages and traverses transitive axiom dependencies, including external ones. [External verification](../scripts/ExternalReplay/) replays imported Qin modules in segments, distinguishing direct replay from verification by recompiling source after a limit is exceeded. Both tools run independently of the proof library.

## Reading order

1. The [real model](../LeanWorkspace/KAWA/RealModel.lean), [Gram determinant](../LeanWorkspace/KAWA/RealGram.lean), [divergence](KawaQin/Divergence.lean) and [Stokes](KawaQin/Stokes.lean) modules establish the real and complex conventions and prove that the integral of the trace of an exact form vanishes.
2. The [gradient](KawaQin/Gradient.lean) and [scalar equation](KawaQin/Scalar.lean) modules give the factor of 2 between the real and complex Laplacians. Solutions of the scalar equation correspond exactly to potentials.
3. [Change of measure](KawaQin/VolumeRatio.lean) and [top powers](KawaQin/TopPower.lean) allow calculation of signed self-intersection numbers even for representatives that are not positive definite. [Big classes](KawaQin/Big.lean) gives the definition on the quotient space and a criterion for noncollapsing at finite terminal time.
4. [Volume variation](KawaQin/FlowVolume.lean) and [volume rigidity](KawaQin/VolumeRigidity.lean) use real Riemannian volume. [Equivalence of normalizations](KawaQin/VolumeNormalization.lean) proves that boundedness is equivalent under the top-power convention on p. 79 of the lectures.
5. The [negative class case](KawaQin/NegativeMass.lean) gives velocity decay and mass convergence. The [general mass result](KawaQin/GeneralMass.lean) also gives a limit identity without strict negativity of the class. See the [individual checks](../docs/MassAudit.md) for the hypotheses.

[Existence and uniqueness of potentials](KawaQin/Potential.lean) connects the scalar reduction above to the smooth Poisson theorem, covering dimension zero, the empty manifold and disconnected manifolds. See also the [concrete counterexamples](KawaQin/Disconnected.lean). [Representatives of constant trace on each component](KawaQin/ComponentTrace.lean) gives a cohomologous representative for any closed real (1,1)-form. The proof of [Proposition 6.4](KawaQin/CalabiYau.lean) uses neither the Khovanskii–Teissier inequality nor an unproved Hodge–Riemann lemma.

[Long-time volume growth](KawaQin/CanonicalGrowth.lean) and the [numerical dimension criterion](KawaQin/NumericalDimension.lean) supply the mixed intersection calculation in §6. The [smooth convergence criterion](KawaQin/FlowCompactness.lean) and [time rescaling](KawaQin/TimeSlab.lean) identify [positive-order interior estimates](KawaQin/Midpoint.lean) as a major gap in §5. See the [mathematical review](../docs/NewResults.md) for the scope of both results.

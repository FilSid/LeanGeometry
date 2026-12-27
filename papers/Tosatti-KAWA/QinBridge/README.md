# Integration and elliptic equations for the KAWA lectures

Import `LeanGeometry.KahlerRicciFlow.PotentialAndVolume` in the root project.
The [import guide](../../../docs/kawa-imports.md#qinbridge-imports) maps
each earlier entry to its current provider and lists supplemental imports.
The [real and complex comparisons](../../../LeanGeometry/Bridges/Kahler/)
connect the lecture definitions to [DifferentialGeometry](../../../docs/qin-integration.md).

The [registered tests](../../../test/LeanGeometryTests/Kahler/Integration/)
and [standalone client](../../../test/independent/KahlerIntegration.lean)
exercise the public results. From the repository root, build the library
and tests with `lake build --wfail @ @/LeanGeometryTests` and run
`lake env python3 -B scripts/check_kawa.py`. For kernel verification,
follow the [replay instructions](../../../scripts/kawa/README.md).

See the [historical QinBridge project](https://github.com/FilSid/LeanGeometry/tree/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge)
for the original sources, locks and tests. Its [axiom table](../docs/qin-axioms.tsv)
and [dependency edges](../docs/qin-edges.tsv) preserve the original audit.

## Reading order

1. The [real model](../../../LeanGeometry/Geometry/Complex/RealModel.lean), [Gram determinant](../../../LeanGeometry/Geometry/Kahler/RealGram.lean), [divergence](../../../LeanGeometry/Geometry/Riemannian/Divergence.lean) and [Stokes](../../../LeanGeometry/Geometry/Kahler/Stokes.lean) modules establish the real and complex conventions and prove that the integral of the trace of an exact form vanishes.
2. The [gradient](../../../LeanGeometry/Bridges/Kahler/Gradient.lean) and [scalar equation](../../../LeanGeometry/Bridges/Kahler/Poisson.lean) modules give the factor of 2 between the real and complex Laplacians. Solutions of the scalar equation correspond exactly to potentials.
3. [Change of measure](../../../LeanGeometry/Bridges/Kahler/VolumeRatio.lean) and [top powers](../../../LeanGeometry/Geometry/Kahler/TopPower.lean) with the [volume comparison](../../../LeanGeometry/Bridges/Kahler/TopPower.lean) allow calculation of signed self-intersection numbers even for representatives that are not positive definite. The [module on big classes](../../../LeanGeometry/Geometry/Kahler/NefAndBig.lean) defines the condition on the quotient space. The [noncollapsing criterion](../../../LeanGeometry/KahlerRicciFlow/NoncollapseCriterion.lean) applies at finite terminal time.
4. [Volume variation](../../../LeanGeometry/KahlerRicciFlow/FlowVolume.lean) and [volume rigidity](../../../LeanGeometry/Geometry/Kahler/VolumeRigidity.lean) use real Riemannian volume. [Equivalence of normalizations](../../../LeanGeometry/Bridges/Kahler/VolumeNormalization.lean) proves that boundedness is equivalent under the top-power convention on p. 79 of the lectures.
5. The [negative class case](../../../LeanGeometry/KahlerRicciFlow/NegativeMass.lean) gives velocity decay and mass convergence. The [general mass result](../../../LeanGeometry/KahlerRicciFlow/GeneralMass.lean) also gives a limit identity without strict negativity of the class. See the [individual checks](../docs/MassAudit.md) for the hypotheses.

The [proof of existence and uniqueness of potentials](../../../LeanGeometry/Geometry/Kahler/Potential.lean) connects the scalar reduction above to the smooth Poisson theorem, covering dimension zero, the empty manifold and disconnected manifolds. See also the [concrete counterexamples](../../../LeanGeometry/Geometry/Kahler/Disconnected.lean). The [construction of representatives of constant trace on each component](../../../LeanGeometry/Geometry/Kahler/ComponentTrace.lean) gives a cohomologous representative for any closed real (1,1)-form. The proof of [Proposition 6.4](../../../LeanGeometry/KahlerRicciFlow/CalabiYau.lean) uses neither the Khovanskii–Teissier inequality nor an unproved Hodge–Riemann lemma.

[Long-time volume growth](../../../LeanGeometry/KahlerRicciFlow/CanonicalGrowth.lean) and the [growth criterion](../../../LeanGeometry/KahlerRicciFlow/NumericalGrowth.lean) for [numerical dimension](../../../LeanGeometry/Geometry/Kahler/NumericalDimension.lean) supply the mixed intersection calculation in §6. The [smooth convergence criterion](../../../LeanGeometry/KahlerRicciFlow/FlowCompactness.lean) and [time rescaling](../../../LeanGeometry/KahlerRicciFlow/TimeSlab.lean) identify [positive-order interior estimates](../../../LeanGeometry/KahlerRicciFlow/Midpoint.lean) as a major gap in §5. See the [mathematical review](../docs/NewResults.md) for the scope of both results.

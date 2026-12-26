# Persistent regression coverage

For 27 of 103 historical local targets there is no direct fully qualified
`assert_no_sorry` on that exact name in registered sources. The corresponding
definitions and structures are exercised below. These are examples of
behavior, with limits. A theorem application cannot establish every part of
a definition. The full library audit and the 107 direct historical client
probes check axioms separately. File paths are relative to
`test/LeanGeometryTests/` in the source at `61a8186`.

| Target | Registered client | Distinguishing use |
| --- | --- | --- |
| `LeanGeometry.Compat.planeVarifold` | `PlaneVarifold.lean` L15–51 | Nonzero stationary integral plane with prescribed mass and real rescaling. |
| `LeanGeometry.Compat.toPaperLib` | `VarifoldVariation.lean` L101–117 | Preserve curvature and distinguish different planes over the same point. |
| `LeanGeometry.GMT.HasDensityAt` | `HalfPlaneTangent.lean` L13–18 | Half-density and cone containment at an edge do not imply a unit tangent. |
| `LeanGeometry.GMT.HasUnitTangentAt` | `HalfPlaneTangent.lean` L13–18 | Half-density and cone containment at an edge do not imply a unit tangent. |
| `LeanGeometry.GMT.halfPlane` | `HalfPlaneTangent.lean` L13–18 | Half-density and cone containment at an edge do not imply a unit tangent. |
| `LeanGeometry.GMT.HasFlatTangentAt` | `PlaneVarifold.lean` L22–51 | A positive rescaling changes the flat tangent and density by the same factor. |
| `LeanGeometry.GMT.Varifold.HasFirstVariationDecompositionOn` | `VarifoldVariation.lean` L80–93 | An absolutely continuous singular part must vanish, yielding the curvature identity. |
| `LeanGeometry.GMT.Varifold.HasMeanCurvatureOn` | `VarifoldVariation.lean` L80–93 | An absolutely continuous singular part must vanish, yielding the curvature identity. |
| `LeanGeometry.GMT.Varifold.HasLocallyBoundedFirstVariationOn` | `VarifoldVariation.lean` L26–72 | Unit-bounded cutoff fields with arbitrarily large derivative disprove a local bound at a positive-dimensional atom. |
| `LeanGeometry.GMT.Varifold.IsTestFieldOn` | `VarifoldVariation.lean` L26–72 | Unit-bounded cutoff fields with arbitrarily large derivative disprove a local bound at a positive-dimensional atom. |
| `LeanGeometry.GMT.Varifold.firstVariation` | `VarifoldVariation.lean` L26–72 | Unit-bounded cutoff fields with arbitrarily large derivative disprove a local bound at a positive-dimensional atom. |
| `LeanGeometry.GMT.Varifold.HasOrthogonalMeanCurvatureOn` | `VarifoldVariation.lean` L95–103 | Zero curvature for zero mass and transfer to the projection representation. |
| `LeanGeometry.GMT.Varifold.IsIntegralOn` | `BrakkeMultiplicity.lean` L19–89 | A positive plane weight is rectifiable, and precisely integer weights are integral regardless of representation. |
| `LeanGeometry.GMT.Varifold.IsRectifiableOn` | `BrakkeMultiplicity.lean` L19–89 | A positive plane weight is rectifiable, and precisely integer weights are integral regardless of representation. |
| `LeanGeometry.GMT.Varifold.RepresentsOn` | `BrakkeMultiplicity.lean` L19–89 | A positive plane weight is rectifiable, and precisely integer weights are integral regardless of representation. |
| `LeanGeometry.GMT.Varifold.IsOn` | `VarifoldVariation.lean` L76–78 | An admissible local test field has integrable tangential divergence. |
| `LeanGeometry.GMT.Varifold.tangentialDivergence` | `VarifoldVariation.lean` L76–78 | An admissible local test field has integrable tangential divergence. |
| `LeanGeometry.GMT.Varifold.IsStationaryOn` | `DensityCompat.lean` L22–32 | The stationary predicate agrees across models and gives mass-ratio monotonicity on interior balls. |
| `LeanGeometry.GMT.massRatio` | `DensityCompat.lean` L22–32 | The stationary predicate agrees across models and gives mass-ratio monotonicity on interior balls. |
| `LeanGeometry.GMT.Varifold.weight` | `VarifoldVariation.lean` L15–21 | All measurable spatial sets determine the projection measure. |
| `LeanGeometry.GMT.lowerDensity` | `DensityCompat.lean` L14–16 | Euclidean volume has both densities one. |
| `LeanGeometry.GMT.upperDensity` | `DensityCompat.lean` L14–16 | Euclidean volume has both densities one. |
| `LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn` | `LocalBrakke.lean` L38–50 | Allow a mass drop at the right endpoint and exclude creation from empty slices. |
| `LeanGeometry.MeanCurvatureFlow.Brakke.IsTestOn` | `LocalBrakke.lean` L22–36 | Local time-independent tests force nonincreasing endpoint integrals for zero curvature. |
| `LeanGeometry.MeanCurvatureFlow.Brakke.SatisfiesInequality` | `LocalBrakke.lean` L22–36 | Local time-independent tests force nonincreasing endpoint integrals for zero curvature. |
| `LeanGeometry.MeanCurvatureFlow.Brakke.WithCurvature` | `LocalBrakke.lean` L22–36 | Local time-independent tests force nonincreasing endpoint integrals for zero curvature. |
| `LeanGeometry.MeanCurvatureFlow.Brakke.integrand` | `LocalBrakke.lean` L15–20 | Affine probes distinguish the sign of transport, quadratic dissipation and time derivative. |

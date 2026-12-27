# Qin v1.0.0 integration

LeanGeometry uses Qin's metric, singular homology Euler characteristic, simple polygon triangulation and elliptic theory sources at `260d78bde1734eea2c25ed8b015c254d680f481f`. With a single Mathlib on Lean 4.36.0, `lake build --wfail` reads and compiles the necessary modules. Use `import LeanGeometry` for the public metric, connection and [version of Ilmanen Theorem 3](../papers/Ilmanen1995/README.md). [Metric](../LeanGeometry/Imports/Riemannian.lean) · [Connection](../LeanGeometry/Imports/Bundles.lean) · [Applications](../test/LeanGeometryTests/Root.lean)

## Metrics and connections

| Use | Official source | Module | Test |
| --- | --- | --- | --- |
| Squared length for an explicit smooth metric | `DifferentialGeometry/Geometry/Metric/Basic.lean` | `DifferentialGeometry.Geometry.Metric.Basic` | `Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g x v)` recovers the original quadratic form by squaring the square root, even at zero. |
| Covariant derivative on a trivial bundle | `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial` | `LeanGeometry.Imports.Bundles` imports TauCeti. | Evaluate by `CovariantDerivative.trivial_apply`. Retain Qin's regularity instance for C¹ manifolds over general fields. |

The metric result assumes a real normed model, a model with corners, a C∞ manifold and a smooth positive definite metric, in arbitrary dimension. The connection formula allows any nontrivially normed field, normed model and fiber, charted base, section and point. It uses Mathlib's total derivative. See the [upstream records](upstreams.json) and [knowledge map](knowledge-map.md) for the types, definitions and calls.

## Topology used in Ilmanen Theorem 3

The [package](../external/differential-geometry/lakefile.toml) maintains **1,502 Lean modules**. The initial 120 support the metric and topology. One provides the metric, 79 support Euler characteristic and 40 support polygon triangulation. The two direct Schoenflies entries below are included in the polygon closure. The simplex probe tests one module already in the Euler closure.

| Module | Use |
| --- | --- |
| `DifferentialGeometry.Topology.SimplicialComplex.GeometricEulerCharacteristic` | Relates the singular homology Euler characteristic of a geometric simplicial complex to a finite simplex count. [Material Euler calculation](../LeanGeometry/Ilmanen1995/MaterialSimplicialEuler.lean) |
| `DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonTriangulation` | Constructs a finite planar simplicial complex for the interior of a simple polygon. [Polygonal core](../LeanGeometry/Ilmanen1995/InscribedPolygonInsideComplex.lean) |
| `DifferentialGeometry.External.Schoenflies.PolygonalJordan` | Supplies `IsSeparating` and properties of the interior to identify the planar region after pushing inward. [Identifying the cut region](../LeanGeometry/Ilmanen1995/CutOpenCollarDiskRecognition.lean) |
| `DifferentialGeometry.External.Schoenflies.PrePolygonSep` | Supplies `PrePolygon` and planar separation tools for the material core. [Euler calculation for the core](../LeanGeometry/Ilmanen1995/PolygonCoreEuler.lean) |

The first two are roots of the supported closure. The last two come from the polygon closure and are also direct imports of the material mesh modules for Theorem 3.

The prefix mapping covers these client imports. It does not guarantee
the transitive API of the retired package. In the proof-only Euler
chain, `DifferentialGeometry.Homology.simplexStraightening` is now
private in [Universal](../external/differential-geometry/DifferentialGeometry/Topology/Homology/Subdivision/Universal.lean).
`DifferentialGeometry.Homology.smallChainHomologyIso` remains in
[QuasiIso](../external/differential-geometry/DifferentialGeometry/Topology/Homology/SmallChains/QuasiIso.lean)
outside the maintained closure. No local caller uses either helper.
The material Euler proof imports its dependency privately. Check
visibility at actual [library entries](public-interface.md) separately.

## Elliptic theory and integration

Nine direct imports reach 1,383 modules, sharing only
`DifferentialGeometry.Geometry.Metric.Basic` with the first 120.
The [real Poisson comparison](../LeanGeometry/Bridges/Kahler/Poisson.lean)
sets the right hand side to twice the complex trace. The
[potential proof](../LeanGeometry/Geometry/Kahler/Potential.lean)
uses the mean-zero solution in positive dimension on a connected
manifold. Restricting to components gives a global potential, with
one additive constant per component. The dimension-zero case uses
vanishing of two-forms.

See the [25 pairs of names](../external/differential-geometry/provenance/POISSON.md).
In particular, the Qin connection is now `CovariantDerivative.qinTrivial`.
The Qin section action and module have priority 900. When a Riemannian
bundle is in scope its norm takes priority over the model norm, whose
group and space instances have priority 70. Use the
[provider tests](../test/external/QinProviders.lean) in both orders.
The original topology clients and their import visibility are unchanged.

## Build and provenance

Lake reads the [local sources](../external/differential-geometry/UPSTREAM.md)
directly. No generation step is needed. Replace the former module prefix
`QinCompat.` with `DifferentialGeometry.` in the entries listed above.
Use `LeanGeometry.Imports.Bundles` for the connection. Avoid the umbrella
and keep connection providers distinct.
See the [changes](../external/differential-geometry/MODIFICATIONS.md),
[provider review](../external/differential-geometry/provenance/TAU_CETI_AUDIT.md)
and [previous adaptation and tests](https://github.com/FilSid/LeanGeometry/blob/461f6e950c93249e4cbe4a466df317e739947c34/docs/qin-integration.md).
The [former bridge](../papers/Tosatti-KAWA/QinBridge/README.md)
uses these same sources through the [main imports](kawa-imports.md#qinbridge-imports).
After the root build and tests, run the external audit and both relocated
client suites. For the original Git comparison and the two kernel replay
methods see [verification](../scripts/kawa/README.md).

```sh
python3 scripts/check_external.py --build
lake env python3 -B scripts/check_kawa.py
```

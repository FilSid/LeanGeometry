# Qin compatibility modules

LeanGeometry uses Qin's metric, singular homology Euler characteristic and simple polygon triangulation sources at `13c41a632efb8fbf93101c8a20f2a9214ab33240`. With a single Mathlib on Lean 4.36.0, `lake build --wfail` generates and compiles the necessary modules. Use `import LeanGeometry` for the public metric, connection and corrected Ilmanen Theorem 3. [Metric](../LeanGeometry/Imports/Riemannian.lean) · [Connection](../LeanGeometry/Imports/Bundles.lean) · [Applications](../test/LeanGeometryTests.lean)

## Metrics and connections

| Use | Official source | Generated module | Test |
| --- | --- | --- | --- |
| Squared length for an explicit smooth metric | `DifferentialGeometry/Geometry/Metric/Basic.lean` | `QinCompat.Geometry.Metric.Basic` | `Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g x v)` recovers the original quadratic form by squaring the square root, even at zero. |
| Covariant derivative on a trivial bundle | `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial` | No Qin leaf generated. `LeanGeometry.Imports.Bundles` imports TauCeti. | Evaluate by `CovariantDerivative.trivial_apply`. Retain Qin's regularity instance for C¹ manifolds over general fields. |

The metric result assumes a real normed model, a model with corners, a C∞ manifold and a smooth positive definite metric, in arbitrary dimension. The connection formula allows any nontrivially normed field, normed model and fiber, charted base, section and point. It uses Mathlib's total derivative. See the [upstream records](upstreams.json) and [knowledge map](knowledge-map.md) for the types, definitions and calls.

## Topology used in Ilmanen Theorem 3

The generated directory contains **119 Lean modules**. One provides the metric. The recursive Qin imports for Euler characteristic and polygon triangulation account for 118 modules, 78 under `QinCompat.Topology` and 40 under `QinCompat.External`. The root lock supplies their Mathlib imports. [Generator](../compat/qin/prepare.py) · [Lake roots and modules](../compat/qin/lakefile.lean)

| Generated module | Use |
| --- | --- |
| `QinCompat.Topology.SimplicialComplex.GeometricEulerCharacteristic` | Relates the singular homology Euler characteristic of a geometric simplicial complex to a finite simplex count. [Material Euler calculation](../LeanGeometry/Ilmanen1995/MaterialSimplicialEuler.lean) |
| `QinCompat.External.ClassificationOfSurfaces.PrePolygonTriangulation` | Constructs a finite planar simplicial complex for the interior of a simple polygon. [Polygonal core](../LeanGeometry/Ilmanen1995/InscribedPolygonInsideComplex.lean) |
| `QinCompat.External.Schoenflies.PolygonalJordan` | Supplies `IsSeparating` and properties of the interior to identify the planar region after pushing inward. [Identifying the cut region](../LeanGeometry/Ilmanen1995/CutOpenCollarDiskRecognition.lean) |
| `QinCompat.External.Schoenflies.PrePolygonSep` | Supplies `PrePolygon` and planar separation tools for the material core. [Euler calculation for the core](../LeanGeometry/Ilmanen1995/PolygonCoreEuler.lean) |

The first two are roots of the generated closure. The last two come from the polygon closure and are also direct imports of the material mesh modules for Theorem 3.

## Build and provenance

1. The root manifest pins the official Qin revision and the resolved Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The relative path dependency `QinCompat` travels with the LeanGeometry Git tree. [Root lock](../lake-manifest.json) · [Package configuration](../compat/qin/lakefile.lean)
2. Before compilation Lake runs `prepareQin`. The [generator](../compat/qin/prepare.py) checks HEAD, reads the metric leaf and the recursive closure of both topology roots from pinned Git objects and applies three committed patches in isolation. It converts the topology modules to `module`, redirects internal imports to `QinCompat` and adjusts visibility across modules. Each file records the original path, upstream commit and source of changes. Only changed files are replaced atomically in the build directory.
   - The [metric patch](../compat/qin/qin-13c41a6-module.patch) adjusts the header, import visibility and sections.
   - The [Euler patch](../compat/qin/qin-13c41a6-euler.patch) adapts to the pinned Mathlib. It uses `CategoryTheory.End.asHom` to view chain complex endomorphisms as composable morphisms and `End.mul_asHom` and `End.one_asHom` for powers. It also adjusts helper visibility and unfolding and supplies missing type reductions.
   - The [polygon patch](../compat/qin/qin-13c41a6-polygon.patch) removes two occurrences of `rfl` after `simp` had already closed the goal.
3. Output goes to `compat/qin/.lake/build/qin-src/`, leaving the official checkout clean. The distributed upstream license and notice match the pinned originals. [Apache-2.0](../compat/qin/LICENSE) · [NOTICE](../compat/qin/NOTICE)
4. New module names distinguish compilation units. Most declarations retain their Qin names. To avoid collisions with TauCeti, the [Euler patch](../compat/qin/qin-13c41a6-euler.patch) names two finite-index standard simplex instances `Convexity.StdSimplex.qinContractibleSpaceOfFinite` and `Convexity.StdSimplex.qinLocallyPathConnectedSpaceOfFinite`. Use these names to invoke Qin directly. Priority 900 allows inference with QinCompat alone and gives TauCeti precedence in joint imports. Contractibility still requires nonempty indices. Local path connectedness allows an empty index type. [Joint import test](../test/independent/PaperLibImports.lean)

Project checks cover this generated closure and its LeanGeometry consumers. See the [progress record](research-progress.md#proof-and-verification-scope) for the build, tests and axiom output through the root for Theorem 3.

## Official revisions

The root project pins [`13c41a6`](https://github.com/qinz1yang/differential-geometry/tree/13c41a632efb8fbf93101c8a20f2a9214ab33240) by commit. The independent [QinBridge project](../papers/Tosatti-KAWA/QinBridge/lakefile.toml) uses [`260d78b`](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f). The version below describes the root pin.

Both Lake package and library are named `DifferentialGeometry`, package version 0.1.5. It pins Lean `v4.35.0-rc3` and directly requires Mathlib `v4.35.0-rc3` (`c55e6e786f49471c72fbddbec5415808896aec1e`). The upstream manifest lists the SHAs of eight more packages brought in by Mathlib. The repository uses Apache-2.0 and includes third-party notices. [Lake configuration](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/lakefile.toml) · [Toolchain](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/lean-toolchain) · [Manifest](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/lake-manifest.json) · [LICENSE](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/LICENSE) · [NOTICE](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/NOTICE)

An independent check found 48 branches and 6 tags with 50 distinct tips visible that day. None pinned the final `v4.35.0`. Of 68,246 distinct `DifferentialGeometry*.lean` blobs across those trees, only 8 began with `module` after whitespace and ordinary comments, all under `External/RiemannMapping` or `External/TauCeti`. None provided the selected declarations. Intermediate historical commits were not exhaustively searched.

## Why the original sources needed adaptation on v4.35.0

From the LeanGeometry root, create a temporary directory and fetch Qin as a Lake Git dependency. Keep the nine original pins and change the project name to the probe name. A two-line client suffices to trigger the import check.

```sh
probe=$(mktemp -d)
git show dec193a9667f12b12db1bf480d620c8570bd59ee:lean-toolchain > "$probe/lean-toolchain"
git show dec193a9667f12b12db1bf480d620c8570bd59ee:lake-manifest.json > "$probe/lake-manifest.json"
cd "$probe"
python3 - <<'PY'
import json
from pathlib import Path
p = Path("lake-manifest.json")
manifest = json.loads(p.read_text())
manifest["name"] = "QinProbe"
p.write_text(json.dumps(manifest))
PY

cat > lakefile.toml <<'TOML'
name = "QinProbe"

[leanOptions]
autoImplicit = false

[[require]]
name = "DifferentialGeometry"
git = "https://github.com/qinz1yang/differential-geometry.git"
rev = "13c41a632efb8fbf93101c8a20f2a9214ab33240"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"

[[lean_lib]]
name = "QinProbe"
TOML
mkdir -p QinProbe
printf 'module\npublic import %s\n' DifferentialGeometry.Geometry.Metric.Basic > QinProbe/UseMetric.lean
printf 'module\npublic import %s\n' DifferentialGeometry.Geometry.Connection.Trivial > QinProbe/UseConnection.lean
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update DifferentialGeometry
lake exe cache get Mathlib.Geometry.Manifold.VectorBundle.Riemannian Mathlib.Geometry.Manifold.VectorBundle.Tangent Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic Mathlib.Geometry.Manifold.ContMDiffMFDeriv
lake build +QinProbe.UseMetric +QinProbe.UseConnection
```

On the first `lake update` in the integrated configuration, Lake may report `QinCompat: ignoring missing manifest`. The local package uses the root lock. An independent consumer starting in an empty directory resolved the same official pins. Ordinary builds and tests using the committed lock did not produce this message.

The original experiment used an independent matching Mathlib build cache and added actual applications at the expected types to both clients. Lake fetched Qin from its official Git URL. The targeted update resolved the original nine packages plus Qin. An earlier attempt without the baseline manifest tried to check out the rc3 transitive `plausible` revision and hit `error: Could not read c2a010650e60499f6fddc22f747d08e112d32563` in an incomplete temporary Git object store. The targeted update above resolved that setup error. Both unmodified Qin files compiled, each with two warnings about importing Mathlib modules from a legacy file. The subsequent build exited 1.

```text
error: QinProbe/UseMetric.lean:1:0: cannot import non-`module` DifferentialGeometry.Geometry.Metric.Basic from `module`
error: QinProbe/UseConnection.lean:1:0: cannot import non-`module` DifferentialGeometry.Geometry.Connection.Trivial from `module`
error: build failed
```

With the same compiler, Mathlib and unmodified Qin sources, removing `module` and replacing `public import` by `import` in the temporary clients made both applications, axiom printouts and `assert_no_sorry` pass. This isolated the failure to the Qin leaves' module mode. Legacy clients were controls only. The main library and tests require `module`. We did not build the entire library on native rc3. Switching would require regression checks and would still leave the two headers without `module`.

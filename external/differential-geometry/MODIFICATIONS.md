# DifferentialGeometry changes

Source [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry) at
`260d78bde1734eea2c25ed8b015c254d680f481f`, tag v1.0.0.

## 2026-12-26 · Original snapshot and attribution

The initial snapshot preserves all source bytes. The four relocated
configuration files prevent upstream build and ignore rules from
controlling the local package. The original toolchain already matches.
The [supplement](provenance/README.md) adds reproducible source checks,
hashes, historical attribution and missing licence copies for two
identified imports. These are local additions outside the Lean sources.
They do not modify any theorem. All 27,474 original blobs matched.
The public-source comparison covers 33 files and 14 earlier originals.
The internal baseline record of the original port remains unavailable.

The entry points remain inactive until the isolated package and active
clients pass. Revert later changes in reverse order before removing this
snapshot. Keep the independent QinBridge lock and its evidence separate.

## 2026-12-26 · Local package and seven source changes

Share the official Tau Ceti and Mathlib pins. Preserve the upstream
compiler and linter settings, including `maxSynthPendingDepth = 3`.
A five-root configuration failed at the missing transitive module
`Schoenflies.Realization`. List each supported module explicitly so
that Lake can build the entire dependency graph without the umbrella.

Relative to the generated 119-module closure, the new one adds
`Topology.Homology.Excision`, `Topology.Simplex.BallCoordinates`
and `Topology.SimplicialComplex.EdgeGraph`. It no longer requires
`Topology.Homology.SmallChains.QuasiIso` or
`Topology.SimplicialSet.UnionChains`. Metric, triangulation and Euler
closures count 1, 40 and 79 modules. The two direct Schoenflies
entries each lie inside the 40. Instance probes add no further files.

[Per-declaration comparison](provenance/TAU_CETI_AUDIT.md) records
the finite simplex fallbacks, six Tau Ceti adaptations and the reasons
for retaining three other files and two relocated implementations.
Those adaptations are outside the 120 supported modules. The archived
geodesic, variation and exponential-map chains have separate validation
limits. Original and adapted Git IDs are in [the map](SOURCE_MAP.json).
Restore the source and its mapping together on rollback.

## 2026-12-26 · Root cutover

All five source imports now use the upstream prefix, with unchanged
visibility. The root resolves this local package directly. The former
compatibility package and this release have byte-identical LICENSE and
NOTICE files. Retain the old revision credit in Bundles. The independent
QinBridge still uses its original Git dependency.

## 2026-12-27 · Integration of the Poisson dependencies

The nine additional direct imports used by QinBridge reach 1,383
modules. They share only `Geometry.Metric.Basic` with the previous
120. The support list and [Lake globs](lakefile.toml) specify
their exact union. Each glob is one literal module. The 120 roots that
replace the earlier adapter are unchanged. The broader set includes
five import-only De Giorgi entries. They have no local declaration to
certify as an adapter replacement. Build and inspect all 1,502 modules
in the external audit, including checks on those five empty tables. Keep the root lock, compiler options, original
snapshot and official Tau Ceti dependency unchanged.

The [Poisson comparison](provenance/POISSON.md) lists 25 conflicting
declarations. Keep both implementations. Give the Qin names a
`qin` prefix and update only their resolved uses (92 references
in the declaration and client files, 27 files total). The Qin
section action and module are fallbacks at priority 900 when
the official instances are present. In a 28th file,
`Geometry/TensorField/Defs`, assign priority 70 to the model
tangent normed group and space so that the Riemannian bundle
at priority 80 supplies the norm when available. No mathematical
statement or proof is removed. The [map](SOURCE_MAP.json) retains
both Git blob identities, including the support and provenance edits.

`Analysis.Calculus.Cutoff.Clamp.Smooth` publicly imports
`Batteries.Tactic.Alias`. The De Giorgi prelude
`External.DeGiorgi.Common` publicly imports `Batteries.Tactic.OpenPrivate`.
Keep both imports exactly as released. The external checker verifies
these two edges individually against the inherited Batteries revision
`b4b25a3886a16daacaf6615c2eea7170a6e8f458` in the root lock.

### Affine length under the model norm

In `Geometry/Geodesic/Reparametrization/Affine`, the length identity
`pathELength_comp_affineHomeo` deliberately omits the section's
Riemannian bundle. With the metric taking priority, elaborating
the statement first selected that bundle and Lean then refused
to omit it. Remove the unused section variable and its matching
`omit` item. Retain the omissions of finite dimension, nonzero
rank and manifold regularity. The two lengths use the original
model norm. The focused original and adapted prints with `pp.all`,
including proof and axiom list, matched byte for byte.

### Local geodesic radius

In `Geometry/Exponential/Intrinsic/Geodesic/Basic`, restore the
original priorities of the two tangent instances only for
`exists_maximalGeodesic_local_properties`. Its radius uses the
model norm on the tangent space. The type ascription to the model
alone does not force Lean to choose that norm. Keep the original
omission of the Riemannian bundle and the other omitted variables.
The two calls in the same file still use the original model bound.
The global priorities and the metric calculations are unchanged.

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

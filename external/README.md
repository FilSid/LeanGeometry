# External sources

The [source index](../docs/upstreams.json) separates original revisions
from Lake resolution. See [architecture](../docs/architecture.md#maintaining-upstream-source)
for review and support rules and [the roadmap](../roadmap/p7-upstreams.md#six-source-decisions)
for the fixed source choices. The root uses Lean 4.36.0 throughout.

## Distribution and support

Support covers OpenGA (seven client modules and three opt-in extensions),
Qin v1.0.0 (whole snapshot with selected entries), PaperLib (explicit
library and test closure), one equal-dimensional area formula module
and the ten-module tangent closure from GMT Foundations. The [elliptic replacements](../docs/elliptic-integration.md)
need no remaining upstream package. The roadmap records repository URLs,
full commits and module lists. A candidate is outside the root graph.
An adopted source has its own records below. Only imports deliberately
re-exported by the root form part of its default API.

## Checking and updating

1. Obtain a clean checkout of the exact commit in the source record.
   Inspect its licences, nested provenance, options and imports before
   copying. Commit pristine sources independently. Mark local edits.
2. In the index register the source, supported entries and closure,
   dependencies, checks and exit criteria. List local paths under
   `local`, relocated originals as destination-to-source pairs under
   `from` and explain every `removed` path of a snapshot. The source
   map gives each original Git blob and current blob in that order.
   A null original marks an addition. The map and the two local review
   documents are separate from the payload.
3. Reproduce the map with the command below. Add `--write` only when
   deliberately preparing a new mapping, then inspect every difference.
   Never import checkout hooks, invoke an upstream build script or
   automatically accept changed hashes in CI.

```sh
python3 scripts/check_external.py --origin "$slug" "$upstream"
python3 scripts/check_external.py --build
```

Run the root tests, independent clients and downstream probes with both
import orders. Check actual dependency and licence changes manually.
Update the dated modification record, source index and user table
together. Revert the switch and its lock as a unit before removing a
source that has consumers.

## OpenGA · adopted

[CloK-Lab/OpenGA](https://github.com/CloK-Lab/OpenGA) at
`91145620382c5e7d138ebaa77f921b316161b95d`. Lean 4.33.1 to 4.36.0,
[Apache-2.0](openga/LICENSE). All ten files are supported and checked
by the strict module and declaration audit plus root tests. The selected
Mathlib-only graph contains no nested sources or exceptions.
[Entries and reproduction](openga/UPSTREAM.md) ·
[Modifications](openga/MODIFICATIONS.md) · [Source map](openga/SOURCE_MAP.json)

## DifferentialGeometry · adopted

[Qin and contributors](https://github.com/qinz1yang/differential-geometry) v1.0.0 at
`260d78bde1734eea2c25ed8b015c254d680f481f`. Lean 4.36.0 throughout,
[Apache-2.0](differential-geometry/LICENSE), [NOTICE](differential-geometry/NOTICE).
All 27,130 Lean files are preserved. The root maintains
1,502 modules including the [Poisson closure](differential-geometry/provenance/POISSON.md).
The other 25,628 remain archived. Run the strict audit and repeat the
[provider checks](differential-geometry/provenance/TAU_CETI_AUDIT.md).
Verify the original tree with `--origin` and reproduce the
[nested checks and exceptions](differential-geometry/provenance/README.md).
The original guide flags missing provenance for two projects. The supplement
identifies public originals, records licence texts and explains the limits
of the reconstruction. Historical maps remain intact.
[Entries and reproduction](differential-geometry/UPSTREAM.md) ·
[Modifications](differential-geometry/MODIFICATIONS.md) ·
[Source map](differential-geometry/SOURCE_MAP.json)

## PaperLib · adopted

[Google DeepMind and contributors](https://github.com/google-deepmind/formal-papers)
at `91adefe6461210c45db016e24d90cbff62062886`. Lean 4.36.0 throughout,
[Apache-2.0](paperlib/LICENSE). Explicit imports only. The 15 library
modules and 33 additional test modules all receive strict builds, client
checks and declaration audits. No nested source or licence exception
in the selection. Review all nine direct imports before changing it.
[Entries and reproduction](paperlib/UPSTREAM.md) ·
[Modifications](paperlib/MODIFICATIONS.md) · [Source map](paperlib/SOURCE_MAP.json)

## RemovableSingularityLean · adopted

[De Rosa, Halavati, Wang and contributors](https://github.com/lwmath/RemovableSingularity)
at `707c171f82c819c1fdc1cf8373f3be1ea1e0fc83`. Lean 4.36.0 throughout,
[Apache-2.0](removable-singularity/LICENSE). One explicit import,
`RemovableSingularityLean.FiniteGenus.AreaFormula`, provides weighted
fiber counts for equal-dimensional maps and disjoint source charts.
The original Lean file depends only on Mathlib. No nested sources,
separate notices or exceptions occur in this selection. Run the
strict declaration audit and the square and Tau Ceti comparison tests.
[Entry and reproduction](removable-singularity/UPSTREAM.md) ·
[Modifications](removable-singularity/MODIFICATIONS.md) · [Source map](removable-singularity/SOURCE_MAP.json)

## GMT Foundations · adopted

[William M. Feldman](https://github.com/willmfeldman/gmt-foundations) at
`bc1a40b12ff43e48f27b9bdb966a2fd89e05be71`. Lean 4.36.0 throughout,
[Apache-2.0](gmt-foundations/LICENSE),
[third-party notices](gmt-foundations/THIRD_PARTY_NOTICES.md).
The explicit entry `GMTFoundations.GMT.ApproxTangent` and its nine
dependencies supply the codimension-one tangent argument. Run the
strict module and declaration audit and the local tangent tests. The
shared Tau Ceti supplies the Lipschitz image bound. No nested sources
or licence exceptions apply to these ten files.
[Entry and reproduction](gmt-foundations/UPSTREAM.md) ·
[Modifications](gmt-foundations/MODIFICATIONS.md) · [Source map](gmt-foundations/SOURCE_MAP.json)

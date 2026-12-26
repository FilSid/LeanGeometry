# External sources

The [source index](../docs/upstreams.json) separates original revisions
from Lake resolution. See [architecture](../docs/architecture.md#maintaining-upstream-source)
for review and support rules and [the roadmap](../roadmap/p7-upstreams.md#six-source-decisions)
for the fixed source choices. The root uses Lean 4.36.0 throughout.

## Distribution and support

The initial migration candidates are OpenGA (seven current modules and
three opt-in extensions), Qin v1.0.0 (whole snapshot, selected entries),
PaperLib (explicit library and test closure) and residual elliptic
results if exact substitutions fail. The roadmap records repository URLs,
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
[Apache-2.0](openga/LICENSE). All seven files are supported and checked
by the strict module and declaration audit plus root tests. The selected
Mathlib-only graph contains no nested sources or exceptions.
[Entries and reproduction](openga/UPSTREAM.md) ·
[Modifications](openga/MODIFICATIONS.md) · [Source map](openga/SOURCE_MAP.json)

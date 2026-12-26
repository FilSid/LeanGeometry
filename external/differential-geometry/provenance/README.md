# Additional provenance for DifferentialGeometry v1.0.0

This record supplements the [Qin release](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f)
and its [External guide](../DifferentialGeometry/External/README.md).
The original [LICENSE](../LICENSE), [NOTICE](../NOTICE), per-file attributions,
change notices, nested licence texts and historical source maps belong together.
Keep them with redistributions. Mark any further edited files prominently
and record those changes in the package modification log.

## Kurosh and Grushko sources

The original modification logs identify missing attribution records.
The following public Git sources supply the author lists, repository URLs
and Apache-2.0 licences. All three projects credit **Arthur Freitas Ramos,
David Barros Hulak and Ruy J. G. B. de Queiroz** in their respective
`formalization.yaml` files. Their licence texts are identical. None of
the three pinned trees contains a separate NOTICE.

| Public source | Coverage in Qin |
| --- | --- |
| [GraphCoveringTheory](https://github.com/Arthur742Ramos/GraphCoveringTheory/tree/c918a72c5170503c98fd66a0f3116b7bfcd1250c) | All 19 `GraphCoveringTheory/Kurosh*.lean` files cite this revision. [Licence from that commit](../DifferentialGeometry/External/LICENSE-GraphCoveringTheory) at the path cited by Qin. |
| [GrushkoNeumannTheorem](https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/tree/ef1f70db49792bb9bdb0c40eeec48168fca53393) | All 14 `GrushkoNeumannTheorem/MarshallHall/Grushko*.lean` files correspond to its `MarshallHall/` sources. Twelve headers cite the revision. [Licence](../DifferentialGeometry/External/GrushkoNeumannTheorem/LICENSE). |
| [MarshallHallTheorem](https://github.com/Arthur742Ramos/MarshallHallTheorem/tree/449124d5b5659f0c34b5fbb46ffb671eeac4e08e) | The wrapper's [provenance record](GrushkoNeumannTheorem-PROVENANCE.md) identifies this substantive source. Ten of its 14 originals are identical to their wrapper counterparts. Only comments differ in `GrushkoReductionChain`, `GrushkoRemove`, `GrushkoUnfold` and `GrushkoUnsafe`. The same licence copy covers both. |

The two Qin files without a commit in their header are `Grushko.lean` and
`GrushkoGeneral.lean`. Both pairs of public originals agree byte for byte.
The first port updates imports, module visibility, elaboration settings,
an abelianization name, a simplification and finiteness arguments. The
second updates imports, visibility and elaboration settings, removes
an unused assumption and weakens finiteness assumptions. Their common
source and licence are identifiable without selecting a unique intermediate
copy. Keep Qin's [Kurosh](../DifferentialGeometry/External/GraphCoveringTheory/MODIFICATIONS.md)
and [Grushko](../DifferentialGeometry/External/GrushkoNeumannTheorem/MODIFICATIONS.md)
change histories, including their original gap reports.

[SOURCES.json](SOURCES.json) pairs all 33 full Qin file hashes with the
public originals, including the 14 earlier Marshall Hall hashes. The order
of the declaration names detected by a lexical check agrees in every
pair. This comparison does not verify statement or proof equivalence.
It does not reconstruct Qin's unavailable internal
`docs/geometrization/BASELINE_PROVENANCE.json` or authenticate its internal
porting process. The hashes describe the original Qin snapshot. Record
subsequent local changes in the package source map.

### Reproduce the comparison

Run from this directory with Python 3.9+ and Git. Use an existing object
store with all four commits or populate a new one as below. The verifier
reads Git objects and the licence and provenance copies next to this file.
It does not run any upstream script or check out the sources. Omit
`--diffs` to skip writing review files.

```sh
set -eu
tmp=$(mktemp -d)
db="$tmp/objects.git"
git init --bare "$db"
git -C "$db" fetch --no-tags --depth=1 https://github.com/qinz1yang/differential-geometry.git 260d78bde1734eea2c25ed8b015c254d680f481f:refs/pins/qin
git -C "$db" fetch --no-tags --depth=1 https://github.com/Arthur742Ramos/GraphCoveringTheory.git c918a72c5170503c98fd66a0f3116b7bfcd1250c:refs/pins/graph
git -C "$db" fetch --no-tags --depth=1 https://github.com/Arthur742Ramos/GrushkoNeumannTheorem.git ef1f70db49792bb9bdb0c40eeec48168fca53393:refs/pins/wrapper
git -C "$db" fetch --no-tags --depth=1 https://github.com/Arthur742Ramos/MarshallHallTheorem.git 449124d5b5659f0c34b5fbb46ffb671eeac4e08e:refs/pins/hall
python3 verify.py "$db" --diffs "$tmp/diffs"
python3 nested.py "$db"
```

## Other nested records

The following entries have their own Apache-2.0 texts under
`DifferentialGeometry/External/`. Counts cover the Lean files in each
directory at Qin v1.0.0. Some native files elsewhere also contain adapted
material as documented in the corresponding records.

| Directory | Files | Upstream evidence to retain |
| --- | ---: | --- |
| CanonicalTopology | 162 | Ayush Khaitan and contributors, `canonical-topology/Poincare` at `4ca15d0de4c41f22bccc635a15178dfac88336bf` and `f457fa93fe0a417f8e4d0f6413cf63edb8699c1c`. Keep both archives, `SOURCE_MAP.json` and `CanonicalTopologyProvenance/`. The derivative homotopy adapts [plby/HopfProblem](https://github.com/plby/HopfProblem/blob/9ac8a456b526527837d7082ff775213ca8bc9809/Solution.lean#L62156-L62228). Its [original licence](LICENSE-HopfProblem) includes an SPDX line and uses different appendix placeholders from the preserved Apache text. |
| ClassificationOfSurfaces | 22 | [Ryan McCorvie and contributors](https://github.com/mccorvie/classification-of-surfaces/tree/e3c7230fe78d7b056a415d9ecae6f77887046b32), `VENDOR.md`, selection records, topology archive and [InvarianceOfDomain notices](../DifferentialGeometry/External/ClassificationOfSurfaces/provenance/InvarianceOfDomain.md). They credit [Kai Lam](https://github.com/leanprover-community/mathlib4/commit/230d75acb32d80e7d7c4f4cd028b139f3dc28be7) and [Steven Sivek](https://github.com/stevensivek/TopologicalManifolds/blob/05f80330d5a41b05376ae90eb8aa32c0166721db/TopologicalManifolds/InvarianceOfDomain.lean#L1-L5). Sivek's file header explicitly grants Apache-2.0, although no root LICENSE was found at that pin. |
| DeGiorgi | 95 | [Scott Armstrong and Julia Kempe](https://github.com/scottnarmstrong/DeGiorgi/tree/4c1b3077d3782b24065184df4ba59501b2e56fc7), `CITATION.cff`, README, copyright in the licence appendix and modification history. |
| RiemannMapping | 4 | [Yury Kudryashov](https://github.com/urkud/mathlib4/tree/d43061d911b1aeae0788591da437a3b115098962), `UPSTREAM.json`, `SNAPSHOTS.json`, three source snapshots, the licence and extremal and Hurwitz records. |
| Schoenflies | 131 | [Álvaro Begué](https://github.com/alonamaloh/schoenflies-lean/tree/05a43d29cde026618777db3d4e4316204ccca237), upstream README, formalization metadata, arc archive and [planar arc adaptations](../DifferentialGeometry/External/Schoenflies/provenance/PlanarArcNeighborhood.md). |
| TauCeti | 9 | Joseph Tooby-Smith and Tau Ceti contributors. Keep `SOURCE_MAP.json`, declaration records and the [earlier selection](https://github.com/TauCetiProject/TauCeti/tree/3358033ba2fd35f321356dceaf2372a0fd6c0bfd). [Eight source blob IDs](TauCeti-680bd1855971.json) supplement the [second pin](https://github.com/TauCetiProject/TauCeti/tree/680bd1855971ac82971b9d18f2f85914d62270de). Two files from that set, `Flow.lean` and `SmoothDependence.lean`, moved outside External to `DifferentialGeometry/Geometry/Manifold/IntegralCurve/`. |

The five archived source bundles are historical evidence. The nested
check reads them in memory and verifies archive and mapped source hashes,
the earlier and later CanonicalTopology records and the RiemannMapping
snapshot hashes. Historical output hashes differ from v1.0.0 for 162 of
162 CanonicalTopology entries, both ClassificationOfSurfaces entries,
the Schoenflies arc entry and seven of eleven TauCeti entries. Those
maps describe earlier stages. Keep them intact and use Qin's pinned Git
tree for the current import. The additional TauCeti blob IDs are public
GitHub file metadata and can be checked with `git rev-parse COMMIT:PATH`
in the TauCeti repository. The nested check alone does not compare
against that separate repository.

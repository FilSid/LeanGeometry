# PaperLib source and support

Google DeepMind and the PaperLib contributors publish [Formal Papers](https://github.com/google-deepmind/formal-papers).
This selection comes from commit
[`91adefe6461210c45db016e24d90cbff62062886`](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886)
under [Apache-2.0](LICENSE). The [original README](README.md) describes
the full project, including tools, external references and research
limitations. Use the LeanGeometry commands below for this selection.
The selected subtree has no separate licence, NOTICE or nested source
distribution. File headers and contributor credits are intact.

## Selection

LeanGeometry uses explicit imports under `PaperLib.*`. Its root entry
does not load PaperLib. [The source index](../../docs/upstreams.json)
lists every maintained module and the nine direct inputs. Both upstream
and local builds use Lean 4.36.0. The package keeps its original name
`FormalPapers`, library name `PaperLib` and Lean compiler options.
The maintained closure includes proof-only imports.

| Entry below `PaperLib.` | Closure size | Outside the 15 library modules |
| --- | ---: | ---: |
| `Geometry.BrakkeFlow.IntegralBrakkeFlow` | 13 | 0 |
| `Geometry.GeometricFlow.MeanCurvatureFlows` | 30 | 27 |
| `Geometry.GeometricFlowsMinMax.VarifoldMonotonicity` | 6 | 0 |
| `Geometry.MinimalSurface.SubmanifoldMeanCurvature` | 2 | 0 |
| `Geometry.Riemannian.SecondFundamentalForm` | 2 | 1 |
| `Geometry.Riemannian.SubmanifoldVariation.FirstVariation` | 8 | 6 |
| `MeasureTheory.Geometric.ProjectionGrassmannian` | 1 | 0 |
| `MeasureTheory.Geometric.Varifold` | 4 | 0 |
| `MeasureTheory.Geometric.VarifoldExcess` | 5 | 0 |

Rows overlap. The union consists of 15 modules for the library and 33
additional modules for tests. Keep all 48 under continuous verification.
Other upstream modules, the empty `PaperLib.lean` root, research papers,
annotation files, downloaders, lint drivers and cache tools are outside
the selection. [The modification record](MODIFICATIONS.md) explains
the local package recipe and tests.

## Verification and updates

From the LeanGeometry root, set `origin` to a separate Git checkout of
the fixed upstream revision. Verify the [blob map](SOURCE_MAP.json)
against the checkout, then check every maintained target and client.

```sh
python3 scripts/check_external.py --origin paperlib "$origin"
python3 scripts/check_external.py --build
lake build --wfail @ @/LeanGeometryTests
lake env lean -DwarningAsError=true test/independent/PaperLibImports.lean
```

For a proposed revision, repeat the [P7.4a comparison](../../roadmap/p7-upstreams.md#p74a-paperlib)
using Lean's parsed imports for library modules, tests, independent
clients, acceptance scripts and examples. Starting with each direct
PaperLib import, read the corresponding path from the selected Git
revision and parse all imports until no module remains to visit. Recheck
licences and declared dependencies before extending the closure. For
each selected file use `git -C "$origin" show "$revision:$path"` to
recover the original bytes. Keep source updates separate from package
adjustments. Update the common index, review records and root dependency
lock. Regenerate the map using the verified Git checkout and the explicit
`--write` option. Review the diff before running strict builds, axiom
audits, interface comparisons and tests in both import orders.

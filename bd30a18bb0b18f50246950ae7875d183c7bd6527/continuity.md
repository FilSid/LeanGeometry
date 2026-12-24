# Resuming mathematical work from the public branch

I used a fresh, shallow, single-branch clone of `FilSid/LeanGeometry` at `2eec32e617d0ad7977b848c3fe5435e3ebd61aef` in `/tmp/continuity-lean`. I followed `AGENTS.md`, the geometry-research skill, topic roadmaps, paper indexes and Lean sources. I used no earlier checkout, proof artifacts or prior notes. The checkout remained clean. These are source observations and offline planning checks. I did not compile Lean, replay evidence, verify external editions or publish anything.

## Findings

**Smooth MCF to Brakke.** `test/LeanGeometryTests/{FixedTimeSlice,SliceRectifiability}.lean` supply private experiments. The immersion hypothesis works at both endpoints. Injectivity gives a Borel plane field on space. The weight is still pushforward area, which counts sheets. The next step is to identify that weight with normalized Hausdorff area on an embedded image. Link M1 to `Huisken1990/InducedMeasure.lean:118` for restriction to a chart and to `Ilmanen1995/ImmersedChartAreaFormula.lean:250` and `EmbeddedPartArea.lean` for two-dimensional models. In arbitrary dimension reconcile the sup norm on coordinates with Euclidean volume and the Gram Jacobian. Unit tangents remain separate.

Use `GMT/MeanCurvatureFlow/GeneralGaussianMonotonicity.lean:41,95,145,163` for a worked combination of partition, closed variation, transport and gluing. General time-dependent tests, normal first variation without boundary, compact-interval bounds and equality remain open. `MeanCurvatureFlow/Brakke/Basic.lean` requires a single jointly Borel curvature field, weakly measurable weights and almost-everywhere integral slices. It does not require a jointly measurable family of plane fields. The general first variation decomposition need not block the smooth proof.

**GMT.** `TransferClient.ae_transfer_on_piece` is a private test conditional on an existing unit tangent. The half-plane edge passes the cone test with density ½. Crossing lines show why adding area of order r can destroy unit blow-up. A useful small target is to reverse the enlargement argument for a regular graph restricted to a Borel density piece. The private norm estimate in `GMT/Rectifiable/TangentTransfer.lean` controls either direction. In the forward direction, local finiteness of the larger set also follows from the smaller set's unit tangent and an omitted-area quotient eventually below one. This is a proposed argument. Existence on pieces, countable assembly, Borel representatives and a measurable plane field still need work.

**Ilmanen.** Follow phase 1 in `roadmap/README.md` before reopening paper proofs. Extract the chart chain rule and vector variation, surface varifolds, first variation, stationarity, rectifiability, projection patches and cutoff estimate. Preserve names, private callers and old imports, test the new imports independently and run the prescribed audits. Later phases can proceed alongside research. Theorem 3 keeps 0 < ε ≤ 1. The flat disk at R = 2, ε = 13 refutes the unrestricted range. Theorems 1, 2 and 4 remain incomplete.

R62 shares one subsequence across labels within each ball. `HasLocalUnitComponents.marked_area` retains marks. Each weak equation only holds inside its ball. `DenseShrinkerGraphs.lean:45` requires global hypotheses, including marked tangent classification. Localize the graph step for each sheet, then try `HasWeakShrinkerGraphAt.smooth`. Crossings defeat a single graph of the whole support. Coincident sheets still count separately. Common choices across balls and global assembly remain open.

## Offline checks

```sh
python3 -B -m unittest scripts.test_check_contribution -v
python3 -B scripts/check_contribution.py --plan LeanGeometry/GMT/Rectifiable/TangentTransfer.lean test/LeanGeometryTests/TangentTransfer.lean test/LeanGeometryTests.lean papers/GMT-stack/README.md --expect LeanGeometry.GMT.ae_transfer_on_piece
python3 -B scripts/check_contribution.py --plan examples/starter/GeometryStarter.lean
python3 -B scripts/check_contribution.py --plan test/LeanGeometryTests/GaussianOrder.lean test/LeanGeometryTests.lean
```

Eight tests passed. The proposed promotion requires main-library evidence. The Starter edit requires a separate package report and log. Ordinary tests alone trigger CI by path. Keep the first Gaussian exercise in a scratch file for focused checks. The planner also accepted a nonexistent syntactically valid name, as expected for a preview. Label that limit near its output.

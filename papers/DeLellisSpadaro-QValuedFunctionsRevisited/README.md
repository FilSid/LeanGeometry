# De Lellis–Spadaro: Q-valued functions revisited

Partial formalization of [arXiv:0803.0060v4](https://arxiv.org/abs/0803.0060v4),
contributed by Yijie Miao in [PR #6](https://github.com/FilSid/LeanGeometry/pull/6).
The original standalone Lean 4.36.0 package remains available at
[its original commit](https://github.com/FilSid/LeanGeometry/tree/15e1086160807bea3b1d7f7a892d574411b3942e/papers/DeLellisSpadaro-QValuedFunctionsRevisited).

The maintained implementation is now [LeanGeometry/GMT/QValued](../../LeanGeometry/GMT/QValued).
It uses the root Lean and Mathlib pins. Run `lake build --wfail` and
`lake test --wfail` from the repository root. Use either `import LeanGeometry`
or `import LeanGeometry.GMT.QValued`. The public declarations use
the `LeanGeometry.QValued` namespace. The original source is retained in
Git history; this directory now holds only the paper index.

Use `Matching`, `MatchingTopology`, and `Sobolev` directly for reusable
infrastructure; the DLS statement modules depend on these definitions rather
than defining a separate copy. `matchingMetric` remains opt-in so importing
the main library does not install a global metric on all `Sym E Q`.

## Source map

Source: Camillo De Lellis and Emanuele Nunzio Spadaro, *Q-valued functions
revisited*, arXiv v4. Names below are in `LeanGeometry.QValued`.

| Source | Declaration | What it says |
| --- | --- | --- |
| Def. 0.2 | [matchingDist](../../LeanGeometry/GMT/QValued/Matching.lean) | Minimum Euclidean product cost over all relabelings, on finite multisets with multiplicity. |
| Prop. 0.4 | [measurable_selection](../../LeanGeometry/GMT/QValued/DLSDecomposition.lean) | A Borel-measurable unordered map has a measurable enumeration, including repetitions. |
| Prop. 1.2 | [dls_interval_sobolev_selection, dls_interval_least_derivative](../../LeanGeometry/GMT/QValued/DLSIntervalSobolev.lean) | A continuous representative on the closed interval and Sobolev selections from weak scalar distance tests on that interval, including the endpoint exponents. |
| Prop. 1.6 | [lipschitz_decomposition](../../LeanGeometry/GMT/QValued/DLSLipschitz.lean) | Splits configurations with the original quantitative separation into disjoint smaller families with the same Lipschitz bound. |
| Prop. 1.12 | [HasQFDerivAt.comp, map, map_iff, symmetric_comp](../../LeanGeometry/GMT/QValued/DLSChainRule.lean) | Chain rules; part (ii) requires compatibility of the resulting slopes at collided image values. The unqualified part (ii) has a formal counterexample. |
| Thm. 1.13 | [ae_hasQFDerivAt_of_lipschitzOnWith](../../LeanGeometry/GMT/QValued/DLSRademacher.lean) | Strong affine approximation a.e., including equal derivative at coincident sheets. |
| Thm. 2.1 | [almgren_embedding_and_retraction](../../LeanGeometry/GMT/QValued/DLSGlobalRetraction.lean) | Injective 1-Lipschitz embedding, Lipschitz inverse on its image, and global Lipschitz retraction onto the image. |
| Cor. 2.2 | [white_bilipschitz_embedding](../../LeanGeometry/GMT/QValued/DLSWhiteEmbedding.lean) | The distance from each configuration to a sufficiently close one is preserved exactly; the conic variant is also present. |
| Lem. 2.3 | [exists_finset_directions](../../LeanGeometry/GMT/QValued/AlmgrenDirections.lean) | Finite family of directions with a common positive projection bound for each finite test family. |
| Lem. 3.8 | [dls_lemma_3_8](../../LeanGeometry/GMT/QValued/HirschDLSSeparation.lean) | Separation estimate with the published constant and the DLS convention for collapsed support. |

The strict-distance diagonal counterexample in
[HirschSeparation](../../LeanGeometry/GMT/QValued/HirschSeparation.lean) is
recorded for Hirsch B.5 and diagnoses the analogous issue in DLS Lemma 3.7.
It is **not** a proof of a corrected local retraction theorem. General
Dir-minimizer existence, interior Hölder regularity, singular-set dimension
estimates and the planar classification (Prop. 5.1) are not claimed here.

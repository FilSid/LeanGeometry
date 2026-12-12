# De Lellis–Spadaro: Q-valued functions revisited

The partial formalization of [arXiv:0803.0060v4](https://arxiv.org/abs/0803.0060v4)
began with Yijie Miao’s [PR #6](https://github.com/FilSid/LeanGeometry/pull/6).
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
| Def. 0.10, Thm. 0.11 (first assertion) | [IsDLSRegularAt, dlsSingularSet, dls_singularSet_relatively_closed](../../LeanGeometry/GMT/QValued/DLSRegularity.lean) | Analytic sheets with a.e. reconstruction. The singular set is invariant under a.e. equality and relatively closed. |
| Prop. 1.2 | [dls_interval_sobolev_selection, dls_interval_least_derivative](../../LeanGeometry/GMT/QValued/DLSIntervalSobolev.lean) | A continuous representative on the closed interval and Sobolev selections from weak scalar distance tests on that interval, including the endpoint exponents. |
| Prop. 1.6 | [lipschitz_decomposition](../../LeanGeometry/GMT/QValued/DLSLipschitz.lean) | Splits configurations with the original quantitative separation into disjoint smaller families with the same Lipschitz bound. |
| Thm. 1.7, (1.8) | [matching_bounded_lipschitz_extension, matching_line_lipschitz_extension](../../LeanGeometry/GMT/QValued/DLSBoundedExtension.lean) | For nonempty data, one extension preserves every collapsed-ball radius. On the real line it preserves the Lipschitz constant. The general estimate still depends on the target dimension. |
| Prop. 1.12 | [HasQFDerivAt.comp, map, map_iff, symmetric_comp](../../LeanGeometry/GMT/QValued/DLSChainRule.lean) | Chain rules; part (ii) requires compatibility of the resulting slopes at collided image values. The unqualified part (ii) has a formal counterexample. |
| Thm. 1.13 | [ae_hasQFDerivAt_of_lipschitzOnWith](../../LeanGeometry/GMT/QValued/DLSRademacher.lean) | Strong affine approximation a.e., including equal derivative at coincident sheets. |
| Thm. 2.1 | [almgren_embedding_and_retraction](../../LeanGeometry/GMT/QValued/DLSGlobalRetraction.lean) | Injective 1-Lipschitz embedding, Lipschitz inverse on its image, and global Lipschitz retraction onto the image. |
| Cor. 2.2 | [white_bilipschitz_embedding](../../LeanGeometry/GMT/QValued/DLSWhiteEmbedding.lean) | The distance from each configuration to a sufficiently close one is preserved exactly; the conic variant is also present. |
| Lem. 2.3 | [exists_finset_directions](../../LeanGeometry/GMT/QValued/AlmgrenDirections.lean) | Finite family of directions with a common positive projection bound for each finite test family. |
| Prop. 3.6 (metric steps) | [dls_decomposition_radius_eighth](../../LeanGeometry/GMT/QValued/DLSDecompositionRadius.lean), [dls_small_ball_splitting, dls_decomposition_maps](../../LeanGeometry/GMT/QValued/DLSBallSplitting.lean) | For noncollapsed centers the original coefficient gives a strict margin 8r < s(S). Inside a separated ball the matching distances add in squares. |
| Lem. 3.7 and erratum §2.1 | [dls_lemma_3_7_corrected, dls_erratum_formula, dls_lemma_3_7_uniform_of_separation](../../LeanGeometry/GMT/QValued/HirschRetraction.lean) | Two counterexamples, a corrected strict inequality for distinct inputs, and a uniform contraction outside every enlarged ball. |
| Lem. 3.8 | [dls_lemma_3_8](../../LeanGeometry/GMT/QValued/HirschDLSSeparation.lean) | Separation estimate with the published constant and the DLS convention for collapsed support. |
| Prop. 3.22, (3.55) | [dls_sigma_lowerSemicontinuousOn, dls_full_multiplicity_isClosed](../../LeanGeometry/GMT/QValued/DLSSupport.lean) | For a continuous map the support count is lower semicontinuous and the full-multiplicity locus is relatively closed. |

## Dirichlet problem on a bounded real interval

The following results hold for arbitrary multiplicity and finite-dimensional real
inner product targets, with the stated multiplicity restrictions. The source
is a single interval with `a < b`. The domain of the weak derivatives is its
interior. Integration over the closed interval gives the same energy.

| Source in arXiv v4 | Lean entry points | Verified conclusion |
| --- | --- | --- |
| Defs. 0.5–0.7, Thm. 0.8, pp. 3–4 | [HasIntervalTrace, isIntervalDirMinimizing_iff_trace_comparison, dls_interval_dirichlet_of_sobolev](../../LeanGeometry/GMT/QValued/DLSIntervalTrace.lean) | All scalar distance probes determine one trace. Arbitrary Sobolev data admit a minimizer. The comparison includes discontinuous representatives. |
| Thms. 0.8–0.9, p. 4 | [dls_interval_minimizing_iff, IsIntervalDirMinimizing.energy](../../LeanGeometry/GMT/QValued/DLSIntervalMinimizer.lean) | Minimizers are exactly constant-speed geodesics. With endpoint distance d, their Lipschitz constant is d/(b−a) and their energy is d²/(b−a). |
| Props. 3.5–3.6, pp. 36–37 | [dls_interval_maximum, dls_interval_decomposition](../../LeanGeometry/GMT/QValued/DLSIntervalSplitting.lean) | The maximum principle holds for 4r < s(T). The decomposition uses α(Q) = $24^{-3^Q}/8$ and Q ≥ 2. It covers collapsed centers. The file also demonstrates the obstruction at Q = 1. |
| Lem. 3.23, pp. 49–50 | [barycenter_harmonic, add_harmonic](../../LeanGeometry/GMT/QValued/DLSIntervalHarmonic.lean) | The mean is harmonic. Adding a common harmonic function preserves minimality using its continuous endpoint limits. Item (14) of the errata requires finite energy, automatic here by [affineness](../../LeanGeometry/GMT/QValued/DLSHarmonicLine.lean). |
| Def. 0.10 and proof of Prop. 3.22, pp. 51–52 | [dls_interval_minimizing_iff_affine_sheets](../../LeanGeometry/GMT/QValued/DLSIntervalAffine.lean), [dls_interval_singularSet_empty](../../LeanGeometry/GMT/QValued/DLSIntervalRegularity.lean), [dls_interval_centered_collapse_energy](../../LeanGeometry/GMT/QValued/DLSIntervalRigidity.lean) | One optimal pairing interpolates all sheets. Two sheets meeting at an interior point agree everywhere. The singular set is empty. Full multiplicity at an interior point and zero mean force zero energy. |

## Corrections and scope

The [authors’ errata](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Errata_memo3.pdf),
§2.1, pp. 1–2, correct the original annular map. The two formal counterexamples
in [HirschRetraction](../../LeanGeometry/GMT/QValued/HirschRetraction.lean)
separate the equal-input problem from the failure at distinct inputs. For
radius 1 around zero the published map preserves the distance between 5/4
and 7/4. The corrected map uses a wider annulus. The same retraction works
for every ε > 0, with a contraction factor depending on ε. The proof of the
uniform estimate works under 4r < s(T), including infinite separation.

The full-multiplicity locus and the singular set are different objects.
A constant collapsed map has full multiplicity everywhere and no singular
points. The one-dimensional rigidity result supplies one step in the proof of
Proposition 3.22. Construction and classification of planar blow-ups remain open.

For Theorem 1.7 in higher source dimensions the present extension factor is
C(Q,n). The paper requires C(m,Q) independent of n. Existence, regularity and
the maximum principle on general higher-dimensional domains, singular-set
cardinality and dimension bounds, and the planar classification in Proposition
5.1 remain open here.

[Public API tests](../../test/LeanGeometryTests/QValuedInterval.lean) ·
[Research log](../../docs/research-progress.md)

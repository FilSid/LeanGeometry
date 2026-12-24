# De Lellis–Spadaro: Q-valued functions revisited

The Lean formalization of [arXiv:0803.0060v4](https://arxiv.org/abs/0803.0060v4)
began with Yijie Miao’s [PR #6](https://github.com/FilSid/LeanGeometry/pull/6).
Miao’s [PR #14](https://github.com/FilSid/LeanGeometry/pull/14) adds the interval and
variational Dirichlet results, the corrected retraction and the compactness results.
Miao’s [PR #16](https://github.com/FilSid/LeanGeometry/pull/16) adds the boundary trace
theorem, regularity estimates, planar classification and isolation of singular points.
The original standalone Lean 4.36.0 package remains available at
[its original commit](https://github.com/FilSid/LeanGeometry/tree/15e1086160807bea3b1d7f7a892d574411b3942e/papers/DeLellisSpadaro-QValuedFunctionsRevisited).

The maintained implementation is now [LeanGeometry/GMT/QValued](../../LeanGeometry/GMT/QValued).
It uses the root Lean and Mathlib pins. Run `lake build --wfail` and
`lake test --wfail` from the repository root. Use either `import LeanGeometry`
or `import LeanGeometry.GMT.QValued`. The public declarations use
the `LeanGeometry.QValued` namespace. The original source is retained in
Git history. This directory holds the paper index and checklist.

Use `Matching`, `MatchingTopology`, and `Sobolev` directly for reusable
infrastructure; the DLS statement modules depend on these definitions rather
than defining a separate copy. `matchingMetric` remains opt-in so importing
the main library does not install a global metric on all `Sym E Q`.

[47-result checklist](Checklist.md) · [Standalone checks of the introductory results](../../test/independent/DLSMain.lean)

## Source map

Page references use the printed pagination of Camillo De Lellis and Emanuele Nunzio
Spadaro’s [*Q-valued functions revisited*, v4](https://arxiv.org/abs/0803.0060v4)
and the [authors’ errata](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Errata_memo3.pdf).
The source review used the supplied PDFs `0803.0060v4.pdf` and `Errata_memo3.pdf`.
It compared selected statements and hypotheses with Lean, including the trace,
compactness, frequency, interpolation and planar results below.
Full independent review of all 47 entries and author confirmation remain open.
Project corrections are identified separately from the authors’ errata.
Names below are in `LeanGeometry.QValued`. Counts attached to revisions describe those revisions.

| Source | Declaration | What it says |
| --- | --- | --- |
| Def. 0.2 | [matchingDist](../../LeanGeometry/GMT/QValued/Matching.lean) | Minimum Euclidean product cost over all relabelings, on finite multisets with multiplicity. |
| Prop. 0.4 | [measurable_selection](../../LeanGeometry/GMT/QValued/DLSDecomposition.lean) | A Borel-measurable unordered map has a measurable enumeration, including repetitions. |
| Def. 0.7 and Thm. 0.8, p. 4 | [dls_theorem_0_8](../../LeanGeometry/GMT/QValued/DLSTheorem08.lean) | On a bounded Lipschitz open set, every W¹,² datum admits a minimizer against all competitors with the same trace surface-a.e. See the [boundary and variational formulations](#theorem-08-in-arbitrary-positive-source-dimension). |
| Def. 0.10, Thm. 0.11 (first assertion) | [IsDLSRegularAt, dlsSingularSet, dls_singularSet_relatively_closed](../../LeanGeometry/GMT/QValued/DLSRegularity.lean) | Analytic sheets with a.e. reconstruction. The singular set is invariant under a.e. equality and relatively closed. |
| Prop. 1.2 | [dls_interval_sobolev_selection, dls_interval_least_derivative](../../LeanGeometry/GMT/QValued/DLSIntervalSobolev.lean) | A continuous representative on the closed interval and Sobolev selections from weak scalar distance tests on that interval, including the endpoint exponents. |
| Prop. 1.6 | [lipschitz_decomposition](../../LeanGeometry/GMT/QValued/DLSLipschitz.lean) | Splits configurations with the original quantitative separation into disjoint smaller families with the same Lipschitz bound. |
| Thm. 1.7, (1.8) | [matching_bounded_lipschitz_extension, matching_line_lipschitz_extension](../../LeanGeometry/GMT/QValued/DLSBoundedExtension.lean) | For nonempty data, one extension preserves every collapsed-ball radius. On the real line it preserves the Lipschitz constant. The uniform estimate is given below. |
| Prop. 1.12 | [HasQFDerivAt.comp, map, map_iff, symmetric_comp](../../LeanGeometry/GMT/QValued/DLSChainRule.lean) | Chain rules; part (ii) requires compatibility of the resulting slopes at collided image values. The unqualified part (ii) has a formal counterexample. |
| Thm. 1.13 | [ae_hasQFDerivAt_of_lipschitzOnWith](../../LeanGeometry/GMT/QValued/DLSRademacher.lean) | Strong affine approximation a.e., including equal derivative at coincident sheets. |
| Thm. 2.1 | [almgren_embedding_and_retraction](../../LeanGeometry/GMT/QValued/DLSGlobalRetraction.lean) | Injective 1-Lipschitz embedding, Lipschitz inverse on its image, and global Lipschitz retraction onto the image. |
| Cor. 2.2 | [white_bilipschitz_embedding](../../LeanGeometry/GMT/QValued/DLSWhiteEmbedding.lean) | The distance from each configuration to a sufficiently close one is preserved exactly; the conic variant is also present. |
| Lem. 2.3 | [exists_finset_directions](../../LeanGeometry/GMT/QValued/AlmgrenDirections.lean) | Finite family of directions with a common positive projection bound for each finite test family. |
| Prop. 3.6 (metric steps) | [dls_decomposition_radius_eighth](../../LeanGeometry/GMT/QValued/DLSDecompositionRadius.lean), [dls_small_ball_splitting, dls_decomposition_maps](../../LeanGeometry/GMT/QValued/DLSBallSplitting.lean) | For noncollapsed centers the original coefficient gives a strict margin 8r < s(S). Inside a separated ball the matching distances add in squares. |
| Lem. 3.7 and erratum §2.1 | [dls_lemma_3_7_corrected, dls_erratum_formula, dls_lemma_3_7_uniform_of_separation](../../LeanGeometry/GMT/QValued/HirschRetraction.lean) | Two counterexamples, a corrected strict inequality for distinct inputs, and a uniform contraction outside every enlarged ball. |
| Lem. 3.8 | [dls_lemma_3_8](../../LeanGeometry/GMT/QValued/HirschDLSSeparation.lean) | Separation estimate with the published constant and the DLS convention for collapsed support. |
| Prop. 3.22, (3.55) | [dls_sigma_lowerSemicontinuousOn, dls_full_multiplicity_isClosed](../../LeanGeometry/GMT/QValued/DLSSupport.lean) | For a continuous map the support count is lower semicontinuous and the full-multiplicity locus is relatively closed. |

## Circle data, metric gradients and interior estimates

| Source | Lean statement | Scope |
| --- | --- | --- |
| Prop. 1.5 | [dls_proposition_1_5](../../LeanGeometry/GMT/QValued/DLSCircleIrreducible.lean) | Periodic continuous representatives on [0,2π]. Finite irreducible decomposition, characterization by Q distinct values and a cyclic cover, and exactly Q lifts. The lifts are normalized to zero outside the angle interval for counting. |
| Lem. 1.8 | [dls_homotopy_lemma](../../LeanGeometry/GMT/QValued/DLSCubeHomotopy.lean) | Extension from a norm sphere with factor 16Q², preserving every collapsed-center bound at once. This includes cubes in the supremum norm. Comparing that norm with the Euclidean norm introduces a dimension factor. |
| Thm. 2.4 | [dls_theorem_2_4](../../LeanGeometry/GMT/QValued/DLSExtrinsic.lean) | One embedding and distortion for positive Q and n work on every bounded Euclidean open set for 1 ≤ p ≤ ∞. Both Sobolev membership and the pointwise gradient bounds are proved. |
| Props. 2.10, 4.5 | [dls_proposition_2_10_embedding_two, dls_proposition_4_5_iff_two](../../LeanGeometry/GMT/QValued/DLSEmbeddedTrace.lean) | At p = 2 every real Lipschitz test has the prescribed classical trace. The coordinates of any injective Lipschitz embedding suffice. |
| Props. 2.14, 4.8 | [dls_proposition_2_14_corrected, dls_proposition_4_8_corrected](../../LeanGeometry/GMT/QValued/DLSMorrey.lean) | Growth at every center and almost every admissible radius gives a single representative with interior constant C(m,α,δ). |
| Prop. 2.20 | [dls_proposition_2_20](../../LeanGeometry/GMT/QValued/DLSWhiteEnergy.lean) | The White embedding preserves the gradient norm a.e. and the Dirichlet integral. |
| Prop. 3.5 | [dls_proposition_3_5](../../LeanGeometry/GMT/QValued/DLSMaximumPrinciple.lean) | For 0 ≤ 4r < s(T), the trace bound passes to the interior. The scalar excess has zero trace and zero energy. |
| Props. 4.1, 4.2 | [dls_proposition_4_1](../../LeanGeometry/GMT/QValued/DLSLipschitzTest.lean), [dls_proposition_4_2](../../LeanGeometry/GMT/QValued/DLSDenseGradient.lean) | A common gradient bound and the least partial derivatives from any dense sequence of probes. |
| Prop. 4.3 | [dls_proposition_4_3](../../LeanGeometry/GMT/QValued/DLSIntrinsicMetric.lean) | Completeness of the intrinsic metric on a.e. classes and continuity of gradient size into Lᵖ. |
| Lems. 4.10, 4.11 | [dls_separable_banach_embedding](../../LeanGeometry/GMT/QValued/DLSBanachEmbedding.lean), [dls_lemma_4_11](../../LeanGeometry/GMT/QValued/DLSBanachPoincare.lean) | Separable closed span of the Kuratowski image and the weighted ball estimate (4.17) for 1 ≤ p < m. |

Three points about the printed formulas have separate Lean proofs.

* In [2.14](../../LeanGeometry/GMT/QValued/DLSMorreyExponent.lean) a truncated radial power rules out a constant uniform in α as α tends to zero.
* In [4.8](../../LeanGeometry/GMT/QValued/DLSMorreyCounterexample.lean) the reading with concentric balls alone fails for a cone supported away from the origin. Both counterexamples allow arbitrary a.e. representatives.
* In [(4.5)](../../LeanGeometry/GMT/QValued/DLSIntrinsicMetricPartition.lean) summing the norms on pieces fails already for two points at p = 2. The corrected supremum takes the Lᵖ norm of the assembled function.

## Uniform extension, compactness and decomposition

| Source | Lean statement | Scope |
| --- | --- | --- |
| Thm. 1.7 | [dls_theorem_1_7](../../LeanGeometry/GMT/QValued/DLSWhitneyExtension.lean) | The constant is fixed before the target dimension. A bounded-overlap cover and fillings of the associated finite-dimensional simplices give C(m,Q). All collapsed-center bounds are preserved with factor one for nonempty data. |
| Lem. 1.8 | [dls_homotopy_euclidean_cube](../../LeanGeometry/GMT/QValued/DLSCubeEuclidean.lean) | This preliminary Euclidean estimate has factor 16Q²√m. The uniform estimate is given below. |
| Props. 2.11(i–ii) and 4.6, pp. 25, 60 | [dls_proposition_4_6](../../LeanGeometry/GMT/QValued/DLSRellichGeneral.lean) | On bounded Lipschitz open sets, for $1 ≤ p \lt m$ the inclusion into $L^q$ is continuous for $1 ≤ q ≤ p^\ast=mp/(m-p)$ and compact for $q \lt p^\ast$. At $p=m$ it is compact for every finite $q ≥ 1$. The bound in (4.13) allows dependence on $p$ as in errata §4, item (27). |
| Prop. 3.6 | [dls_proposition_3_6](../../LeanGeometry/GMT/QValued/DLSSobolevSplitting.lean) | For Q ≥ 2 the boundary hypothesis with the paper’s α(Q) implies an a.e. decomposition into two positive multiplicities. Both factors minimize, and their energies add up to the original energy. |

For 3.6 the [upper bound for a union](../../LeanGeometry/GMT/QValued/DLSJoin.lean)
applies to arbitrary competitors. The [reverse bound](../../LeanGeometry/GMT/QValued/DLSSplitEnergy.lean)
uses pairs of scalar distance probes with the Euclidean norm. The
[trace calculation](../../LeanGeometry/GMT/QValued/DLSJoinTrace.lean)
handles coinciding values. The decomposition includes a collapsed center.

## All exponents, approximation and circle energy

Local proof revision `2c46395`, arXiv:0803.0060v4. The statements below
are checked in Lean. Independent comparison with the paper and author
confirmation of the final statements remain pending.

| Paper | Lean entry points | Scope |
| --- | --- | --- |
| Props. 2.5 and 4.4, (2.9), (4.6) | [dls_proposition_2_5_open](../../LeanGeometry/GMT/QValued/DLSApproxOpen.lean), [dls_proposition_4_4](../../LeanGeometry/GMT/QValued/DLSApprox.lean) | With Lipschitz bound λ the factor in (2.9) is $4^m C^p$ for finite p. On connected bounded Lipschitz domains, the bound $Cλ$ allows uniform constants, convergence in the intrinsic metric and the little-o estimate. At infinity the family agrees a.e. with the original map for sufficiently large thresholds. |
| Dependence on p and connectedness | [dls_proposition_2_5_counterexample, dls_proposition_4_4_counterexample](../../LeanGeometry/GMT/QValued/DLSApproxCounterexample.lean) | Two short separated intervals, with one constant on each, have zero derivative. They rule out a uniform factor in (2.9) for all p and an estimate based only on the derivative in (4.6) without connectedness. |
| Def. 0.7, Props. 2.10 and 4.5, (4.11) | [dlsScalarTraceAt](../../LeanGeometry/GMT/QValued/DLSTraceAll.lean), [trace_exists_at, dls_proposition_2_10_embedding, dls_proposition_4_5_iff](../../LeanGeometry/GMT/QValued/DLSMetricTraceAll.lean) | For $1 ≤ p ≤ ∞$ on bounded Lipschitz domains, the unique a.e. boundary value is recovered by the interior density limit. The classical operator is constructed via half-space slices and charts for finite p. At infinity its essential bound follows from the density limit. The exponent-two operator agrees with that of Theorem 0.8. |
| Prop. 2.11(iii) and Remark 4.7, pp. 25, 60 | [dls_supercritical_embedding, dls_proposition_2_11_iii_corrected](../../LeanGeometry/GMT/QValued/DLSEmbedCompact.lean) | Project correction. For $m \lt p ≤ ∞$, continuous representatives satisfy the Hölder estimate at $α=1-m/p$. A bounded sequence has a subsequence converging uniformly and at every smaller positive Hölder exponent after 1-Lipschitz tests. [Compactness at the endpoint fails in general](#a-compactness-correction). |
| Lemma 3.12, (3.25)–(3.26) | [dls_lemma_3_12_boundary](../../LeanGeometry/GMT/QValued/DLSCircleRolling.lean), [dls_complex_branch_energy](../../LeanGeometry/GMT/QValued/DLSComplexEnergy.lean) | The circle energy of the rolled loop is the original energy divided by Q. The root sectors and Jacobian identity give the interior change of variables for classical derivatives. The weak interior derivative is handled below. |

The strict library build, public tests and all 146 selected declaration
checks passed. The independent audit counted 1,896 declarations including
894 private declarations across 167 modules. The axiom set was
`propext`, `Classical.choice`, `Quot.sound`.

## Approximate differentials, trace closure and harmonic splitting

Proof revision `2b9cedf` covers the following statements from arXiv:0803.0060v4.

| Paper | Lean entry points | Scope and corrections |
| --- | --- | --- |
| Def. 2.6, Cor. 2.7 | [HasApproxQFDerivAt](../../LeanGeometry/GMT/QValued/DLSApproxDiff.lean), [dls_corollary_2_7_open](../../LeanGeometry/GMT/QValued/DLSApproxDiffEnergy.lean) | Agreement on a density-one set, uniqueness up to labels, and almost-everywhere existence on arbitrary open sets. |
| Prop. 2.8 | [comp](../../LeanGeometry/GMT/QValued/DLSApproxDiffChange.lean), [map_iff, symmetric_comp, dls_proposition_2_8_counterexample](../../LeanGeometry/GMT/QValued/DLSApproxDiffChainRule.lean) | A local C¹ inverse preserves density. For target compositions the output jets must agree at collisions. The two constant sheets 0 and 1 composed with $(x,t) ↦ tx$ give crossing sheets with no approximate differential at zero. |
| Prop. 2.17 and Remarks 2.18–19 | [dls_proposition_2_17](../../LeanGeometry/GMT/QValued/DLSApproxDiffEnergy.lean), [dls_dirichlet_of_frame](../../LeanGeometry/GMT/QValued/DLSApproxDiffOrthonormal.lean) | Minimal partial bounds squared are sums of squared branch derivatives. The integral formula is invariant under orthonormal changes of basis. |
| Def. 2.9 and Props. 2.10, 4.5 | [DLSWeakConvergence.trace_closed](../../LeanGeometry/GMT/QValued/DLSWeakTrace.lean), [dls_weak_trace_counterexample](../../LeanGeometry/GMT/QValued/DLSTraceCounterexample.lean) | The fixed-trace class with matching exponent is sequentially closed for $1\lt p≤∞$, with Lᵖ norms and the essential supremum convention at infinity. A thin boundary layer controls the scalar traces in L¹. At p = 1 the one-sheet functions $\max(1-kx,0)$ on $(0,2)$ disprove closure even when all terms and the limit belong to W¹,². The printed W¹,² class is also checked independently at p = 2. |
| Props. 2.12, 4.9 | [dls_proposition_2_12_euclidean](../../LeanGeometry/GMT/QValued/DLSPoincareDomain.lean), [dls_proposition_4_9](../../LeanGeometry/GMT/QValued/DLSPoincareRiemannian.lean), [dls_proposition_2_12](../../LeanGeometry/GMT/QValued/DLSPoincareProper.lean) | For $1 ≤ p \lt m$ on a connected Lipschitz domain with compact closure, local estimates glue across positive-volume overlaps. The [finite-net proof](#closed-interval-and-intrinsic-proofs) was added at `30e22ee`. Riemannian volume and orthonormal frames are used. The constant is uniform in the frame. See the finite-diameter counterexample below. |
| Lemma 3.12 | [dls_lemma_3_12](../../LeanGeometry/GMT/QValued/DLSComplexTrace.lean) | The disk identity for weak gradients, the actual trace of the rolled map and the $1/Q$ angular energy formula are joined in one theorem. The boundary representative is absolutely continuous with square-integrable angular derivative. |
| Lemma 3.23, pp. 49–50 | [dls_lemma_3_23_a, dls_lemma_3_23_b](../../LeanGeometry/GMT/QValued/DLSBarycenter.lean), [dls_lemma_3_23_b_counterexample](../../LeanGeometry/GMT/QValued/DLSHarmonicCounterexample.lean) | On a bounded Lipschitz open set the sheet barycenter of a minimizer has a harmonic representative. Adding the same harmonic map ζ to each sheet preserves minimality when ζ belongs to W¹,²(Ω) (`DLSH1`, errata §4, item (14), p. 7). On the disk of center 1 and radius 1 the harmonic function $z^{-3}$ has nonintegrable norm. |

Both strict Lake commands and 153 public declaration checks passed.
The independent audit covered 2,431 declarations including 1,191 private
declarations in 205 modules. Only `propext`, `Classical.choice` and
`Quot.sound` occurred. Independent statement review and author confirmation
are pending. The variations, sphere identities and comparisons are treated below.

## Planar comparison and the manifold domain hypothesis

At `09cd1b6`, [dls_proposition_3_10_planar](../../LeanGeometry/GMT/QValued/DLSComplexPlanarBall.lean)
proves (3.19) for every disk of positive radius in the plane, for
positive multiplicity and positive target dimension. The boundary map
is a Sobolev trace with finite [arclength energy](../../LeanGeometry/GMT/QValued/DLSComplexPlanarBall.lean).
The conclusion is $D(B_r)\le QrD(\partial B_r)$.
The [competitor](../../LeanGeometry/GMT/QValued/DLSComplexPlanar.lean) uses
the circle decomposition, a radial extension of the mean-zero part of
each unfolded loop, the sharp periodic Wirtinger inequality, and Lemma 3.12.
Identifying boundary energy on almost all slices, localization of minimality,
and the strict higher-dimensional improvement are separate steps.

For Propositions 2.12 and 4.9, interpreting boundedness as finite intrinsic
diameter and Lipschitz regularity as a relative boundary condition allows
an [incomplete flat manifold](../../LeanGeometry/GMT/QValued/DLSPoincareCounterexample.lean)
$0\lt x\lt 1,\ |y|\lt x^3$. Its whole space has empty relative boundary and finite
diameter. The one-sheet map $x^{-2}$ has integrable weak first derivatives
and has infinite squared distance integral to every center. This distinguishes
the compact-closure result above from the finite-diameter interpretation.
[dls_toSphere_eq_smul_riemannianVolume](../../LeanGeometry/GMT/QValued/DLSSphereMeasure.lean)
also proves proportionality by a positive finite factor, enough for null sets
and $L^p$ membership.

The strict build and tests passed, including 93 public declaration checks.
The independent axiom audit covered 2,712 declarations in 220 modules
with only the three standard axioms. Statement review and author sign-off
are pending.

## Stationarity, slicing and frequency on interior balls

Version `7b96882` covers the following parts of arXiv:0803.0060v4.

| Reference | Lean entry | Scope |
| --- | --- | --- |
| Proposition 3.1 | [dls_inner_variation](../../LeanGeometry/GMT/QValued/DLSVariationInner.lean), [dls_outer_variation](../../LeanGeometry/GMT/QValued/DLSVariationOuter.lean) | C¹ tests with compact spatial support and the growth bounds of (3.4). Coordinate shears give (3.3) by summation. [IsDirMinimizing.mono](../../LeanGeometry/GMT/QValued/DLSVariationLocal.lean) uses zero extension and pasting to localize minimality. |
| Proposition 3.2 | [dls_proposition_3_2](../../LeanGeometry/GMT/QValued/DLSStationarity.lean) | Both identities hold for almost every radius up to any open ball contained in the bounded domain. Derivative labels can be chosen by [dls_memLp_derivative_labels](../../LeanGeometry/GMT/QValued/DLSVariationIntegrable.lean). Surface measure is the polar measure with factor $r^{m-1}$. |
| Planar slicing | [dls_ae_planar_boundary_energy](../../LeanGeometry/GMT/QValued/DLSComplexSlicingEnergy.lean) | Almost every circle admits the boundary representative and arclength energy required by the comparison theorem. The identity in (3.22) is $D'=2D_{\rm tan}$ by equipartition. |
| Definition 3.13 and Remark 3.14 | [dlsFrequency](../../LeanGeometry/GMT/QValued/DLSFrequencyData.lean), [dls_zero_of_height_eq_zero](../../LeanGeometry/GMT/QValued/DLSHeight.lean) | The squared scalar probe gives the weak height identity. Continuity upgrades (3.46) to every interior radius. Vanishing height forces the zero map in the ball. |
| Theorem 3.15, p. 45 | [dls_theorem_3_15](../../LeanGeometry/GMT/QValued/DLSFrequency.lean) | For a continuous Dirichlet minimizer on a bounded open set and $B_R(x) ⊆ Ω$, either the map vanishes near $x$ or the frequency is nonnegative, nondecreasing and absolutely continuous on every compact subinterval of $(0,R)$. The derivative formula uses the factor two from errata §4, item (13). The [closed-interval extension](#closed-interval-and-intrinsic-proofs) came later at `30e22ee`. |
| Corollary 3.18 | [dls_log_height_derivative, dls_corollary_3_18](../../LeanGeometry/GMT/QValued/DLSFrequencyGrowth.lean) | (3.42) uses $2I(s)/s$ as in erratum (12). Both (3.43) and (3.44) hold for $0\lt r\le t\lt R$ with positive height and, for the energy estimate, $I(t)\gt 0$. The trace endpoint is proved below. |

[Explicit checks](../../LeanGeometry/GMT/QValued/DLSFrequencyExamples.lean)
include a nonzero constant minimizer with zero frequency and the planar
identity minimizer with frequency one. The latter disproves the printed
half factor in (3.22) and the unnormalized scaling in (3.41) at radius two.
The corrected boundary factor is $(|y|/\rho)^\alpha$. Corollary 3.16 and the planar representative are treated below.

Strict build and tests passed. The 151 public checks and the independent
audit of 3,248 declarations in 262 modules used only `propext`,
`Classical.choice` and `Quot.sound`. Mathematical review and author sign-off
are still pending.

## Spherical restrictions, interpolation and homogeneity

Version `69c0521` proves these statements for the polar measure and the
variational trace already used for Theorem 0.8.

| Reference | Lean entry | Scope |
| --- | --- | --- |
| §§2.2 and 3.3 | [dls_sphere_slicing](../../LeanGeometry/GMT/QValued/DLSSphereSlicing.lean) | For a.e. radius, spherical Sobolev energy is bounded by the tangential part of the sheet energy. A single set of radii works for all distance probes. Projected coordinate vector fields define weak derivatives on the unit sphere, with physical energy factor $r^{m-1}/r^2$. |
| Lemmas 2.15 and 4.12 | [dls_lemma_2_15 and dls_lemma_4_12](../../LeanGeometry/GMT/QValued/DLSInterpolation.lean) | Annular interpolation with both traces, both tangential energies and the squared mismatch, for the full range $0\lt \varepsilon\lt 1$. The argument uses the Euclidean embedding and retraction. The intrinsic proof is recorded below. |
| Proposition 3.10 | [IsDirMinimizing.radial_comparison](../../LeanGeometry/GMT/QValued/DLSRadialComparison.lean) | For $m\gt 2$ this gives the preliminary coefficient $1/(m-2)$. The strict improvement for fixed target dimension is recorded below. |
| Theorems 3.9 and 0.9 | [dls_theorem_3_9_planar](../../LeanGeometry/GMT/QValued/DLSEnergyDecayHolder.lean) and [dls_theorem_0_9_planar](../../LeanGeometry/GMT/QValued/DLSEnergyDecayRegularity.lean) | The planar representative is locally Hölder with exponent $1/Q$, including Lipschitz regularity for $Q=1$. The general dimensional implication from tangential comparison is also proved. |
| Corollary 3.16 | [dls_corollary_3_16](../../LeanGeometry/GMT/QValued/DLSHomogeneityHeight.lean), [dls_formula_3_41](../../LeanGeometry/GMT/QValued/DLSHomogeneity.lean) | For continuous Dirichlet minimizers and positive height on interior spheres, constant frequency is equivalent to homogeneity about the center. The corrected boundary formula uses continuity on the closed ball and a nonnegative exponent. |

The strict build and tests passed with 147 new public declaration checks.
The independent audit of 4,004 declarations in 304 modules found only
`propext`, `Classical.choice` and `Quot.sound`. Mathematical review and
author approval are pending.

## Strict comparison and interior compactness

Version `a71d4ee` gives the following results for positive Q and positive
finite target dimension.

| Reference | Lean entry | Scope |
| --- | --- | --- |
| Corollary 2.16 | [dls_corollary_2_16](../../LeanGeometry/GMT/QValued/DLSFilling.lean) | Unit ball competitor in every dimension at least two with the prescribed trace and energy controlled by the angular energy and second moment. |
| Proposition 3.10 | [dls_proposition_3_10_high](../../LeanGeometry/GMT/QValued/DLSComparison.lean) | For each fixed m, n, Q with m at least three the coefficient is strictly below $1/(m-2)$, uniformly over centers, radii, traces and minimizers. The proof combines [radial compression](../../LeanGeometry/GMT/QValued/DLSSmallFilling.lean), [angular splitting](../../LeanGeometry/GMT/QValued/DLSAngularSplit.lean) and [annular pasting](../../LeanGeometry/GMT/QValued/DLSAnnulusPaste.lean). The cost of correcting the boundary data fits within the induction gap. |
| Theorems 3.9 and 0.9 | [dls_theorem_3_9_fixed_target and dls_theorem_0_9_fixed_target](../../LeanGeometry/GMT/QValued/DLSInteriorRegularity.lean) | Interior estimates in every source dimension at least two. At this stage the high-dimensional exponent may depend on n. A uniform refinement appears below. |
| Proposition 3.20 | [dls_proposition_3_20](../../LeanGeometry/GMT/QValued/DLSMinCompact.lean) | Weakly converging minimizers have a minimizing limit on each relatively compact open subdomain and the energies on that subdomain converge. No null-boundary assumption is imposed. |

The strict build and tests passed with 65 new public declaration checks.
Independent audit covered 4,435 declarations in 326 modules using only
`propext`, `Classical.choice` and `Quot.sound`. Mathematical review and
author approval remain pending.

## Blow-ups and uniform angular estimates

Version `7d35373` proves [Theorem 3.19](../../LeanGeometry/GMT/QValued/DLSBlowupGeneral.lean)
at zeros with positive energy at every interior scale, both for continuous
minimizers and for their canonical representatives. Every sequence of
positive scales tending to zero admits a locally uniformly convergent
subsequence. Its limit is minimizing on every bounded open set, has unit
energy on the unit ball, and is homogeneous of degree the limiting frequency.
[Nonvanishing](../../LeanGeometry/GMT/QValued/DLSNonvanishing.lean) supplies
energy positivity in connected domains for nontrivial minimizers at zeros.

[Corollary 3.18](../../LeanGeometry/GMT/QValued/DLSFrequencyEndpoint.lean)
now includes the outer endpoint for representatives continuous up to that
sphere with positive height. The trace version appears below. [Lemma 3.24](../../LeanGeometry/GMT/QValued/DLSCylindricalTangent.lean)
includes the inherited translation symmetries of tangent maps. The lower-dimensional minimality assertion is recorded below.

[The good set](../../LeanGeometry/GMT/QValued/DLSUniformCenter.lean)
from Proposition 2.5 and [scalar Poincaré](../../LeanGeometry/GMT/QValued/DLSUniformPoincare.lean)
give a center with constants independent of n. The higher moment, tail
bound and small-diameter competitor also have uniform constants.

The strict build and tests passed. The 75 public checks and the audit of
4,812 declarations in 342 modules used only `propext`, `Classical.choice`
and `Quot.sound`. Mathematical review and author approval are pending.

## Uniform Hölder regularity and reduction of symmetries

Version `99914c5` establishes the following results of §§3.3 and 3.6.

| Reference | Lean entry | Scope |
| --- | --- | --- |
| Proposition 3.10, (3.19) | [dls_proposition_3_10_uniform](../../LeanGeometry/GMT/QValued/DLSUniformComparison.lean) | For each m ≥ 3 and Q ≥ 1 there is a positive coefficient strictly below 1/(m−2) for every positive target dimension. The [annular competitor](../../LeanGeometry/GMT/QValued/DLSPinchEnergy.lean) uses the short splitting and only moves the tail of the angular datum. |
| Theorems 0.9 and 3.9 | [dls_theorem_0_9 and dls_theorem_3_9](../../LeanGeometry/GMT/QValued/DLSUniformComparison.lean) | The exponent is fixed before n. It is 1/Q in dimension two. The printed open interval fails for m = 2, Q = 1 as shown by `dls_theorem_3_9_endpoint`. The estimate includes this Lipschitz endpoint. |
| Lemma 3.24 | [dls_lemma_3_24](../../LeanGeometry/GMT/QValued/DLSCylinderMinimizing.lean) | The axial symmetry of a blow-up at a nonzero axial zero yields a lower-dimensional minimizer on every bounded open set. The comparison uses cylinder averaging and long cylinders with controlled end costs. |
| Proposition 3.22, plane | [dls_proposition_3_22_planar](../../LeanGeometry/GMT/QValued/DLSPlanarCollapse.lean) | For a continuous representative on a connected open set, either the map is Q copies of a harmonic map or its full-multiplicity set is relatively closed and locally finite. The [two-ray argument](../../LeanGeometry/GMT/QValued/DLSTwoRayInvariance.lean) bounds translation symmetries without a change of coordinates. |

The strict build and tests passed. The 117 public checks and independent audit
of 5,482 declarations in 366 modules used only `propext`, `Classical.choice` and
`Quot.sound`. Independent mathematical review and author approval are pending.

## Full multiplicity, singular points and planar branches

Version `0a37643` adds the following results.

| Reference | Lean entry | Scope |
| --- | --- | --- |
| Corollary 3.18 | [dls_corollary_3_18_trace](../../LeanGeometry/GMT/QValued/DLSFrequencyTrace.lean) | The outer height is given by a Sobolev trace. This includes the limit of the frequency from the interior and the two growth bounds at the endpoint. |
| Proposition 3.22 | [dls_proposition_3_22](../../LeanGeometry/GMT/QValued/DLSCollapseDimension.lean) | On any connected open set in dimension m ≥ 2, the full-multiplicity locus has dimension at most m−2 unless the continuous representative is Q copies of a harmonic function. A [covering argument](../../LeanGeometry/GMT/QValued/DLSCoverDimension.lean) transfers the estimate from tangents without a prior finiteness assumption. |
| Theorem 0.11 | [dls_theorem_0_11](../../LeanGeometry/GMT/QValued/DLSSingularInduction.lean) | The singular set is relatively closed, has dimension at most m−2 and is countable for m = 2. The induction uses local splitting and [analyticity of harmonic functions](../../LeanGeometry/GMT/QValued/DLSHarmonicAnalytic.lean). |
| Proposition 5.1 | [dls_proposition_5_1_centered](../../LeanGeometry/GMT/QValued/DLSBranchClassification.lean) | The positive degree is rational. Grouped monomial branches have distinct supports away from zero. The integral-degree injectivity argument is completed below. |
| Proposition 5.2 | [dls_proposition_5_2_counterexample](../../LeanGeometry/GMT/QValued/DLSRateCounterexample.lean) | A translated identity has positive energy but frequency tending to zero. The asserted positive energy limit in (5.6) needs an additional condition at the center. |

Strict build, tests and 90 public checks passed. The independent audit of
6,009 declarations in 394 modules found only `propext`, `Classical.choice`
and `Quot.sound`. A second agent reviewed the dimension reduction and the
quantifier order in Theorems 0.9 and 3.9. Author approval remains pending.

## Euclidean cube extension and multi-valued power maps

Version `124076c` proves [Lemma 1.8](../../LeanGeometry/GMT/QValued/DLSCubeExtension.lean)
on closed cubes of positive side length in Euclidean coordinates. The
Lipschitz multiplier is fixed before either dimension. Weighted face
projections, a gap among the pairwise distances of the sheets, and a
[stable local averaging operation](../../LeanGeometry/GMT/QValued/DLSCubeSmooth.lean)
give the extension. A short projection preserves every collapsed-center
radius at once, improving the factor in (1.9) to one.

[The trace form of (3.41)](../../LeanGeometry/GMT/QValued/DLSHomogeneityTrace.lean)
uses almost every radial direction and an independently supplied trace.
[The multi-valued form of Lemma 3.12](../../LeanGeometry/GMT/QValued/DLSRollEnergy.lean)
pushes K-valued data through the power map of degree P. The resulting
PK-valued map has the corresponding trace and energy bounded by the
original energy. The comparison uses White's embedding and countably
many restrictions on which flattening is short.

Strict build, tests and 71 public checks passed. The independent audit
of 6,270 declarations in 409 modules found only `propext`, `Classical.choice`
and `Quot.sound`. Independent mathematical review and author approval
are pending.

## Intrinsic annular interpolation and planar convergence rates

The authors’ errata §3 (pp. 3–6) identify a problem with the cells in the
original proof of Lemma 4.12 (v4, pp. 64–68). Their proof of the flat interpolation
estimate E.1 uses the cube extension E.2. Version `12364fc` gives separate
intrinsic constructions for the cylinder and the annulus.

* [dls_proposition_E_1](../../LeanGeometry/GMT/QValued/DLSIntrinsicCylinder.lean) proves the endpoint identities and energy estimate (7)–(8) for every bounded open base and every positive cylinder height. The constant depends only on the base dimension and Q. The two energies and squared mismatch on the right of (8) are integrated over the base. Taking the interior of the unit cube gives the flat case.
* [dls_lemma_4_12_intrinsic](../../LeanGeometry/GMT/QValued/DLSIntrinsicInterpolation.lean) obtains both Sobolev traces and the annular bound for $0\lt \varepsilon\lt 1$ by angular Poincaré estimates and two shell constructions. The shell argument uses neither E.1 nor [E.2](#the-cube-extension-in-the-errata) as a lemma.
* [dls_proposition_5_2](../../LeanGeometry/GMT/QValued/DLSRateAsymptotics.lean) and its [trace endpoint](../../LeanGeometry/GMT/QValued/DLSRateEndpoint.lean) give all three power estimates with one exponent and one constant. At a zero of a continuous planar minimizer with positive energy, the limiting frequency is positive and the energy limit equals the frequency limit times the positive height limit. At the outer radius we require a representative of the trace.

The public tests are `QValuedIntrinsicCylinder`, `QValuedIntrinsicShell` and `QValuedPlanarRate`.

## Planar monomials and lifting under a power map

Version `d49afcf` proves [Proposition 5.1](../../LeanGeometry/GMT/QValued/DLSPairConformal.lean) (v4, pp. 69–71) for continuous, nontrivial Dirichlet minimizers on the unit disk with zero barycenter and homogeneity degree $α\gt 0$. The coprime degree, multiplicities, nonempty set of distinct nonzero branches and disjointness off the origin are in [DLSMonomialExpansion](../../LeanGeometry/GMT/QValued/DLSBranchClassification.lean). Each coefficient can be chosen injective. When the denominator is one, the expansion has a zero sheet or at least two distinct branches.

For integral degree, subtracting the barycenter of two branches gives a [centered minimizing pair](../../LeanGeometry/GMT/QValued/DLSBranchConformal.lean). The [elliptic competitor](../../LeanGeometry/GMT/QValued/DLSPairCompetitor.lean) has a smooth complex square and the same boundary values after the inverse linear stretch. The estimate through its branch points uses the [disk integral of reciprocal distance](../../LeanGeometry/GMT/QValued/DLSPairArea.lean). Varying the stretch in both directions in the [energy comparison](../../LeanGeometry/GMT/QValued/DLSPairComparison.lean) forces equal lengths for the images of orthogonal unit vectors. Applying this to differences and summing about the barycenter proves injectivity even with three or more nonzero branches and no zero sheet.

[HasDirichletEnergy.power and DLSBranchBound.minimizing](../../LeanGeometry/GMT/QValued/DLSRollReverse.lean) give the exact energy multiplier for a power pullback and the reverse inequality for separated lifts. The public tests are `QValuedRollReverse` and `QValuedBranchConformal`.

## Unique planar tangents and isolated singularities

Version `561252b` finishes the planar induction. The following statements use the matching metric.

| Paper | Public Lean statement | Scope |
| --- | --- | --- |
| (3.61), p. 53 | [dls_formula_3_61](../../LeanGeometry/GMT/QValued/DLSRegularSupport.lean) | For the continuous representative of a Dirichlet minimizer, the singular points are exactly the points where the number of distinct sheets is discontinuous. |
| Proposition 5.1, p. 69 | [dls_proposition_5_1_ae](../../LeanGeometry/GMT/QValued/DLSBranchRepresentative.lean) | The [centered classification](#planar-monomials-and-lifting-under-a-power-map) also holds for Sobolev classes. The scaling identity may have a different null set for each dilation. The expansion holds pointwise for the essential representative. |
| Proposition 5.2, (5.5)–(5.6), p. 71 | [dls_proposition_5_2_corrected](../../LeanGeometry/GMT/QValued/DLSRateZero.lean), [counterexample](../../LeanGeometry/GMT/QValued/DLSRateCounterexample.lean) | Project correction. For a continuous planar Dirichlet minimizer with positive total energy, take the Sobolev trace on the outer circle. The [three errors](../../LeanGeometry/GMT/QValued/DLSRateAsymptotics.lean) in frequency, normalized height and normalized energy have a common bound $Cr^γ$ up to that circle. With $α=I(0)$ and $H_0\gt 0$, the limit $D_0=αH_0$ is positive exactly when $f(0)=Q⟦0⟧$. |
| Theorem 5.3, p. 71 | [dls_theorem_5_3_of_energy](../../LeanGeometry/GMT/QValued/DLSRateTangent.lean), [normalization (3.51), p. 47](../../LeanGeometry/GMT/QValued/DLSBlowupScale.lean) | For the continuous representative of a planar Dirichlet minimizer with positive total energy and $f(0)=Q⟦0⟧$, the normalized blow-ups converge locally uniformly as the scale tends to zero through all positive values. The [unique tangent](../../LeanGeometry/GMT/QValued/DLSBlowupTangent.lean) has unit energy on the unit disk. |
| Theorem 0.12, p. 4 | [dls_theorem_0_12](../../LeanGeometry/GMT/QValued/DLSIsolatedCentered.lean) | For any open planar domain and any Sobolev representative of a Dirichlet minimizer, the singular set is relatively closed and discrete, has Hausdorff dimension zero and meets each compact subset in a finite set. |

The printed Proposition 5.2 asserts $D_0\gt 0$ under positive total energy alone.
The project’s translated identity shows why this can fail.
For a nonzero center value, [dls_rate_nonzero_center](../../LeanGeometry/GMT/QValued/DLSRateZero.lean)
gives $α=D_0=0$, $H_0=2π\thinspace \mathcal{G}(f(0),Q⟦0⟧)^2$
and an error bound of order $r^{2/Q}$ for all three quantities.
[dls_rate_to_trace](../../LeanGeometry/GMT/QValued/DLSRateEndpoint.lean) includes the outer radius.

The proof of uniqueness bounds the radial defect of scalar coordinates and uses weak tests to identify every subsequential limit. At a collapsed singular point, [dls_branch_split](../../LeanGeometry/GMT/QValued/DLSBranchSplit.lean) uses the separated expansion from [dls_proposition_5_1_expansion](../../LeanGeometry/GMT/QValued/DLSBranchClassification.lean). It needs injectivity for the nontrivial cover case and can dispense with the integral-degree pair comparison. After a power pullback the blocks admit continuous selections. The energy comparison transfers minimality, and induction on multiplicity gives local constancy of support cardinality on punctured neighborhoods.

## All source dimensions and the public check

Version `ed99870` treats the zero-dimensional sphere explicitly. The two endpoints have zero tangential energy. Interpolating along the two components and filling along a diameter gives [2.15, 2.16 and 4.12 for every positive source dimension](../../LeanGeometry/GMT/QValued/DLSLineAndHigher.lean). The [pointwise version of 4.12](../../LeanGeometry/GMT/QValued/DLSLinePointwise.lean) selects a representative attaining both boundary maps at every angle, in addition to the Sobolev trace. [Theorem 0.11](../../LeanGeometry/GMT/QValued/DLSSingularAll.lean) includes relative closedness in every dimension and the appropriate conclusions in the plane and in higher dimensions.

## The cube extension in the errata

At `0c2c3ea`, [dls_lemma_E_2](../../LeanGeometry/GMT/QValued/DLSCubeFilling.lean) gives the cube extension from §3, (9) for source dimension at least two and arbitrary positive side length. The extension has the given trace, agrees everywhere on the boundary and has energy at most a fixed constant times the side length times the boundary energy. The [boundary space](../../LeanGeometry/GMT/QValued/DLSCubeBoundaryEnergy.lean) uses a global radial chart. The [Jacobian calculation](../../LeanGeometry/GMT/QValued/DLSCubeJacobian.lean) identifies the density in face directions. Equivalence with a separate atlas-based definition of the space is outside this verification.

[dls_lemma_E_2_counterexample](../../LeanGeometry/GMT/QValued/DLSCubeLineCounterexample.lean) explains the project’s dimension restriction on (9) in the authors’ errata (p. 4). On the unit interval unequal endpoint data have zero boundary energy but every extension with their trace has strictly positive energy.

## Validation on Lean 4.36.0

Commit `6c02e45` integrates the upstream toolchain and dependency pins from `892ba9c`. A separate comparison with the introduction identified the source dimension restriction in the original test of Theorem 0.9. At `da62a93`, Theorems 0.9 and 3.9 cover every positive dimension. On the line the coefficient $m-2+2α$ vanishes at $α=1/2$, and the derivative of the energy is nonnegative by the surface integral formula. This gives the same local estimates on arbitrary open sets.

At `da62a93` the library and tests passed `lake build --wfail`, `lake test --wfail` and `lake test` on this revision. The [standalone test](../../test/independent/DLSMain.lean) checks explicit types for Proposition 0.4 and Theorems 0.8, 0.9, 0.11 and 0.12, with 86 named checks across the introduction and the [47 rows](Checklist.md). The [module audit](../../test/independent/QValuedAxioms.lean) checked 8,473 declarations including 5,838 private declarations in 482 modules. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`.

These counts include auxiliary results. Comparison of the mathematical statements and their definitions with the source is still open for human review. In particular, the sphere and cube boundary constructions use specified angular coordinates. Later audit results are recorded below.

## Trace exponents and the one-dimensional case

A second comparison with the source at `c717120` led to the following changes.

* Propositions 2.10 and 4.5 (pp. 25, 59) both print a W¹,² fixed-trace class. [Definition 2.9](../../LeanGeometry/GMT/QValued/DLSWeakTrace.lean) uses convergence in Lᵖ and a uniform Lᵖ gradient bound. [dls_proposition_2_10_mixed](../../LeanGeometry/GMT/QValued/DLSWeakTraceExponent.lean) gives closure of the class for p ≥ 2. More generally, a fixed trace at exponent q passes to the limit when 1 ≤ q ≤ p and p > 1. In the [example at p = 4/3](../../LeanGeometry/GMT/QValued/DLSMixedTrace.lean) the cutoffs of $|x|^{1/3}$ all have trace 1 and finite quadratic energy. Their limit has the same trace but infinite quadratic energy.
* The [normalization in (3.44)](../../LeanGeometry/GMT/QValued/DLSFrequencyGrowth.lean) uses a real exponent, giving $rD(r)$ in dimension one. [Corollary 3.18](../../LeanGeometry/GMT/QValued/DLSFrequencyTrace.lean), [Theorem 3.19](../../LeanGeometry/GMT/QValued/DLSBlowupGeneral.lean) and [Lemma 3.24](../../LeanGeometry/GMT/QValued/DLSCylinderMinimizing.lean) now apply in every positive source dimension. For the planar identity, the derivative in [(3.42)](../../LeanGeometry/GMT/QValued/DLSFrequencyExamples.lean) is $2/s$ at every $1\lt s\lt 2$. The printed formula evaluates it at the left endpoint.
* [Proposition 3.22 on a line](../../LeanGeometry/GMT/QValued/DLSLineRigidity.lean) gives an empty full-multiplicity set unless all sheets coincide. The [interval obstruction](../../LeanGeometry/GMT/QValued/DLSCubeLineCounterexample.lean) explains why the energy comparison in Proposition 3.10 starts in dimension two.
* The manifold estimates in 2.12 and 4.9 use the [local frame formulation](../../LeanGeometry/GMT/QValued/DLSPoincareFrame.lean). Comparison with an independently defined all-charts space remains outside the audit.

At `c717120` on Lean 4.36.0, the library build with warnings as errors (12,658 jobs), both test modes and both independent files passed. The independent test checks 96 distinct names, including the five introductory results with explicit types. The module audit covers 8,530 declarations (5,885 private) in 485 modules. Only `propext`, `Classical.choice` and `Quot.sound` occur.

## Closed interval and intrinsic proofs

At `30e22ee`, [dls_theorem_3_15_closed](../../LeanGeometry/GMT/QValued/DLSFrequencyClosed.lean) strengthens the interior version of Theorem 3.15 from `7b96882`. Unless the minimizer vanishes near the center, the frequency extends to a nondecreasing, absolutely continuous function on $[0,R]$ with the limiting frequency at zero and the trace frequency at $R$. The proof obtains the outer trace without prescribing pointwise values there. A [nonzero constant](../../LeanGeometry/GMT/QValued/DLSFrequencyExamples.lean) has frequency zero, so the project uses nonnegativity in place of the printed strict positivity.

The [extension in Theorem 1.7](../../LeanGeometry/GMT/QValued/DLSWhitneyExtension.lean) now passes to the closure by completeness of the matching metric. [Proposition 4.9](../../LeanGeometry/GMT/QValued/DLSPoincareRiemannian.lean) (p. 61) uses [distance probes and a finite net](../../LeanGeometry/GMT/QValued/DLSIntrinsicPoincare.lean) via the [domain estimate](../../LeanGeometry/GMT/QValued/DLSPoincareDomain.lean). Run `lake env lean -DwarningAsError=true test/independent/DLSIntrinsic.lean` to check the proof terms of 14 entries from Chapter 4 and the errata. The test follows dependencies within the Q-valued modules, including private lemmas. It excludes five embedding and retraction modules and detects the embedding in Theorem 2.4 as a positive control.

Lean 4.36.0 passed both test modes and all three independent checks. The [introduction and checklist](../../test/independent/DLSMain.lean) cover 97 distinct declarations. The module audit checked 8,532 declarations (5,886 private) across 486 modules and found only `propext`, `Classical.choice` and `Quot.sound`.

## Theorem 0.8 in arbitrary positive source dimension

[**dls_theorem_0_8**](../../LeanGeometry/GMT/QValued/DLSTheorem08.lean)
proves existence for every bounded Lipschitz open set Ω in positive Euclidean
dimension, every multiplicity Q and every W¹,² datum g. It supplies a
minimizer f, a common trace a and the energy D of f. Every Sobolev competitor
whose trace equals $a$ almost everywhere with respect to surface measure has energy at
least D. The target may be any finite-dimensional real normed space,
including the Euclidean target of the paper. The result uses the intrinsic
energy of Definition 0.6 and the common derivative bounds in
[the authors’ errata, §1, p. 1](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Errata_memo3.pdf).

The [domain condition](../../LeanGeometry/GMT/QValued/DLSTraceChartGeometry.lean)
requires only local Lipschitz graphs in translated orthonormal coordinates.
The dimension is written as m + 1 with m a natural number. The scalar
trace, its kernel and finiteness of surface measure are proved from the
geometry and boundedness. For a prescribed boundary representative with
a Sobolev extension, use [dls_dirichlet_of_trace](../../LeanGeometry/GMT/QValued/DLSTheorem08.lean). For a ball, use
`dls_dirichlet_ball`.

The underlying variational theorem also works on arbitrary bounded open sets.
[SameSobolevTrace](../../LeanGeometry/GMT/QValued/DLSFixedTrace.lean)
means that for each configuration T the difference of the two scalar
distance functions belongs to the closure of smooth compactly supported
functions in W¹,². The null set may depend on T.

| Source | Lean declarations | Scope |
| --- | --- | --- |
| Defs. 0.5–0.7, pp. 3–4 | [dls_probe_w1p, sameSobolevTrace_iff_probe_sub_mem](../../LeanGeometry/GMT/QValued/DLSProbeSobolev.lean) | Assemble the weak coordinate derivatives into a scalar Sobolev gradient. Equality of variational traces is equality in the quotient by W¹,²₀ for every probe. |
| Def. 2.9, Prop. 2.10, p. 25 | [dls_fixed_trace_closed](../../LeanGeometry/GMT/QValued/DLSDirichlet.lean), [sameSobolevTrace_of_continuousOn_closure](../../LeanGeometry/GMT/QValued/DLSContinuousBoundary.lean) | Weak sequential closedness of the variational class at p = 2. Continuous representatives with the same pointwise boundary values belong to the same class. |
| Compactness needed in §2.3.2, pp. 30–31 | [dls_probe_compactness](../../LeanGeometry/GMT/QValued/DLSProbeCompactness.lean), [dls_metric_compactness](../../LeanGeometry/GMT/QValued/DLSMetricCompactness.lean) | Poincaré and Rellich for the zero-trace differences, then diagonal extraction, properness and uniform integrability. The conclusion is strong L² compactness in matching distance on each fixed-trace energy sublevel. |
| Authors’ errata §1, p. 1 and v4 (2.21) | [dls_weak_probe_closed](../../LeanGeometry/GMT/QValued/DLSWeakProbe.lean), [dls_energy_lsc](../../LeanGeometry/GMT/QValued/DLSLowerSemicontinuity.lean) | The common weak limit bounds are chosen before fixing a probe. The strong L² limit of an energy-bounded sequence is Sobolev and its energy is bounded by the liminf. No boundary condition enters this step. |
| Thm. 0.8, p. 4 | [dls_fixed_trace_compactness, dls_dirichlet_exists](../../LeanGeometry/GMT/QValued/DLSDirichlet.lean) | The limit has energy at most the liminf of the original sequence. An infimizing sequence gives a minimizer against every competitor of the same variational trace. |
| Def. 0.7 and Prop. 2.10 | [HasSobolevTrace, dls_sobolev_trace_exists](../../LeanGeometry/GMT/QValued/DLSBoundaryDirichlet.lean), [dls_boundary_reconstruction](../../LeanGeometry/GMT/QValued/DLSBoundaryReconstruction.lean#L99) | Boundary values use codimension-one Hausdorff measure on the frontier. The scalar traces determine a unique measurable boundary map up to a surface-null set. The L² statement keeps its original argument order. For general Lᵖ probes use [dls_boundary_reconstruction_all](../../LeanGeometry/GMT/QValued/DLSBoundaryReconstruction.lean#L69). |
| Prop. 4.5, (4.11), p. 59 | [HasSobolevTrace.metric_mean, HasSobolevTrace.lipschitz_trace](../../LeanGeometry/GMT/QValued/DLSMetricMeanTrace.lean) | Mean matching distance tends to zero at surface-a.e. point. Interior averages commute with every Lipschitz real test at the boundary. |
| Scalar inputs for Def. 0.7 | [IsDLSLipschitzDomain.scalarTraceExists, scalarTraceKernel](../../LeanGeometry/GMT/QValued/DLSSobolevTrace.lean) | Every real W¹,² function has an L² trace with vanishing mean absolute deviation. The zero-trace space is precisely the closure of compactly supported smooth functions. |
| Identification of the scalar trace | [dlsScalarTrace, dlsScalarTrace_unique, dls_sobolev_trace_iff_probes](../../LeanGeometry/GMT/QValued/DLSTraceOperator.lean) | The unique continuous linear extension of restriction agrees with interior averages. For each T, the scalar trace of G(f,T) equals G(a,T) surface-a.e. exactly as required by Def. 0.7. |
| Prop. 2.10 at p = 2 | [IsDLSLipschitzDomain.trace_exists, sameTrace_iff, trace_closed, trace_compactness](../../LeanGeometry/GMT/QValued/DLSTheorem08.lean) | Existence, uniqueness and sequential closedness of the prescribed boundary class. A uniform energy bound gives strong L² subsequential compactness in this class. |
| Prop. 2.11(i)–(ii) at p = q = 2 | [dls_isCompactOperator_valueL](../../LeanGeometry/GMT/QValued/DLSTraceRellich.lean), [IsDLSLipschitzDomain.rellich](../../LeanGeometry/GMT/QValued/DLSRellich.lean) | A uniform energy bound and a uniform L² bound on distance to one fixed configuration suffice for strong L² subsequential convergence without fixing traces. The limit energy is at most the liminf of the original energies. |
| Thm. 0.8, p. 4 | [IsDLSLipschitzDomain.minimizing_iff, dls_theorem_0_8, dls_dirichlet_of_trace](../../LeanGeometry/GMT/QValued/DLSTheorem08.lean) | The variational comparison class equals the class of all Sobolev maps with the same boundary trace. The comparison permits arbitrary a.e. representatives of the boundary data. |

### Scalar trace proof and checks

[Normal slices](../../LeanGeometry/GMT/QValued/DLSFlatSlices.lean) and
[cylinder differentiation](../../LeanGeometry/GMT/QValued/DLSTraceCylinder.lean)
give the [mean trace in a boundary chart](../../LeanGeometry/GMT/QValued/DLSChartMean.lean).
[Surface measure comparison](../../LeanGeometry/GMT/QValued/DLSTraceChartMeasure.lean)
transfers the exceptional sets. [Localization](../../LeanGeometry/GMT/QValued/DLSTraceLocalization.lean)
and [gluing](../../LeanGeometry/GMT/QValued/DLSTraceGluing.lean) globalize
the local results. [Density](../../LeanGeometry/GMT/QValued/DLSTraceDensity.lean)
and the [norm estimate](../../LeanGeometry/GMT/QValued/DLSTraceNorm.lean)
identify the classical bounded operator.

The [public API tests](../../test/LeanGeometryTests/QValuedTrace.lean) include
the nonconstant boundary value x ↦ ⟦x₁⟧ + ⟦x₂⟧ on the unit disk.
Run `lake env lean -DwarningAsError=true test/independent/QValuedAxioms.lean` after the build to
[audit the imported declarations](../../test/independent/QValuedAxioms.lean).

### A compactness correction

Proposition 2.11(iii), p. 25, and Remark 4.7, p. 60, assert compactness
at the critical Hölder exponent. For m = Q = 1 and p = 2 the functions
$f_k(x)=\min(kx,1/k)$ on (0,1), with k a positive integer, have derivative
squared integral 1. They converge uniformly to zero and have 1/2-Hölder
seminorm 1, so no subsequence converges in that Hölder norm.
[The counterexample](../../LeanGeometry/GMT/QValued/DLSEndpointCounterexample.lean)
covers both open and closed intervals. The
[corrected interval theorem](../../LeanGeometry/GMT/QValued/DLSSubcriticalCompactness.lean)
gives a single subsequence converging in every $C^{0,β}$ norm with 0 < β < 1/2
for W¹,²-bounded scalar functions in their continuous representatives on
[0,1]. The continuous endpoint estimate is retained. Theorem 0.8 above
uses strong L² compactness only.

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
Proposition 3.22. The planar classification and isolated singularity argument are tracked separately.

[Interval tests](../../test/LeanGeometryTests/QValuedInterval.lean) ·
[Variational and boundary tests](../../test/LeanGeometryTests/QValuedDirichlet.lean) ·
[Research log](../../docs/research-progress.md)

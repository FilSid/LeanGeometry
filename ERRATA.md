# Corrections and errata

[Mean curvature flow](#mean-curvature-flow) · [De Lellis and Spadaro](#de-lellis-and-spadaro) · [Hirsch](#hirsch) · [Tosatti and related work](#tosatti-and-related-work) · [Scope and conventions](#scope-and-conventions)

This index connects passages in specific editions to mathematical arguments, counterexamples and Lean proofs. The linked paper records give the detailed comparisons. Page numbers follow the cited copies.

- **Authors’ errata** refers to a published correction by the authors. We distinguish the correction from our implementation and any further restrictions.
- **Project findings** concern a stated reading of the text. A counterexample to a proof step leaves the theorem open unless it also satisfies the hypotheses and contradicts the conclusion.
- **Evidence** links to Lean for the indicated claim or to a written argument where formalization is incomplete. Checking a Lean statement and verifying its correspondence to a paper are separate tasks.

Only the De Lellis–Spadaro section below cites an authors’ errata sheet. We have no item-specific author confirmation on record for the other project findings. The five arXiv versions below agree with the [metadata snapshot consulted](https://github.com/tamnd/arxiv/tree/e8cb5df247e0be403f5989ce429cca249ead7178/metadata). We relied on the existing project comparisons for the texts and errata sheet. Later revisions and author responses could not all be checked. Please cite the version and passage when discussing a finding or [contributing a correction](CONTRIBUTING.md).

## Mean curvature flow

### Ilmanen

Tom Ilmanen, [*Singularities of Mean Curvature Flow of Surfaces*](https://arxiv.org/pdf/2601.21133v1#page=6), 1995 Preliminary Version, **Theorem 3, p. 6, (10)**.

**Project counterexample to the printed range.** Consider the flat open disk cut out by the ball of radius $R=2$ centered on its plane. The inclusion is proper into the open ball. Both curvature terms and the genus vanish. The area ratio and the number of components meeting the unit ball are both one. With $\varepsilon=13$, the inequality would give

$$
0\le -8\pi + \frac{96\pi}{13}=-\frac{8\pi}{13}.
$$

**Scope of the formalization.** Keep the parameter error separate from the area bound. The definition of $D'$ below (10) uses $1\le s\le R$. The [Lean definition](LeanGeometry/Ilmanen1995/RelativeExtendedCurvature.lean#L23-L26) uses $0\lt s\le R$, so the supremum may be larger. Both give one on this disk. The proof uses the [capped Euler genus](docs/research-progress.md#equation-9-and-capped-genus) defined through compact subsurfaces.

To see the difference in the two suprema, take a sphere of radius $1/2$ centered at the origin in $B_2(0)$. Its area is $\pi$. The concentric open ball of radius $s$ contains none of the sphere for $s\le 1/2$ and all of it for $s\gt 1/2$. Thus the ratio is $1/s^2$ above $1/2$. Its maximum on $[1,2]$ is $1$, while its supremum on $(0,2]$ is $4$. This calculation distinguishes the bounds and leaves the estimate with the smaller range of radii open.

**Proved parameter range for this version.** Taking $0\lt \varepsilon\le 1$ preserves the constants and component term. The [comparison on the inner ball](LeanGeometry/Ilmanen1995/WeightedSliceCurvature.lean#L300-L304) uses $1-\varepsilon\ge 0$. This sufficient range carries no sharpness claim. The [paper index](papers/Ilmanen1995/README.md) links the reviewed theorem and PR. The disk and sphere calculations above are on paper. The [Lean clients](test/LeanGeometryTests/IlmanenSmoothImmersion.lean#L126-L156) test the corrected theorem on the disk and the empty surface.

**Readings used in work toward Theorem 1.** These are local choices in an unfinished argument. See the [blow-up notes](docs/research-progress.md#2026-12-15--ilmanen-r54-tangent-planes-for-rectifiable-limits-and-spatial-first-variation-in-theorem-1), [threshold discussion](docs/research-progress.md#mathematical-statements-and-source-coverage), [Gaussian test](docs/research-progress.md#scope-and-parameters) and [area bounds](docs/research-progress.md#source-passages).

| Passage | Reason for the project reading |
| --- | --- |
| p. 11, tangent measure | Dilate the test set as on p. 14. For surfaces [use](LeanGeometry/Ilmanen1995/ParabolicMeasure.lean#L41-L45) $r^{-2}\mu(x+rA)$ so a centered plane has constant rescaled mass. |
| p. 15 (c) | Pair the kernel at time $t$ with the slice at $t\lt 0$, as in the proof. At [time −1](LeanGeometry/Ilmanen1995/GaussianBlowupDensity.lean#L53-L62) both prescriptions agree. |
| pp. 21–22 | Divide mass by [πr²](LeanGeometry/Ilmanen1995/RectifiableLowDefectLimit.lean#L95-L97) to give a plane density one. Take [times tending to −1](LeanGeometry/Ilmanen1995/GaussianBlowupSelection.lean#L35-L42) in the window on p. 22. |
| p. 22, (22) | An atom below a fixed threshold can exceed ε² for smaller ε. Select the [exceptional set for each ε](LeanGeometry/Ilmanen1995/ClosedDiscreteConcentration.lean#L59-L72) at threshold ε². |
| p. 23 | For actual area the [upper bound](LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean#L58-L62) π(1+η)ρ² includes a unit plane of area πρ². |

### Huisken

Gerhard Huisken, [*Asymptotic behavior for singularities of the mean curvature flow*](https://doi.org/10.4310/jdg/1214444099), JDG 31 (1990), **Corollary 3.2, p. 289**.
Two editorial readings in the [statement audit](docs/research-progress.md#frozen-statements-for-huiskens-monotonicity-formulas-31-and-32) preserve the mathematical identity. Read the evolution reference as (4) on p. 287, since (3) defines the change of variables. On the left integrate over $\widetilde M_s$, consistently with the differentiation variable and area element. See the [rescaled formula and its application](papers/Huisken1990/README.md).

## De Lellis and Spadaro

Camillo De Lellis and Emanuele Nunzio Spadaro, [*Q-valued functions revisited*](https://arxiv.org/abs/0803.0060v4), arXiv:0803.0060v4. See also the [published memoir](https://doi.org/10.1090/S0065-9266-10-00607-1).
The [source map](papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md#source-map) and [numbered checklist](papers/DeLellisSpadaro-QValuedFunctionsRevisited/Checklist.md) give the declaration names, clients and audit scope. Full independent comparison of every row remains open.

### Authors’ errata

The Euclidean approximation, embedding and trace results below use bounded Lipschitz open sets. [Traces](LeanGeometry/GMT/QValued/DLSMetricTraceAll.lean#L94) are unique up to surface-null sets.

The first references in the table are to the [authors’ errata](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Errata_memo3.pdf), as identified in the project records. The right column describes the Lean treatment, including further work by the project.

| Passage | Reason and Lean treatment |
|---|---|
| §1, Lemma 1.1, p. 1. Thm. 0.8 and (2.21) | A bound depending on the distance probe would not give the common Sobolev majorant. [Choose weak limits of the majorants first](LeanGeometry/GMT/QValued/DLSLowerSemicontinuity.lean#L75), then fix the probe. [The bound passes to weak L² limits](LeanGeometry/GMT/QValued/DLSErrataWeakLimit.lean#L38), giving lower semicontinuity. |
| §2.1, pp. 1–2. Lemma 3.7, pp. 36–37 | [Equal inputs](LeanGeometry/GMT/QValued/HirschRetraction.lean#L285) would require 0 < 0. Even [5/4 and 7/4](LeanGeometry/GMT/QValued/HirschRetraction.lean#L296) keep their distance under the [old taper at radius one](LeanGeometry/GMT/QValued/HirschRadial.lean#L24). The [wider annulus](LeanGeometry/GMT/QValued/HirschRetraction.lean#L360) gives [uniform contraction](LeanGeometry/GMT/QValued/HirschRetraction.lean#L468) for 0 < 8r < s(T). One map works for every ε > 0, with a factor below one depending on ε when the first point is at distance ≥ r+ε. The project [strengthens this to 0 < 4r < s(T)](LeanGeometry/GMT/QValued/HirschRetraction.lean#L457), including infinite separation. [Strict shortening](LeanGeometry/GMT/QValued/HirschRetraction.lean#L251) requires distinct inputs. The [maximum principle](LeanGeometry/GMT/QValued/DLSMaximumPrinciple.lean#L102) uses uniform contraction and a scalar excess estimate. |
| §3, pp. 3–6. Lemma 4.12, pp. 64–68 | The original extension argument applies a cube construction to noncubical cells. Lean proves [E.1](LeanGeometry/GMT/QValued/DLSIntrinsicCylinder.lean#L45) for any bounded open base and positive height. [E.2](LeanGeometry/GMT/QValued/DLSCubeFilling.lean#L44) bounds filling energy by a constant times side length times boundary energy in dimensions ≥ 2. See the project restriction below. A [separate intrinsic proof](LeanGeometry/GMT/QValued/DLSIntrinsicInterpolation.lean#L67) bypasses both lemmas. [Annular interpolation](LeanGeometry/GMT/QValued/DLSLineAndHigher.lean#L53) holds for all positive dimensions and 0 < ε < 1. |
| §4 (12), (13). (3.42), (3.47) | For a continuous Dirichlet minimizer on a bounded open set, take an interval of positive height. The [log derivative of normalized height](LeanGeometry/GMT/QValued/DLSFrequencyGrowth.lean#L50) is 2I(s)/s at the running radius s. For the [identity map](LeanGeometry/GMT/QValued/DLSFrequencyExamples.lean#L160) the derivative varies as 2/s. The [frequency derivative](LeanGeometry/GMT/QValued/DLSFrequency.lean#L40) has factor two, giving 2r(NH−D²)/H² almost everywhere, with N the integral of squared normal derivatives. |
| §4 (14), p. 7. Lemma 3.23(b) | [Common harmonic translations](LeanGeometry/GMT/QValued/DLSBarycenter.lean#L96) must belong to W¹,² on the bounded Lipschitz open set. On the disk of radius one about 1, [z⁻³](LeanGeometry/GMT/QValued/DLSHarmonicCounterexample.lean#L114) is harmonic and its norm is not integrable. |
| §4 (27). (4.13) | [Proposition 4.6](LeanGeometry/GMT/QValued/DLSRellichGeneral.lean#L53) permits dependence on p. For 1 ≤ p < m the embedding is continuous up to the Sobolev exponent and compact for smaller q ≥ 1. At p = m compactness holds for every finite q ≥ 1. |

### Project checks of v4 and the errata

These Lean results test explicit interpretations of the indicated passages. Where attribution of a formula change is uncertain, the entry describes just the calculation. In particular the [historical notes](docs/research-progress.md#2026-12-12--dls-first-variation-spherical-integrals-and-frequency) also mention item (9) in the final list of errata. This is distinct from equation (9) in E.2. Its precise correspondence needs verification.

| Passage | What is proved or fails |
|---|---|
| Props. 1.12(ii), 2.8, (1.16) | The [strong](LeanGeometry/GMT/QValued/DLSChainRule.lean#L132) and [approximate](LeanGeometry/GMT/QValued/DLSApproxDiffChainRule.lean#L31) target chain rules require the resulting first derivatives to agree wherever the output sheets coincide. Applying (x,t) ↦ xt to constant sheets 0 and 1 gives [crossing slopes](LeanGeometry/GMT/QValued/DLSChainRule.lean#L184) at zero and [no approximate derivative](LeanGeometry/GMT/QValued/DLSApproxDiffChainRule.lean#L86) there. |
| Props. 2.5, 4.4, (2.9), (4.6) | Constants 0 and 1 on [two short separated intervals](LeanGeometry/GMT/QValued/DLSApproxCounterexample.lean#L149) have zero gradient, yet a Lipschitz bound of two forces disagreement on a whole component. At Lip ≤ λ, [a coefficient uniform in p fails](LeanGeometry/GMT/QValued/DLSApproxCounterexample.lean#L165) on general bounded Lipschitz open sets. Lean uses [4ᵐ Cᵖ for finite p](LeanGeometry/GMT/QValued/DLSApproxOpen.lean#L141). The [gradient-only bound](LeanGeometry/GMT/QValued/DLSApprox.lean#L31) uses connectedness and Lip ≤ Cλ. |
| Def. 2.9, Props. 2.10 and 4.5, pp. 25, 59 | For a sequence and limit in W¹,ᵖ under the paper’s [Lᵖ convergence and uniform Lᵖ gradient bound](LeanGeometry/GMT/QValued/DLSWeakTrace.lean#L27), [fixed trace at class exponent q](LeanGeometry/GMT/QValued/DLSWeakTraceExponent.lean#L38) passes to the limit for p > 1 and 1 ≤ q ≤ p. Thus the [printed W¹,² class](LeanGeometry/GMT/QValued/DLSWeakTraceExponent.lean#L53) is closed for p ≥ 2. At [p = 1](LeanGeometry/GMT/QValued/DLSTraceCounterexample.lean#L138), max(1−kx,0) on (0,2) loses its trace at zero. At [p = 4/3](LeanGeometry/GMT/QValued/DLSMixedTrace.lean#L288), cutoffs of ‖x‖^(1/3) on (−1,1) keep trace 1 but lose finite quadratic energy. These failures concern closure. Existence and uniqueness of traces still hold for 1 ≤ p ≤ ∞. |
| Prop. 2.11(iii), Remark 4.7, pp. 25, 60 | For m < p ≤ ∞, retain the [estimate at α = 1−m/p](LeanGeometry/GMT/QValued/DLSEmbedCompact.lean#L75). For continuous representatives of a bounded W¹,ᵖ sequence, one subsequence converges uniformly and [at every 0 < β < α after 1-Lipschitz tests](LeanGeometry/GMT/QValued/DLSEmbedCompact.lean#L116). The [functions min(kx,1/k)](LeanGeometry/GMT/QValued/DLSEndpointCounterexample.lean#L279) on (0,1) tend uniformly to zero with energy one and 1/2-Hölder seminorm one. |
| Props. 2.12 and 4.9, (2.11), (4.16) | For 1 ≤ p < m use a connected Lipschitz domain. Assume [compact closure](LeanGeometry/GMT/QValued/DLSPoincareRiemannian.lean#L140), which follows from [boundedness in a proper metric](LeanGeometry/GMT/QValued/DLSPoincareProper.lean#L30). If bounded means only finite intrinsic diameter and the ambient manifold may be incomplete, the [flat cusp](LeanGeometry/GMT/QValued/DLSPoincareCounterexample.lean#L76) 0 < x < 1, ‖y‖ < x³ as its own ambient manifold has empty relative boundary. The sheet x⁻² belongs to W¹,¹ and has infinite squared distance integral to every constant. |
| Props. 2.14 and 4.8, (4.15) | [Growth at each center for almost every admissible radius](LeanGeometry/GMT/QValued/DLSMorrey.lean#L158) gives an interior estimate with [C(m,α,δ)](LeanGeometry/GMT/QValued/DLSMorrey.lean#L111). [Truncated radial powers](LeanGeometry/GMT/QValued/DLSMorreyExponent.lean#L193) rule out uniformity as α ↓ 0. An [off-center cone](LeanGeometry/GMT/QValued/DLSMorreyCounterexample.lean#L133) rules out growth on concentric balls alone. |
| Prop. 3.6, (3.12)–(3.13) | [Splitting](LeanGeometry/GMT/QValued/DLSSobolevSplitting.lean#L119) needs Q ≥ 2. [A constant single sheet](LeanGeometry/GMT/QValued/DLSIntervalSplitting.lean#L106) satisfies the boundary bound but cannot split into two positive multiplicities. Weak inequalities alone leave no strict margin. [Strict clustering](LeanGeometry/GMT/QValued/DLSDecompositionRadius.lean#L95) gives 8r < s(S) at the original coefficient for noncollapsed centers. |
| Thm. 3.9 | [At m = 2 and Q = 1](LeanGeometry/GMT/QValued/DLSUniformComparison.lean#L62) the prescribed 1/Q equals 1, so [include the Lipschitz endpoint](LeanGeometry/GMT/QValued/DLSUniformComparison.lean#L108). |
| Prop. 3.10, (3.19), and errata E.2, (9), p. 4 | [Unequal endpoint data](LeanGeometry/GMT/QValued/DLSCubeLineCounterexample.lean#L128) on an interval have zero boundary energy. Every extension with that trace has positive energy. This [also prevents extending (3.19) to the line](LeanGeometry/GMT/QValued/DLSCubeLineCounterexample.lean#L138). Keep the [planar factor Q](LeanGeometry/GMT/QValued/DLSComplexPlanarBall.lean#L122) and for [m ≥ 3 a constant below 1/(m−2)](LeanGeometry/GMT/QValued/DLSUniformComparison.lean#L51). |
| (3.22), (3.41) | In the plane [D′ = 2Dₜₐₙ almost everywhere](LeanGeometry/GMT/QValued/DLSStationarity.lean#L100). The identity map disproves [the half factor](LeanGeometry/GMT/QValued/DLSFrequencyExamples.lean#L113) on almost every radius in (0,2) and [the unnormalized scaling](LeanGeometry/GMT/QValued/DLSFrequencyExamples.lean#L141) at outer radius 2. Multiply the [outer trace](LeanGeometry/GMT/QValued/DLSHomogeneityTrace.lean#L120) by $(r/\rho)^\alpha$ at all positive interior radii for almost every direction, for a continuous minimizer with constant frequency and positive height, center zero and outer radius ρ. |
| Thm. 3.15, p. 45 | A [nonzero constant](LeanGeometry/GMT/QValued/DLSFrequencyExamples.lean#L32) has positive height and zero frequency. For a continuous minimizer on a bounded open set, either the map vanishes near the center or its frequency is [nonnegative, nondecreasing and absolutely continuous up to both endpoints](LeanGeometry/GMT/QValued/DLSFrequencyClosed.lean#L102) using the limit at zero and trace at the outer sphere. |
| Prop. 4.3, (4.5) | [Take the norm of the assembled function](LeanGeometry/GMT/QValued/DLSIntrinsicMetricPartition.lean#L54) and then the supremum over finite measurable selections. On [two singleton cells](LeanGeometry/GMT/QValued/DLSIntrinsicMetricPartition.lean#L99) at p = 2 the sum of norms is 2 but the total norm is √2. |
| Prop. 5.2, (5.6), p. 71 | A [translated planar identity](LeanGeometry/GMT/QValued/DLSRateCounterexample.lean#L64) has positive total energy and zero limiting frequency. For a continuous planar minimizer of positive energy with outer boundary values given by its trace, [the three rates hold](LeanGeometry/GMT/QValued/DLSRateZero.lean#L172) with D₀ = αH₀ ≥ 0, H₀ > 0 and D₀ > 0 exactly when the center is Q copies of zero. [Theorem 5.3](LeanGeometry/GMT/QValued/DLSRateTangent.lean#L103) uses a zero center and positive total energy. |

**Conventions.** In (3.44) subtract m−2 in ℝ to get rD(r) in dimension one. The project uses angular or radial coordinates for sphere and cube boundary energies and local frames for manifold estimates. Equivalence with independent atlas definitions remains unproved. These are conventions and review limits.

## Hirsch

[Jonas Hirsch, *Boundary regularity of Dirichlet minimizing Q-valued functions*, arXiv:1402.2559v1](https://arxiv.org/abs/1402.2559v1), Appendix B, p. 46, as cited by the Lean file. Hirsch’s separation is zero on a collapsed tuple, whereas DLS uses infinity. In B.4 [the strict bound on a collapsed tuple](LeanGeometry/GMT/QValued/HirschSeparation.lean#L103) requires 0 < 0. [At ε = Q = 2](LeanGeometry/GMT/QValued/HirschSeparation.lean#L147) the suggested coefficient $\varepsilon^Q 3^{4-Q^2}$ gives 4 on support {0,1}, while the candidate support is contained in {0,1} so separation is at most one. [Lean supplies a positive coefficient at positive diameter for every ε > 0](LeanGeometry/GMT/QValued/HirschClustering.lean#L178) and [weak inequalities at zero diameter with S = T](LeanGeometry/GMT/QValued/HirschClustering.lean#L190). In B.5(ii), [equal inputs](LeanGeometry/GMT/QValued/HirschSeparation.lean#L114) preclude strict shortening. [Use distinct inputs with 0 < 4r < sep(T)](LeanGeometry/GMT/QValued/HirschRetraction.lean#L238) with one input outside the closed ball. These auxiliary project results are outside the DLS checklist.

## Tosatti and related work

Valentino Tosatti, [*KAWA lecture notes on the Kähler–Ricci flow*](https://arxiv.org/abs/1508.04823v5), v5, 23 May 2019. Pages and TeX lines refer to [that preprint](https://arxiv.org/src/1508.04823v5), independently of [journal pagination](https://doi.org/10.5802/afst.1571). The version note mentions unspecified typographical corrections.

The [detailed project analysis](papers/Tosatti-KAWA/docs/Errata.md) gives the derivations and proposed repairs. The [independent statement review](papers/Tosatti-KAWA/docs/IndependentReview.md) covers Lemma 2.1 and Proposition 6.4. The [checklist](papers/Tosatti-KAWA/docs/Checklist.md), [passage records](papers/Tosatti-KAWA/docs/progress.tsv) and [verification notes](papers/Tosatti-KAWA/docs/Verification.md) distinguish proved statements, partial results and remaining work. The following are project findings. A verified matrix or metric example establishes only the indicated step. Independent source review of the entire lecture series remains open.

### Collapse and varying curves

**Theorem 5.23, pp. 72–73, (5.67).** Uniform convergence of metrics to a degenerate pullback does not control the background lengths of a varying family of minimizing paths. On a product of circles over the first circle, take $a=(1+t)^{-1}$ and consider

$$
g_t=(dx+a\thinspace dy)^2+a^4\thinspace dy^2.
$$

The tensors converge to $dx^2$. Winding in the second factor makes travel in the first arbitrarily cheap, even with connected fibers. The [flat quotient](papers/Tosatti-KAWA/LeanWorkspace/KAWA/LengthComparison.lean#L88) collapses to a point and cannot converge to the base circle in Gromov–Hausdorff distance. The [smooth torus argument](papers/Tosatti-KAWA/docs/Errata.md#3-theorem-523-fails-even-on-a-product-bundle-with-connected-fibers) is written out. Identifying the Riemannian distance of the descended metric with the quotient distance remains to be formalized.

The [proposed sufficient conditions](papers/Tosatti-KAWA/docs/Errata.md#iv-a-sufficient-geometric-criterion-proposed-by-the-project) include connected fibers and a lower bound $g_t\ge (1-\eta_t)^2\pi^*g_B$ with $\eta_t\to 0$. Lean checks an [abstract path criterion](papers/Tosatti-KAWA/LeanWorkspace/KAWA/LengthComparison.lean#L26). Its geometric application to the flow remains conditional.
The project flags the same varying-path inference in Tosatti, Weinkove and Yang, [*Collapsing of the Chern–Ricci flow on elliptic surfaces*, Lemma 9.1, (9.5), pp. 42–43](https://arxiv.org/pdf/1302.6545v2#page=42). This observation concerns the v2 argument. It does not refute the flow-specific conclusions.

### Hypotheses, normalization and time ranges

| Passage in v5 | Issue, evidence and proposed reading |
| --- | --- |
| Lemma 2.1, p. 4 | Uniqueness of potentials up to a single constant depends on connectedness. A [two-point example](papers/Tosatti-KAWA/QinBridge/KawaQin/Disconnected.lean#L52) permits different constants. [Use one per component](papers/Tosatti-KAWA/QinBridge/KawaQin/Potential.lean#L45-L72). For a fixed exact real (1,1)-form on a compact Kähler manifold, every pair of potentials differs by a global constant exactly when the manifold is preconnected. |
| pp. 5, 8 | Positivity on a [point](papers/Tosatti-KAWA/LeanWorkspace/KAWA/Boundary.lean#L12) is vacuous. [Disjointness of the Kähler cone and its negative](papers/Tosatti-KAWA/LeanWorkspace/KAWA/KahlerClass.lean#L94) needs nonemptiness and positive dimension. If the empty set counts as irreducible, [its singular locus cannot be a proper subset](papers/Tosatti-KAWA/LeanWorkspace/KAWA/AnalyticEquivalence.lean#L92-L108). Specify the nonempty convention. |
| Section 4, pp. 27–30, lines 884, 902, 928–930, 1002 | The Ricci form already represents $2\pi c_1(X)$. An extra $2\pi$ overshoots the [finite cohomological endpoint](papers/Tosatti-KAWA/LeanWorkspace/KAWA/RicciNormalization.lean#L50). Use $\omega_0-T\operatorname{Ric}(\omega_0)$ as on p. 33. Lean checks the [background obstruction and interpolation](papers/Tosatti-KAWA/LeanWorkspace/KAWA/FiniteBackground.lean). Local smooth convergence in 4.3 remains to be formalized here. |
| Conjecture 4.19, p. 37 | A shrinking sphere starts with positive diameter. For extinction take the [limit from below at the final time](papers/Tosatti-KAWA/docs/Errata.md#2-the-limiting-endpoint-in-conjecture-419). This is a proposed reading of a conjecture. |
| Conjectures 6.2–6.3, pp. 77–79 | Division by time fails at zero. A static elliptic curve has unbounded rescaled diameter near zero. Positive initial volume excludes an upper bound $Ct^k$ for positive integer $k$ down to zero. Use $t\ge 1$ or $1+t$. The [volume obstruction](papers/Tosatti-KAWA/QinBridge/KawaQin/CanonicalGrowth.lean#L59) and [growth laws](papers/Tosatti-KAWA/QinBridge/KawaQin/NumericalDimension.lean#L139) concern numerical dimension for a given immortal flow on a nonempty compact Kähler manifold. Identification with Kodaira dimension is a separate question. The curve example is on paper. |

### Proof steps and formulae

| Passage in v5 | Scope of the repair |
| --- | --- |
| Theorem 3.5, pp. 14–15 | Translation can fail to be norm continuous in the full Hölder space. Shifting a positive-part power of exponent β leaves a Hölder quotient of one. Lean verifies [the obstruction and a stronger regularity argument](papers/Tosatti-KAWA/LeanWorkspace/KAWA/HolderShift.lean#L99) and [chart Hölder estimates for shifted trial residuals](papers/Tosatti-KAWA/LeanWorkspace/KAWA/ShiftJets.lean#L489). Short-time existence remains open here. |
| Lemma 3.7, p. 18 | Rescaling the reference volume can make the proposed upper barrier constant nonpositive. [Use a positive bound on the absolute log ratio](papers/Tosatti-KAWA/LeanWorkspace/KAWA/PotentialBound.lean#L73-L90). |
| pp. 31, 34, (4.4) and Proposition 4.15 | Beyond $T$, $t\varepsilon/T$ may exceed the lower bound. [Shrink the interval and halve the bound](papers/Tosatti-KAWA/LeanWorkspace/KAWA/BarrierHessian.lean#L67). When $\nu\gt 1$, multiplying by $1-\nu$ reverses inequalities. [Use the smaller of 1 and ν](papers/Tosatti-KAWA/LeanWorkspace/KAWA/WeightedBarrier.lean#L103) with normalized nonpositive potential. The [application](papers/Tosatti-KAWA/LeanWorkspace/KAWA/SingularApplication.lean#L95) assumes a barrier. |
| p. 41, lines 1357–1360 | Three unit eigenvalues give the impossible $3\le 3/2$. In the scalar bound raise the inverse sum to $n-1$. [Counterexample, corrected scalar inequality and matrix proof](papers/Tosatti-KAWA/LeanWorkspace/KAWA/TraceDet.lean#L87-L151). |
| Lemma 5.13, p. 59 | Use fiber degree $n-m$ in the denominator and exponent $m$ in the trace bound. With $m=1$ the spectrum $(1,0,0)$ would give $1/3\le1/9$. Lean covers the [symmetric polynomial step](papers/Tosatti-KAWA/LeanWorkspace/KAWA/WedgeSpectrum.lean#L38-L61). |
| Theorem 5.17, (5.46) | A vertical block of the inverse can differ from the inverse fiber block. [Block examples](papers/Tosatti-KAWA/LeanWorkspace/KAWA/VerticalFamily.lean#L125) have ambient vertical trace two and fiber trace one. Account for the Schur complement and retain the outer exponential factor. The flow estimate remains to be formalized here. |
| Theorem 5.22, pp. 68–71 | Use fiber dimension $d=n-m$ in the trace estimate. With $d=m=1$ the matrix $[2]$ obeys the larger ambient bound but stays away from the identity. Lean verifies the [matrix argument](papers/Tosatti-KAWA/LeanWorkspace/KAWA/MatrixApplication.lean#L43). |

The [further readings](papers/Tosatti-KAWA/docs/Errata.md#5-other-details-needing-proof-or-verification) cover transport in Hölder norms, finite time cylinders and initial comparison, determinant versus conormal frames, Serre duality, combining error exponents, inverse scaling and compact lifts. The [passage records](papers/Tosatti-KAWA/docs/progress.tsv) also flag the interpretation of the logarithm for powers without sections. Treat unresolved comparisons as questions.

## Scope and conventions

- The [half-plane edge](test/LeanGeometryTests/HalfPlaneTangent.lean) cautions against replacing a unit blow-up by a pointwise cone condition. It does not contradict an almost-everywhere result.
- The [trace and averaged mean curvature vectors](LeanGeometry/Bridges/Immersion/MeanCurvature.lean) use different normalizations. Conversion for the same geometric data leaves comparisons between different geometric constructions open.
- The [open steps toward smooth flows inducing Brakke flows](papers/GMT-stack/README.md#local-brakke-flow) describe the reach of the current library. An extra hypothesis in a Lean proof alone gives no evidence of an error in the literature.

[Back to LeanGeometry](README.md)

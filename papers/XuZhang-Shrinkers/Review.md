# Independent mathematical review

The [SZ106 review](Reviews/sz04/BoundedExtension.md) covers the last Lean
change `d39c433f` on the collaborator's `handoff/xuzhang`. See the
[local verification](SZ106Pause.md#integration-on-the-research-branch), [review ledger](#local-reviews-from-handoff-base),
the [earlier ledger](#resumption-from-b169b3d3) and the
[direct product assessment](#direct-product-at-6ed87c0c).
Earlier judgments retain their original scope. All four claims are unfrozen.

## Local reviews from handoff-base

The [23 independent reviews](Reviews/sz04) cover the local results from
SZ81 through SZ106. The [roadmap](Roadmap.md#local-results-on-overlaps)
records the individual applications. At the pause the lead reran all 23
independent clients against the same last Lean revision. Each review
retains its stated hypotheses and the limits of its own source comparison.

The [weak formula](Reviews/sz04/FiniteRicciFormula.md) and the
[cutoff limits](Reviews/sz04/OrdinaryCutoffs.md) apply to specified
pairings. The [analytic descent](Reviews/sz04/OrbitDescent.md) and
[bounded extension](Reviews/sz04/BoundedExtension.md) concern scalar
germs. Normality and the identification with ordinary currents remain
open. No endpoint has received final acceptance.

## Earlier source review

**Revision** `b0434b083ccb1f2ca25cb87f373282e3dd2c2f94`
**Reviewer** `source_review`

I recorded the [source expectations](Expectations.md) for Xu and Zhang’s supplied manuscript before seeing the proposed declarations or any prior verdict. I did not write or fix the results. I reviewed the intermediate claims at `c051b2ef`, `ad12ca56`, `979373d4`, `76d3a096` and `04470f1f`. Their modules and individual clients are unchanged at the revision above, where I also reviewed `ConeRigidity` and `RealProduct`.

**Verdict.** The 29 modules pass mathematical review for their stated supporting results. All four main statements remain open. The article index correctly keeps them unfrozen.

- **Theorem 1.2.** The smooth shrinker definition ties completeness to the given form’s length metric and uses its actual gradient and Ricci form. The density, spectral and horizontal results still need the geometric fibration, positivity, rescaling limits, regularity and Bochner identities. No global holomorphic isometric splitting and compact immersed fiber have been constructed from the source inputs. Given these, the compactness, slice and Ricci arguments recover a compact shrinking factor at the original scale.
- **Corollary 1.3.** Positive definite Ricci at a single point excludes every positive-dimensional Gaussian block. The compactness proof still requires the splitting from 1.2.
- **Corollary 1.4.** The backward argument assumes both evolution identities. Deriving them from constant scalar curvature and obtaining the splitting remain open. Given the splitting and compact factor, the complex trace argument proves the Einstein equation. The real product uses the same factor and the unit Euclidean pairing in dimension 2k, the trivial-group case of rigidity.
- **Theorem 1.5.** On the regular locus one normalization supplies Ricci vanishing, homogeneity and a radial homeomorphism. The warped metric formula uses that same shift and additional flow differentiability. The polarized Fano cone and singular shrinker data must still yield the invariant potential, flow, vertex bounds and weak integration identity. Extending proportional measures assumes the weighted equality and null complement. The global pluripotential equation remains open.

The smooth predicate leaves connectedness separate. Scalar curvature uses complex trace. The mixed mass bound assumes a tested identity, and geometric use must justify the fiber integrals because Lean assigns zero to nonintegrable Bochner integrals.

I reran the 29 registered clients together under strict Lean options, including an independent test of the real metric pairing and Einstein equation with common witnesses. All 83 public declarations reported only `propext`, `Classical.choice` and `Quot.sound`. This focused check is separate from the whole-library audit and CI.

## Flow variation addendum

**Revision** `41075170798357c5ed7378e1b75fbb74ac7a973b`
**Reviewer** `source_review`

I recorded the expected variation formulas before inspecting the extension. `FlowVariation`, `GradientVariation`, `GradientPullback` and the revised `ShrinkerEvolution` pass review for their supporting claims.

This updates the Corollary 1.4 assessment. Given the shrinker equation at positive scale, the identity |∇f|² = 2af − c and a global holomorphic gradient flow with joint C² regularity, the proof now derives both evolution identities. It differentiates both transported vectors, checks that the pairing is independent of the target chart and obtains nonnegative Ricci curvature on every complex line by the backward limit. Deriving the Hamilton identity and constructing the required flow from the constant-scalar shrinker hypotheses remain open, as does the splitting. All four main results remain pending.

I reran all 32 registered clients together under strict Lean options and independently used the Ricci bound to obtain ddᶜf ≤ aω. All 87 public declarations reported only `propext`, `Classical.choice` and `Quot.sound`.

## Local variation and Hamilton identity

**Revision** `05bf38c5c94d53529fa0b5ffbbfecc66b56c2c22`
**Reviewer** `source_review`

I recorded the criteria for a local proof of Ricci nonnegativity before inspecting this extension. The proposed trace method is an alternative to the flow argument in Corollary 1.4.

`GradientCartan` proves that the gradient varies the Kähler form by twice ddᶜf and its rotation preserves the form infinitesimally. `VolumeVariation` has the correct two Jacobian terms even for a degenerate form. Its logarithmic determinant formula uses a positive form. `HamiltonLocal` proves vanishing of a derivative under a rotated identity with a holomorphic correction. At this revision one still has to supply the geometric inputs, derive Ricci invariance and use the actual Ricci endomorphism to prove nonnegativity. All four main results remain pending.

These supporting claims pass review. I reran all three registered clients together under strict Lean options and independently obtained the metric variation with right side 2(aA − B) for the shrinker's own metric A and Ricci matrix B. The seven public results reported only `propext`, `Classical.choice` and `Quot.sound`.

## Hamilton identity and Ricci traces

**Revision** `35bef7a08bfac01ab198cedf66d4f9660df7d80c`
**Reviewer** `source_review`

`HamiltonLocal` and `Hamilton` establish the conserved quantity |∇f|² + 2S − 2af on a preconnected manifold, where S is the complex scalar. This proves the affine identity needed for Corollary 1.4 with arbitrary additive normalization of f. It requires no flow.

`RicciEndomorphism`, `RicciTracePowers` and `RicciMoments` pass review for the proposed local argument. The commutator has the correct sign. The trace recurrence works even at critical points. The proof of semipositivity uses the Hermitian residual BA⁻¹B − aB, avoiding any assumption that A⁻¹B is Hermitian in Euclidean coordinates. Applying this to the given shrinker still requires infinitesimal Ricci invariance and propagation from constant scalar to the required power traces. All four main statements remain open.

I reran the five registered clients together under strict Lean options. Additional tests covered the energy difference between two points, the trace recurrence at zero velocity and the reverse implication of the local equivalence. That last direction still lacks a registered application at this revision. All eight public declarations reported only `propext`, `Classical.choice` and `Quot.sound`.

## Ricci sign and singular cutoffs

**Revision** `498a1ba0d339e09805e0e2dee8ecb9236fe8819f`
**Reviewer** `source_review`

The Ricci sign step of Corollary 1.4 passes review. On a preconnected Kähler–Ricci shrinker of positive scale a, constant scalar curvature alone gives nonnegative Ricci on every complex line. `RicciInvariant` uses the reverse implication of the local Hamilton equivalence, resolving the earlier application gap. `RicciSign` obtains P² = aP for the actual Ricci endomorphism by propagating constant trace through the fourth power. No flow or prior curvature sign is assumed. Rigidity still requires the global splitting in Theorem 1.2.

For Theorem 1.5, `ConeContraction` proves backward convergence to the vertex and bounds uniform on compact sets given a flow and positive homogeneous coordinates inducing the topology. `ConeCutoff` obtains local integrability by Fatou’s lemma and removes the cutoff error from tested identities. The geometric flow and coordinates, invariant potential, singular cutoffs, weighted integration by parts and global pluripotential conclusion remain to be established from the source data. All four main statements remain pending.

I reran the 11 clients added since `41075170` together under strict Lean options. An independent client obtained the sign, vanishing on the gradient and ddᶜf ≤ aω from constancy of twice the complex scalar. The 26 public declarations reported only `propext`, `Classical.choice` and `Quot.sound`.

## Regular-locus drift and product tests

**Revision** `901d4e16a9c46f18c8c2d25263094122198d9a7b`
**Reviewer** `source_review`

The supporting results pass mathematical review. The real metric and scaled gradient use the given form without assuming completeness or compactness. The coordinate divergence has the correct factor of two and the derivative of the multiplier. The drift subtracts the mixed gradient pairing. On a preconnected regular locus, given an invariant potential φ and the holomorphic soliton gradient, Hamilton’s identity gives constant drift of φ − f. Its constant is 2n − κ − 2c when Δ_f f = κ − 2f and ∇f(φ) = 2(f + c). This calculation does not identify κ with an algebraic volume character.

Smooth product tests suffice for the regular-locus rigidity argument. The cutoff estimates prove integrability and remove the error assuming local energy, sublevel bounds, cutoffs and tested identities. At this revision the divergence calculation still needs integration against the actual weighted volume. Deriving the singular cutoffs and their applications, constructing the potential and flow, and proving the global pluripotential conclusion remain open. All four main results are pending.

All 50 registered shrinker clients passed together under strict Lean options, along with the four previous versions of changed clients, including the C¹ applications. The 139 distinct declarations checked reported only `propext`, `Classical.choice` and `Quot.sound`.

## Weighted integration and local transport

**Revision** `72dd693d0eae5f137cb1a85ce817ec21b2b9c3e5`
**Reviewer** `source_review`

The five modules pass review for their stated scope. On the Hausdorff, σ-compact regular manifold, the bridges prove integration by parts for smooth compactly supported tests against exp(−f) times the given metric’s Riemannian volume. They use the real Gram density and the correct negative drift. The integral equality alone does not export an integrability assertion for arbitrary tests.

For constant drift, `ConeLocalEnergy` tests with χ²u and obtains finite sublevel energy by Fatou’s lemma. `ConeProductTest` establishes integrability of the product expression and removes χ using vanishing energy on the smaller sublevel. The extension by one outside it occurs after differentiation. These arguments require appropriate cutoffs, sublevel bounds, finite measure and finite energy of f. Their derivation from singular geometry, the global invariant potential and the pluripotential conclusion remain open.

`LocalGradientTransport` gives one local curve and complex linear transport on a common interval for all directions. Global continuation, identification with a flow differential and the splitting remain open.

The five registered clients and an independent test of Δ_fφ = 2n − 2f in the weighted identity passed together under strict Lean options. The ten public declarations used only `propext`, `Classical.choice` and `Quot.sound`. All four main results remain pending.

## Integrated regular-locus rigidity and local monotonicity

**Revision** `ccaa5775232f3ed57b75d0f19e28011a6028f8a5`
**Reviewer** `source_review`

The five modules pass review within their stated scope. `rigidity_of_cutoffs` uses the same weighted Riemannian measure in Stokes and the energy bounds. It derives the product identities and vanishing drift. If ∇f(φ) = 2(f+c) and Δ_f f = κ₀−2f, the constant d = Δ_f(φ−f) satisfies 2n−d = κ₀+2c. This is the correct normalized constant. Its identification with the torus character remains separate.

For nonnegative Ricci curvature at scale a > 0, one Hamilton shift gives 2a(f+b) = |∇f|²+2S with complex scalar S. Both rescaled quantities decrease weakly on one local trajectory with common transport in all directions. Global continuation, identification with the flow differential and splitting remain open.

The logarithmic cutoff formula and integral estimates are correct. The pointwise bounds, compactness and geometric construction of the cutoffs remain to be proved. The rigidity application still requires the invariant potential, complete flow, bounds and moments. The singular extension and measure conclusion remain open.

Five registered clients and independent checks of additive renormalization and integrable zero-mean Stokes tests passed together under strict Lean options. Nine declarations used only `propext`, `Classical.choice` and `Quot.sound`. All four main results remain pending.

## Homogeneous cutoffs and the canonical potential

**Revision** `e9ef9d69af90732392599468c000c8ab93a59d93`
**Reviewer** `source_review`

The supporting results pass review. For homogeneous holomorphic equations cutting out the singular set, the logarithm of the squared norm has semipositive complex Hessian and bounded derivative along the given gradient flow. Ambient properness gives compact support. Weighted integration by parts gives bounded total cutoff energy and vanishing energy on the inner sublevel. No assumption isolates the singularities at the vertex.

`AmbientRigidity` uses the same flow, positive coordinate weights and local bounds on the invariant potential. It obtains Ricci flatness, a normalized homogeneous potential vanishing precisely above the vertex and a radial homeomorphism on the positive locus.

For given coefficients of τ in K^m, the Jacobian power, density |τ|^(2/m), sign of the volume ratio and rotated divergence agree with §4. The weighted identity is between smooth densities. The affine data, frame, infinitesimal invariance, local bounds and moment comparisons still need derivation from the source. The metric and singular pluripotential conclusions remain open.

Eleven registered clients and independent tests of the empty singular set and joint frame and potential formulas passed in one strict run using the rebuilt Stokes dependency. Twenty declarations used only `propext`, `Classical.choice` and `Quot.sound`. All four main results remain pending.

## Anticanonical sections and regular-locus measures

**Revision** `7217e2d8bfb4211e908d099145eeb78ca64e5b7d`
**Reviewer** `source_review`

The supporting results pass source review. A finite family generating at the vertex, with closed zero sets and the stated action, yields one nowhere vanishing component by backward contraction. Restriction to the regular locus preserves that choice. The derivative of the complex determinant at the identity is the complex trace. For anticanonical weight r, inversion gives weight −r, and the logarithmic density of the dual frame has derivative 2 Im tr(DA) along iA. This gives the required invariant potential. Euclidean dilations with a constant coefficient give −2r/m = 2n.

The real Gram comparison cancels the common basis factor in the ratio of metric densities. The associated Borel measure is independent of the reference metric. For the same canonical volume, exp(−φ)Ω equals exp(−f)dV, and φ−f = c almost everywhere gives dV = exp(−c)Ω without any finite-volume assumption.

The algebraic construction of the family and actions, bounds near singularities, and identification with the singular current and Monge–Ampère measure remain open. The paper requires the warped metric on the punctured regular locus and the global pluripotential equation. An ambient homeomorphism alone would leave these requirements open.

Seven registered clients, a combined section-to-measure test using a second reference metric, and a Euclidean weight check passed under strict Lean options. Sixteen declarations used only `propext`, `Classical.choice` and `Quot.sound`. All four main results remain pending.

## Gradient velocity and continuation

**Revision** `928e62050983a2dbad2687405818e65ef292f2c5`
**Reviewer** `source_review`

The supporting results pass review for Theorem 1.2. On a preconnected complete Kähler–Ricci shrinker with nonnegative Ricci curvature they give a unique global trajectory from every point, with no flow or speed bound supplied. The chart equation gives the real tangent velocity. Its squared speed in the very metric witnessing completeness is |∇f|². The Hamilton shift and monotonicity bound that speed on times bounded above. The resulting distance estimate gives a limit at either finite endpoint. A common existence time near that limit permits restart inside the interval, and uniqueness on the overlap gives continuation.

All six registered clients passed in one strict check. Additional tests gave a left endpoint limit, a global C¹ manifold integral curve and uniqueness after arbitrary time translation. The sixteen audited declarations used only `propext`, `Classical.choice` and `Quot.sound`.

This revision establishes individual trajectories under the curvature sign used in Theorem 1.2. Joint dependence on initial data, holomorphic time maps, descent through the fibration and the splitting remain open here. The more general completeness assertion cited at TeX 300 and completeness on a singular regular locus do not follow from this argument.

## Equivariant rigidity and the vertex

**Revision** `3c04a405e3dcbbbda92f01f2b7331569c24e987b`
**Reviewer** `source_review`

The conditional results pass source review for §4. Under the stated geometric data, a bound on each applicable weight near the vertex suffices. The orbit increment is an integral of a continuous ambient function, so contraction propagates the bound. One anticanonical component supplies the canonical density. With φ = b + f the regular Riemannian volume is exp(−b)Ω. The separate radial shift gives G = F − F(o) for the ambient potential F. Density extends homogeneity, and properness, a lower bound and uniform contraction exclude any additional nonpositive point. The regular metric calculation includes radial unit speed, orthogonality and the squared radial factor. The ambient punctured homeomorphism has no smoothness assertion on singular strata.

The penalty and compact maximum lemmas also pass. The first uses a nonzero kernel direction even at critical points. The second needs continuity of the function only on the regular part of the compact neighbourhood. At this revision their application to both φ and 2ψ−φ for a bounded local potential ψ still needs proof.

Five registered clients passed in one strict check. An additional test used the same regular density and ambient shift to obtain the compact ambient unit level and the punctured homeomorphism. Six audited declarations used only `propext`, `Classical.choice` and `Quot.sound`.

Theorem 1.5 remains pending. The action, homogeneous defining functions, frame family, regular geometry, weighted moments and vertex bound still have to be obtained from the paper's hypotheses. The singular current and global Monge–Ampère equation require separate identification.

## Complete holomorphic gradient flow

**Revision** `598f8344fd71afb71ce728e261592387ef7f92b6`
**Reviewer** `source_review`

The flow result passes review under the smooth hypotheses used for Theorem 1.2, including preconnectedness and nonnegative Ricci curvature. The section at multiplier one agrees with the chart gradient in the real tangent model. Global trajectories give completeness of this field, which in turn gives one jointly smooth real flow. Local uniqueness of the variational equation preserves complex linearity of the spatial derivative. Changing the output chart propagates this conclusion through arbitrary times without requiring a trajectory to stay in one chart. Spatial complex C² regularity and joint real C² regularity in valid charts follow.

The three registered clients and a further test of uniqueness and holomorphic inverse time maps passed in one strict check. Eight declarations used only `propext`, `Classical.choice` and `Quot.sound`. Descent to the base, the global metric comparison and the splitting remain separate. The result does not address completeness without the curvature sign or completeness on a singular regular locus.

## Homogeneous equations and local anticanonical weights

**Revision** `dc90fbfe15a2a3157c55bf65d0fe0167f4296959`, including `9600f9aa` and `8552cd3d`
**Reviewer** `source_review`

The supporting results pass review. Given algebra generators and identification of the regular locus with the smooth complex points, finite presentation gives finitely many polynomial equations for the complement. Grouping monomials by actual real weight respects repetitions. Invariance and independence of distinct exponential characters preserve the common zero set.

For a singular vertex the upper estimate needs a projection of dimension s with s+1 < n and a finite singular fibre over the vertex. One further equation separates each regular point. The compact maximum argument applies to φ and 2ψ−φ, where ψ is a bounded local representative with the same complex Hessian on the regular locus. Both have positive Levi form. This proves both bounds on every relevant normalized weight without assuming extension across the singular set. A regular vertex needs no projection.

Six registered clients passed in a strict combined check. An independent test composed the affine, homogeneous, vertex and rigidity results to obtain regular Ricci flatness and the volume comparison with no supplied weight bound. A further test used a zero-dimensional projection for finite singular sets when n ≥ 2. Eight declarations used only `propext`, `Classical.choice` and `Quot.sound`.

The finite projection in general, the regular representative of the bounded weak potential, the affine and action data, the frame family and the remaining geometric identifications still require justification from the source hypotheses. The global current and Monge–Ampère conclusions remain open.

## Global rescaling and affine defining functions

**Revision** `e994600c3d029d68acf3cc1410c6a5c7b7c32d71`, including `780125f9` and `d501ae64`
**Reviewer** `source_review`

The supporting results pass source review. One global flow and one Hamilton shift give both monotonicities. The vectors in the metric calculation are spatial derivatives of the time map. The pairing agrees in arbitrary valid target charts, even when an orbit leaves a previous chart. With scale a, the derivatives are −2 exp(−2at) times the complex scalar along the orbit and the pulled-back Ricci pairing respectively. Both families are nonnegative for every real time. Their pointwise limits still need the local regularity, rank and geometric arguments of §3.

On the affine side the same generating coordinates give continuous evaluations, holomorphic restrictions and a homogeneous tuple with the exact prescribed common zero set. The identification of the regular locus with the smooth complex points remains an input.

The three registered clients, a zero-time and positive-time comparison against the original metric and potential, and applications from algebra generators through the vertex weight bound to regular Ricci flatness and the volume comparison passed under strict options. The six declarations checked used only `propext`, `Classical.choice` and `Quot.sound`. All four main results remain pending.

## Normality, homogeneous generators and ambient measures

**Revision** `5c9950a555ee3e6548416afb5858552075bfe082`
**Reviewer** `source_review`

The supporting results pass review. Smoothness at every prime of height at most one yields the required height bound for the whole singular ideal. No irreducibility of its zero locus is assumed. Noether normalization, the quotient dimension inequality and separation of rational points by their kernels give a projection with finite fibres in fewer than n−1 coordinates when a singular point exists.

Backward limits of complex characters give the unique fixed character. Reducedness and finite generation then force the invariant functions to be scalars. Discarding these components leaves positive homogeneous generators, with the original topology and holomorphic chart restrictions. In applying this result to the paper, the action on functions must include pullback along the complexified dilations exp(−itξ). The compact torus alone cannot realize positive real exponential weights.

The two pushforwards agree up to exp(−b), vanish on the complement of the regular image and have finite mass on every compact set. This statement does not identify a recursive Monge–Ampère product. The source links to the coordinate algebra, complexified action, regular geometry and current are still needed.

Eight registered clients, including the chart Cauchy inequality, passed a combined strict check. Additional tests recovered a holomorphic projection from the new generators without assuming injectivity of evaluation separately, and excluded singular complex points in dimension one. Twenty declarations used only `propext`, `Classical.choice` and `Quot.sound`.

## Affine cone rigidity and the smooth potential limit

**Reviewer** `source_review`
**AffineRigidity** `7bbc32d808b20b0ef2fb75b30a09d3333204a085`
**ShrinkerLimit** `761f2dfac0072222a71e2a0256f00f2bab95063f`

Both supporting results pass independent review against Xu–Zhang `3–4.

From ordinary affine generators the first result derives positive homogeneous coordinates, the equations and projection needed at the singular set, and the vertex weight bound. The regular metric is Ricci-flat with the stated warped pairing. The same anticanonical component yields the canonical density and both ambient pushforwards agree up to exp(−b). The hypotheses still include the analytic realization, compatible action and flow, section family, local regular potential and weighted estimates. Evaluation need not exhaust all complex points. The global current and pluripotential product remain to be identified. The separate eigensection lemma assumes a finite character expansion.

For nonnegative Ricci curvature the second result constructs a nonnegative locally Lipschitz limit G on the whole smooth space. One gradient flow supplies local uniform convergence, G ∘ Φ_t = exp(2at) G, and metric monotonicity. Cauchy–Schwarz and both time-zero bounds give the required common chart estimate. The Hamilton identity is used internally. The integral potentials, distributional metric limit, descent, smoothness and splitting remain open. At general scale a the expected limit of the integral potentials is G/a.

Five registered clients passed together in a strict check. Independent applications recovered the shift F−F(o), its gradient norm identity, pointwise convergence and comparison with the original metric on the same flow. Six audited declarations used only `propext`, `Classical.choice` and `Quot.sound`.

## Cartier sections and the Reeb action

**Reviewer** `source_review`

* CartierWeights, CartierFiber and CartierFamily through `4d9f2ed732f15b77ebe4d5eb7ceb3e404a1ef3e5`, with the coefficient lemma in `cac690ae7cd88ef65c380a6e1b56aade631dfa05`
* ReebFlow at `db44033ccb813eb574712a60058fb6ee8258eaed`
* SmoothAction at `8aecdcbd56cbb2ae2f18d80d860df7f7354feb1b`
* AffineAction at `aaa21c1d922abb292a344fa87865a0533bc133e4`

These supporting results match the indicated steps of Xu–Zhang §4. Invertibility gives a section generating at the vertex. Dual evaluation gives closed zero sets, and independence of characters extracts eigensections even when restricted weights coincide. The inverse section action induces forward transport in the fibres. Its regular coefficient gains the m-th power of the Jacobian, with the opposite exponent on the dual.

Evaluation on all complex points and finite character expansions produce a continuous complex flow. Localization proves invariance of the smooth locus. Ambient holomorphic lifts of regular charts give joint holomorphicity. In the convention P(z) = exp(−izξ), the derivative along imaginary time is J grad f. Complex linearity therefore gives grad f in real time. This has the correct sign for P(z)x = exp(z)x.

The remaining inputs include the analytic realization and chart lifts, equivariant invertible module with anticanonical coefficient laws, and character expansions for the complexified action. The real dilation and compact rotation must use that same action. The singular current and global product still need identification.

Six registered clients passed in a combined strict check. Additional applications obtained a single module section nonzero everywhere with nonvanishing regular coefficients, and the gradient flow on the smooth locus equivariant for the real restriction of the ambient action. Sixteen declarations used only `propext`, `Classical.choice` and `Quot.sound`. The check used available compiled modules. The joint rebuild remains a separate audit.

## Polarized action, mixed Stokes and strict truncations

**Reviewer** `source_review`

* TorusRigidity through `785e2ed5f90febf63ef369bafebb8c8151b10591`, including LaurentCoaction, LaurentReeb, EmbeddedVelocity, TorusFlow, CartierTensor and ReebInvariant
* Mixed determinants, densities and Stokes, plus WeakLevi through `3a2d4e2eebdf1eeef6f7fc64d3ace48068c7ea4e`
* TruncatedVolume at `4af4f3235fa77d9bbe37ce934e2b9a8a7f55eebd`

These supporting results pass review against Xu–Zhang §4. Evaluation of the Laurent tensors gives finite character expansions. The strict Reeb condition applies to nontrivial occurring characters of functions. The section weights can have either sign. Pullback of the m top forms gives the m-th Jacobian power for anticanonical coefficients. The complex flow uses the original coordinates. Its imaginary direction gives the Reeb rotations and real time gives the gradient flow. A single nowhere vanishing section gives the canonical regular density. Its comparison factor exp(−b) is independent of the additive shift making the radial potential zero at the vertex.

The mixed determinant is normalized by n!, recovers the determinant on the diagonal and gives |det B|²/n! on rank-one rows. It is nonnegative for semidefinite factors. The ratio to a positive reference determinant removes the chart Jacobian. On a complex manifold of dimension N the single Hessian slot gives the trace divided by N, and the divergence factor is 2N. Compact localization and polarization give symmetry for one compact test, an unrestricted smooth second potential and semipositive closed remaining slots. Compactness here is on the regular manifold. An ambient compact support meeting the singular locus needs an additional argument.

Strict truncations use the Hessian of max(f,−k) on f > −k. The crease has been excluded. Their supremum recovers the regular Riemannian volume for every smooth potential with positive complex Hessian. With the explicit non-pluripolar convention of extension by zero, this gives the desired measure after pushforward. It proves no equivalence with a separately defined recursive product.

Eighteen registered clients passed combined strict checks. Additional applications verified complex-time scaling by exp(2 Re z) for F−F(o), uniqueness of the gradient flow selected by the action, Stokes against the constant one, and the dimension-two rank-one normalization. A joint test also derived stabilization for every k > 0 of the shifted cone potential and the ambient measure equation for the same frame and arbitrary reference metric. Forty-eight declarations used only `propext`, `Classical.choice` and `Quot.sound`. These client checks used available compiled modules.

Theorem 1.5 remains pending. The analytic and algebraic data must represent the given polarized cone and Cartier power. The bounded regular potential, global psh assertion and equality with the original current are separate issues. WeakLevi supplies the correctly normalized chart tests and local integrability tools.

### Proposed shortcut for the current and mixed powers

This is a mathematical proposal outside the checked declarations. For current equality alone test against η times the wedge α of D|uᵢ|² for n−1 ambient linear forms. Choose a polynomial P vanishing on the projection of the singular set. Insert a smooth cutoff in |P(u)|² tending to one off its zero set. Its differentiated terms vanish against α. The weak local potential law and the smooth restriction of the current give the same integral as compact regular Stokes for F. Passing to the limit requires integrability of the two potential terms and nullity of the omitted set for the tested density. No derivatives of the bounded local potential are needed.

For a recursive-product proof, allow arbitrary smooth globally semipositive ambient forms in the remaining slots. Establish the degree-zero symmetry first for constant tuples by projection cutoffs. On compact supports dominate each variable slot by a multiple of the flat ambient form. The convex logarithmic cutoff errors are then controlled by the constant case, using positivity and the quadratic cross-term estimate. After passing one recurrence, obtain the next symmetry by inserting Dζ as (Dζ+cβ)−cβ for a compact ambient test ζ and flat positive β. Both terms are semipositive for large c. Permutation of the resulting Hessian slots gives symmetry without differentiating their coefficients.

## Rescaled tensor and projection tests

**Reviewer** `source_review`

* Smooth limit through `8545ea77ed3e32ec15424772ccd82a92e93fa183`
* ShellMass at `1f72d08806df9a9adb0c9cfd7bc3009574483fca` and AffineProjectionShell at `f99241cdd7eea8e4c465338a227e52857932e623`
* AmbientRemoval at `9efb75cbd5d2429db6bf6cffb9ded514fbce5a21`, TestMass at `7a419a6f1b3302ec74588b178edbf665057f77f7` and AffineRemoval at `d8b97d9182bb7e0e6922982a43ec50bcffa708b3`

These supporting arguments pass review against Xu–Zhang `3–4. All four main claims remain pending at the reviewed scope.

For scale a > 0 the rescaled potential tends to G and its integrated primitive to G/a. The weak line tests identify the decreasing Hermitian limit A with D(G/a), including the factor two in the real metric pairing. The chart changes and flow transport hold pointwise. The velocity estimate gives C¹ regularity of G, dG(Q) = 2aG for Q = ∇f, and the correct gradient bound. Neither continuity nor constant rank of A follows from this argument.

A useful further test after compact fiber constancy is to compare the primitive on a product parametrization i(z,y) and on j(z,y) = i(z,y₀). Apply the finite-time slice result to both maps on the same domain. Equality of the limiting potentials gives equality of their weak Levi tests. Uniqueness and polarization should yield (di)*A = (dj)*A almost everywhere and rank at most the base dimension. This avoids restricting an almost everywhere identity to a section. The fibration itself, transverse lower bound, direct image estimates, determinant saturation, regularity and global splitting still require justification for 1.2 and its applications.

On a normal affine domain, codimension two gives a polynomial relation on every projection to one fewer coordinate and a finite projection of the singular set. The cofactor formula cancels differentiated cutoffs. Local inverses show that the tested density vanishes almost everywhere on the omitted set, including for projections of deficient rank. Compact regular Stokes and Fatou bound mass near each ambient point. Three perturbations per coordinate recover the unperturbed tuple. A uniform lower Levi bound then allows signed ambient tests.

The affine equality uses a proper continuous potential with smooth regular Hessian equal to the metric, a bounded measurable local potential and its compact regular test law. It applies to smooth tests with compact support on the variety inside the potential domain, including support meeting singularities. There is no assumed local mass bound. Applying this to the original current still requires identifying these test laws and their scope on general forms. The strict truncation measure convention alone proves no equivalence to an independently defined recursive product or global plurisubharmonicity.

Thirty-nine registered clients passed three combined strict Lean checks against the available compiled modules. Additional applications verified that dG annihilates the kernel of A and vanishes precisely where G does, obtained local mass for any regular tuple directly from the affine hypotheses, and derived the equality using only the tuple of ring elements and smooth ambient test to construct both pullbacks. Seventy declarations used only `propext`, `Classical.choice` and `Quot.sound`.

## From local weak tests to the original current

**Reviewer** `source_review`, through `f14fb3ef811d53916ccfce0731dfb5aea31b12a6`.
The reviewer compared the regularity and assembly drafts before integration.
The checked-in files at `fff876ac` (RegularPotential), `dbdcdea0`
(CurrentAgreement), `e3a49bb9` (NormalizedTorus) and `c832c311`
(SingularShrinker) have the same SHA-256 prefixes as those drafts,
respectively 2c3bd241, c3872420, d917c7a4 and 5b57f22f.

The supporting results pass this comparison. The reviewer found no assumed
Ricci vanishing, cone potential or global measure equality. There are two
local requirements. On the regular locus, the distributional directional
Hessian uses the correct factor of one half. The weak solution is compared
to a classical one, traced, smoothed by Weyl's lemma and tested again in
all directions. On the ambient variety, the local potential must represent
the given current on all matrix coefficients with scalar test functions.
The output recovers those coefficients for the continuous upper extension
and proves positivity on decomposable tests. The metric conclusion uses a
link homeomorphism and the full radial and angular pairing, without a
separate metric completion assertion.

This uses the connected dense regular locus in an affine immersion, a
split torus with Laurent coactions and an equivariant anticanonical Cartier
power. ChartLift at `248e704e` verifies the local inverse condition precisely
for immersions. A topological embedding alone is insufficient. No conversion
from another formalization of a Fano cone was checked. The normalized
measure uses the [non-pluripolar convention](Criterion.md). Equivalence
to a recursive product and to local ambient psh extension are unproved.

The reviewer checked 34 registered clients and an additional use of the
ambient moments. The 53 audited declarations used only `propext`,
`Classical.choice` and `Quot.sound`. These checks do not include final
acceptance of the composite, the point case or the new caller. The same
reviewer had suggested arguments for the mixed cutoffs and comparison
of pullbacks. **A fresh independent verdict is required for those claims
and their dependents before freeze.**

## Horizontal restrictions and mixed coefficients

The same review covers F11–12 through `f3cbc795` and the smooth
transgression at `f14fb3ef`. The weak horizontal identity is almost
everywhere. Use the descent of G/a as primitive at scale a. The mixed
Schur coefficient has the required binomial factor. The smooth pencil
uses convex combinations of εω and the actual rescaled metric, with
flat horizontal slots. In particular the possibly rough residual does
not occur as a smooth input to Stokes. Subtraction via the weak trace
requires a separate vertical pushforward identity. The compact integrals
are for a given fiber, and the fibration and the required pushforwards
remain to be constructed.

## Theorem 1.5, independent second review

**PASS for the mathematical statement in the specified conventions.**
Reviewer `referee`, revision `470aff939040e307b318a7706013109b28571183`.
The [independent expectation](ConeExpectation.md) preceded exposure to
the implementation and previous reviews. The reviewer contributed no
mathematics or implementation and considered prior findings after
recording the initial judgment. The reviewer checked that the 192
reachable local and client files and pins had not changed since
`762fb9ab9e95e59e38b3cb231a57a39131ecc910`.

The [positive-dimensional](../../test/LeanGeometryTests/ShrinkerSingularShrinker.lean)
and [point](../../test/LeanGeometryTests/ShrinkerPointRigidity.lean)
clients jointly meet the target. The algebraic torus and Cartier
power in §4, lines 823–840, are presented by their coactions and
natural anticanonical tensors. The chart, immersion and dense regular
locus present the smooth analytification. These inputs supply no
preferred frame, cone, energy identity or volume proportionality.
The result uses the original current and Reeb field. The same
G = F−F(o) gives the radial and angular pairing, link and normalized
measure on the original space, with zero mass on the entire singular
set. In dimension zero there are no two-form components.

The reviewer independently checked both cutoff arguments. In the
projection proof contraction with the signed minors vector kills
cutoff derivatives even at deficient rank. Where that vector is
nonzero, the completed coordinate map gives the required null
preimage. Proper shell separation, compact regular Stokes, Fatou and
polarization supply local mass and signed integrability. For the
drift cutoff the homogeneous weights bound the logarithmic derivative
and the inner cutoff energy decays as O(1/(j+1)). The zeroth and
second moments suffice there.

The reviewer ran the registered clients with strict options and
`assert_no_sorry` and an independent strict client extracting the
joint witnesses, checking the endpoints' axioms. The integrator's
joint run built 227 modules and 227 clients. Its external audit
checked 2225 declarations (1372 private) with only `Quot.sound`,
`Classical.choice` and `propext`. The scope is the weak Hessian
with upper regularization and the non-pluripolar measure described
[above](#from-local-weak-tests-to-the-original-current). No separate
analytification construction, recursive product comparison or metric
completion assertion is included. Root compatibility, author confirmation,
upstream CI and the remaining three source claims remain open.

## Independent smooth source review through b29101b1

**Supporting mathematics passes in the stated scope. Theorem 1.2 and Corollaries 1.3–1.4 remain open.** Reviewer `smooth_referee` recorded the [supplied Xu–Zhang source expectation](SmoothExpectation.md) before exposure to code or verdicts and the initial judgment before consulting earlier reviews. I examined the eight imports below, their uses in the corresponding `Shrinker` clients, and the relevant definitions and proofs. I did not implement or repair these results.

- `FiberMetricLimit` gives one shifted potential, flow, tensor, descent and local horizontal blocks. Its proper holomorphic surjection to an embedded base, scalar analytic descent and compact holomorphic chain hypotheses still need construction. The blocks hold locally almost everywhere on regular charts. They supply neither the size of the regular locus nor a positive lower bound on the base form.
- `PrimitiveMassLimit` and `PrimitiveVolumeLimit` prove a common positive vertical pushforward, vanishing residual trace mass, and genuine local L¹ convergence and lower bounds for normalized pushed Riemannian volumes under the stated weak Levi, dominance, submersion and compact upper-bound hypotheses. This addresses Lemma 3.4 on the restricted total space over a connected open base of finite volume, d>0, including r=0. The mixed slots include the binomial factors. The limit density is c det β against real Lebesgue measure. The common pushforward characterizes c. Identifying it with 2^d V_F in these coordinates (D|z|² gives twice Euclidean area per complex line) and the d=0 case are outside this statement.
- `PrimitiveConcavity` legitimately transfers representatives at each fixed time and uses integer-time bounds. It still requires a.e. orbit log-concavity and a.e. strict positivity of the limiting density. `VolumeEquality` assumes the a.e. adapted determinant equality on all charts, a substantive step beyond equality of pushed measures. It gives the projection and complex trace d, and with a proper surjection and one nonempty base chart it proves compactness from a single positive Ricci point. The positive point can be exceptional. This is a conditional route to 1.3.
- `ProjectedLimit` correctly obtains ∇G=P∇f and |∇G|²=2aG given smooth potentials, weak-matrix identification, projection and the differential formulas. The primitive is G/a for a>0. Complex trace d corresponds to real trace 2d and ΔG=2ad. For 1.4 the real trace on N would give Δf_N=2a(n−k)−R_real. The manuscript's line 817 mixes real and complex traces. The four elliptic drafts are excluded from this verdict. Global regularity, the geometric real Hessian and parallelism arguments, and a common global product are still needed. The prior Ricci sign result alone does not imply rigidity.
- `FiberVariance` proves the finite-measure dual estimate for an L² observable given density or the annihilator condition and a dual test bound. `FiberVarianceEnergy` proves covariance, nonnegativity and constancy of smooth zero-energy tests. These do not supply regularity of weak annihilators or the weighted Bochner estimate. The source's Θ_μ input at line 620 belongs to Lemma 3.2.

I inspected the registered tests and logs without running a new build. The joint strict check at `81ce30268bb8ac072b2791b1ff84fb3417a05d6d` reports 263 modules and clients and a standard-axiom audit of 2528 declarations. The separate variance client retry and energy client log show success. This evidence does not certify the entire later revision. Final clients, a current joint audit, compatibility and author confirmation remain pending.

**Orbit variance proposal.** The sign and factor are plausible. With S equal to complex scalar minus ar, R=Ric_g(∇f,∇f), and density transported from the total-space volume divided by a fixed base frame and normalized by exp(−2adt), the proposed identities give (log mass)″=4 Var(S)−2 E(R) under the normalized fibre probability. Hence 2 Var(S)≤E(R) suffices. The relevant fibre weight is the transported relative density, generally distinct from induced fibre volume. Its negative logarithmic Levi form must equal the restricted ambient Ricci form. The factor 1/2 in the unnormalized integrated cost matches the Hermitian Ricci pairing versus the real R. This would establish the required orbit concavity once the transport, weighted integration, kernel and Bochner statements are proved. It would not itself establish general direct-image positivity or strict positivity of the limiting determinant.

## Local independent reviews after the cloud handoff

The reviewers used fresh contexts, recorded their source expectations
before exposure, and saved a first judgment before consulting earlier
decisions. The logs named in their reports are local. The clients below
are the tested files under repository names. Rerun them separately with
the pinned environment and the strict options in
[the verification workflow](../../docs/agent-feedback.md).

### Theorem 1.5 at e7c2ab90

The [expectation](Reviews/ConeReviewExpectationLocal.md),
[source criterion](Reviews/ConeReviewSourceCriterionLocal.md),
[first judgment](Reviews/ConeFirstLocal.md) and
[binder inventory](Reviews/ConeBindersLocal.md) precede the
[reconciled verdict](Reviews/ConeVerdictLocal.md). The
[independent client](../../test/independent/XuZhangCone.lean)
passes for positive dimension and for the point. The comparison found
the inputs and conclusion faithful in the stated analytic and equivariant
Cartier presentation with the regular-locus psh criterion and normalized
non-pluripolar product. A conversion from a bare scheme, or equivalence
in Lean to a separately defined recursive Bedford–Taylor product, falls
outside that result. The three strict tests and their 192 local library
dependencies are unchanged from f054d378. The transitive axiom audit
checked 2322 declarations, 1134 private, with only `propext`,
`Classical.choice` and `Quot.sound`.

### Six smooth supporting results at ee1dff2f

See the [expectation](Reviews/SmoothExpectationLocal.md),
[first judgment](Reviews/SmoothInitialJudgmentLocal.md) and
[reconciliation](Reviews/SmoothReconciliationLocal.md).
All six clients passed on the reviewed revision. They check the
[real equation](../../test/independent/XuZhangReal.lean),
[Ricci sign](../../test/independent/XuZhangSign.lean),
[growth estimate](../../test/independent/XuZhangGrowth.lean),
[variance inequalities](../../test/independent/XuZhangVariance.lean),
[regular-fiber compactness criterion](../../test/independent/XuZhangCompact.lean)
and [smooth limit](../../test/independent/XuZhangSmooth.lean).
The verdict is limited to these statements and their hypotheses.
Subsequent constructions and the smooth endpoints need their own checks.

### Sharp potential growth at 7e96309e

The [initial expectations](Reviews/GrowthInitialJudgmentLocal.md),
[first judgment](Reviews/GrowthCandidateJudgmentLocal.md) and
[review](Reviews/GrowthReviewLocal.md) cover nine auxiliary modules.
The [independent client](../../test/independent/XuZhangPotentialGrowth.lean)
derives the properness of G and the unshifted ratio G/f → 1 off compact
sets from the source data, for the same flow and the same limit. The
client also checks the scalar normalization, minimizing segments and
Laplace integrability. Its 123 local input modules were unchanged at
00c9dd06. The review passes for this scope. The later variance argument
and the three smooth endpoints still require separate review.

### Corollary 1.3 and projection at 1705842a

The [source expectation](Reviews/CompactInitialExpectationLocal.md),
[first verdict](Reviews/CompactFirstVerdictLocal.md) and
[final comparison](Reviews/CompactReviewLocal.md) accept the complete
compactness corollary, the almost-everywhere projection and the smooth
projection. The [independent client](../../test/independent/XuZhangCompactness.lean)
starts from the real Ricci tensor and Hessian on the given metric.
All 236 local library inputs remained unchanged at 805f08ae. The
proof of this corollary uses a whole-space variance estimate. The
regular-fiber argument, parallelism, global splitting and the
constant-scalar endpoint are outside this verdict.

### Regular-base volume and projection at 939d828c

The reviewer recorded [expectations](Reviews/MeasureExpectationLocal.md)
and a [first judgment](Reviews/MeasureInitialLocal.md) independently.
The [comparison](Reviews/MeasureReviewLocal.md) passes five conditional
results. Its [client](../../test/independent/XuZhangMeasure.lean) tests
simultaneous measure equality, transport, and the parallel limit under
the specified hypotheses on a homogeneous projection. The client passed
again after the explicit volume normalization of cb4bcba8. The original
review does not cover that change, its new induced-volume consequences
or construction of the projection. Reopen those in the joint comparison.
The archived expectation has trailing spaces removed on the blank line at line 12. The initial hash describes the original file.

### Simple connectivity and splitting under nonnegative Ricci

The independent reader recorded the [source expectation](Reviews/TopologyExpectationLocal.md),
[initial comparison](Reviews/TopologyFirstJudgmentLocal.md) and
[analytic comparison](Reviews/TopologyAnalyticJudgmentLocal.md).
The [topology verdict](Reviews/TopologyVerdictLocal.md) at 57afebea
covers the covering obstruction and its elimination. The
[product verdict](Reviews/TopologyProductVerdictLocal.md) at 893afbd7
passes the mathematical statements of Theorem 1.2 and Corollary 1.3
via the auxiliary whole-space projection. It leaves the requested
original proof open. The reader separately recorded the
[equation-level generalization](Reviews/TopologyEquationExpectationLocal.md)
before its implementation.

The independent clients test the
[cover and obstruction](../../test/independent/XuZhangTopology.lean),
[analytic inputs](../../test/independent/XuZhangTopologyAnalysis.lean),
[simple connectivity](../../test/independent/XuZhangTopologyEndpoint.lean),
[dimension zero](../../test/independent/XuZhangTopologyPoint.lean) and
[common product](../../test/independent/XuZhangTopologyProduct.lean).
Reopen the comparison after any change to these dependencies.

### Weighted Ricci equation at 039f3108

The topology reviewer preserved the [scope extension](Reviews/TopologyEquationAddendumLocal.md)
and [first decision](Reviews/TopologyEquationFirstLocal.md) before the
[verdict](Reviews/TopologyEquationVerdictLocal.md). It passes the
coercivity and compactness argument, the intrinsic invariance of the
potential and the obstruction to a free finite cyclic action for the
weighted Ricci equation. The [analytic client](../../test/independent/XuZhangTopologyEquationAnalysis.lean)
and [geometric client](../../test/independent/XuZhangTopologyEquation.lean)
require no holomorphicity assumption on the potential gradient.

### Proposition 3.5 with the metric fiber coefficient at 87263895

See the [scope](Reviews/MeasureFiberExpectationLocal.md),
[initial assessment](Reviews/MeasureFiberInitialLocal.md),
[verdict](Reviews/MeasureFiberReviewLocal.md) and
[application](../../test/independent/XuZhangMeasureFiber.lean).
The coefficient comes from the induced metric on the entire fiber
and uses the same positive number at every point of the ball. Under
a chosen equivariant descent, transport uses the correct inverse
time map. The later direct image argument reopens the joint use of
this result through the optional concavity proof.

### Corollary 1.4 supporting arguments at 13b82c6d

The [source expectation](Reviews/RigidityExpectationLocal.md),
[first comparison](Reviews/RigidityInitialLocal.md) and
[flow comparison](Reviews/RigidityFlowInitialLocal.md) precede the
[limited verdict](Reviews/RigidityReviewLocal.md). This review covers
the [complete flow](../../test/independent/XuZhangRigidityFlowClient.lean)
without a sign assumption, [compact integration](../../test/independent/XuZhangRigidityCompactClient.lean)
and [conditional metric quotient](../../test/independent/XuZhangRigidityProductClient.lean).
The [joint prerequisites](../../test/independent/XuZhangRigidityPrereqAudit.lean)
and [real input regression](../../test/independent/XuZhangRigidityInputRegression.lean)
are separate checks. The integrator used two real-metric rewrites from
the product client. The reviewer therefore excluded the combined
theorem. A fresh source reader checked the combined endpoint.

### Direct image at 96aa3edc and smooth endpoints at d15d530a

The [direct image verdict](Reviews/DirectReviewLocal.md) checks
[the bundle](../../test/independent/XuZhangDirectReviewBundle.lean),
[canonical line](../../test/independent/XuZhangDirectReviewLine.lean),
[curvature and orbit](../../test/independent/XuZhangDirectReview.lean)
and [actual application](../../test/independent/XuZhangDirectReviewJoint.lean).
The family is locally holomorphically trivial. This proves the
rank-one curvature statement in all directions needed for the
constructed family. It does not prove arbitrary-rank positivity
or the algebraic structure theorem.

The [smooth endpoint verdict](Reviews/SmoothEndpointsFinalLocal.md)
checks [the regular proof](../../test/independent/XuZhangSmoothEndpointsRegularClient.lean)
and [joint witnesses](../../test/independent/XuZhangSmoothEndpointsJointClient.lean).
The comparison identifies the stronger analytic preliminary construction
and the backward flow proof of parallelism. Follow-up changes to the
latter require a new comparison. All six archived clients passed strict
checks. Links to archived clients were updated and trailing whitespace
removed. Earlier hashes refer to the original scratch files.

### Aligned projection and smooth conclusions at 06ff0385

The [smooth comparison](Reviews/SmoothEndpointsAlignedLocal.md) and
[direct-image comparison](Reviews/DirectAlignedLocal.md) confirm the three
smooth source statements, using the original potential on the same product.
The [joint geometric client](../../test/independent/XuZhangSmoothEndpointsAlignedClient.lean)
keeps the projection, Hessian, all slice labels and the normalized measures
together. The [direct-image client](../../test/independent/XuZhangDirectAligned.lean)
also recovers the intrinsic metric and the normalized orbit function.
The [affine descent review](Reviews/AffineDescentVerdictLocal.md) checks
[descent of the flow](../../test/independent/XuZhangAffineDescentApplication.lean)
without prescribing a diagonal action. The [density review](Reviews/AffineFiberVolumeVerdictLocal.md)
and [joint fiber client](../../test/independent/XuZhangAffineJointFiberVolume.lean)
check the mass of each actual metric fiber and the fully normalized
pushforward, including the zero-dimensional tests.

The [Bochner comparison](Reviews/BochnerVerdictLocal.md) covers
[the coordinate frame](../../test/independent/XuZhangBochnerFrameClient.lean)
and its [use for the product](../../test/independent/XuZhangBochnerProductClient.lean).
After the reviewer saw a worker summary of the projection calculation
we excluded that calculation from this verdict. A [fresh review](Reviews/HorizontalReviewLocal.md)
checks the frame expansion, the projection derivative and curvature
and their [joint application](../../test/independent/XuZhangHorizontalJointClient.lean).
These results use the global regular base furnished by the preliminary
construction. At this revision the affine coordinates are already flat.
The proof does not deduce their flatness from complete horizontal leaves.

The reports use the original scratch filenames. Archived clients have
the XuZhang prefix. Original report digests precede link updates and
whitespace normalization. Historical logs remain local. The two
Dirac smoothing source files noted in the smooth comparison also
passed fresh strict source checks. The 192 local modules of the
singular comparison are unchanged since e7c2ab90. The archived cone
client is byte-identical to the independent original.

## Horizontal distribution at 97e3600e

The [independent expectation](Reviews/LeafExpectationLocal.md) and
[application expectation](Reviews/LeafAppliedExpectationLocal.md) precede
the [verdict](Reviews/LeafReviewLocal.md) by leaf_review. Seven modules
and five independent clients pass for lines 745–760 and the extension
by continuity in line 761. The [joint client](../../test/independent/XuZhangLeafAppliedClient.lean)
starts from the shrinker, uses the same radial map and proves the two
tangency statements for arbitrary horizontal fields on the chart.
This comparison does not claim the derivation of flat base coordinates
from complete leaves. The construction of the particular map still
uses the preliminary parallel frame.

## Affine leaf comparison at 60ccb838

The [expectation](Reviews/EuclideanExpectationLocal.md),
[section review](Reviews/EuclideanVerdictLocal.md) and
[intrinsic metric review](Reviews/EuclideanLinesVerdictLocal.md) by
euclidean_review check the global isometric sections at a870e7e8
and their metric at 60ccb838. The [joint intrinsic client](../../test/independent/XuZhangEuclideanIntrinsic.lean)
uses the original shrinker hypotheses. Completeness here uses global
Euclidean coordinates after the second Bochner formula. The original
order of lines 761–766 requires separate review.

## Complex splitting for Corollary 1.4 at bf6a2c68

The [new expectation](Reviews/ComplexRigidityExpectationLocal.md)
and [verdict](Reviews/ComplexRigidityVerdictLocal.md) by
complex_rigidity_review check the complex dimensions, two scalar
conventions, the identity on the compact factor and the application
to metric rigidity. The [unit-scale client](../../test/independent/XuZhangComplexRigidityTrace.lean)
keeps k as the complex dimension throughout the trace calculation.
This verdict takes Theorem 1.2 as the earlier result used in the
corollary. The dependency order of Theorem 1.2 is reviewed separately.

## Joint review at 96f3c171

The mathematical revision is `96f3c171e58eb8fd41080d0a0d899bc9c49fc422`.
The following independent judgments refer to the TeX edition identified
in [Expectations](Expectations.md). They supersede the earlier concerns
about the application of the direct image and the order of the two
Bochner arguments. The limitation on the external input remains.

| Review | Expectation before the candidate | Initial comparison | Verdict for this revision |
| --- | --- | --- | --- |
| joint_smooth_review | [Smooth conclusions](Reviews/JointSmoothExpectationLocal.md) and [revised application](Reviews/JointSmoothExtensionExpectationLocal.md) | [First judgment](Reviews/JointSmoothInitialLocal.md) and [objection](Reviews/JointSmoothComparisonLocal.md) | [Pass](Reviews/JointSmoothVerdictLocal.md) |
| analytic_bridge_review | [Analytic input](Reviews/AnalyticBridgeExpectationLocal.md) | [Construction](Reviews/AnalyticBridgeSupplyJudgmentLocal.md), [family](Reviews/AnalyticBridgeFamilyJudgmentLocal.md) and [joint use](Reviews/AnalyticBridgeEndpointJudgmentLocal.md) | [Pass](Reviews/AnalyticBridgeVerdictLocal.md) |
| leaf_order_review | [Horizontal geometry](Reviews/LeafOrderExpectationLocal.md) | [Comparison](Reviews/LeafOrderVerdictLocal.md) | [Pass](Reviews/LeafOrderRecheckLocal.md) |
| fano_product_review | [Rigidity](Reviews/FanoProductExpectationLocal.md) and [coverings](Reviews/FanoProductTopologyExpectationLocal.md) | [Ingredients](Reviews/FanoProductIngredientsVerdictLocal.md), [comparison](Reviews/FanoProductVerdictLocal.md) and [recheck](Reviews/FanoProductRecheckLocal.md) | [Pass](Reviews/FanoProductFinalLocal.md) |

The reviewers did no implementation, integration or proof repair for
these results. The joint and analytic reviewers received earlier
mathematical suggestions and names of earlier modules in the supplied
context. Their expectation records disclose this exposure. Their new
targets concern the composition they had yet to inspect. The first
objection at 5c641d4f was substantive. The direct-image proof was
using an auxiliary parallel frame even though the final theorem did
not assume it.

The [revised construction](../../test/independent/XuZhangAnalyticBridgeSupply.lean)
uses the whole-space estimate and parallel fields internally. It also
uses a product on the universal cover in a contradiction argument.
This replaces the fibration and simple connectivity inputs to §3
under the given Ricci sign. It does not establish the full Sun–Zhang
structure theorem. The [family client](../../test/independent/XuZhangAnalyticBridgeProduct.lean)
starts from a proper scalar-equivariant holomorphic submersion with a
marked holomorphic trivialization and compact connected Kähler fiber.
Only one linear normalization is made. The [joint client](../../test/independent/XuZhangJointSmoothClient.lean)
checks the original hypotheses and the common witnesses. The proof
derives the direct image, projected measures, saturation, smoothness,
first Bochner identity and [Euclidean horizontal leaves](../../test/independent/XuZhangLeafOrderPassage.lean)
before using the second Bochner formula and integrating the frame.
The [dependency check](../../test/independent/XuZhangJointSmoothEdges.lean)
traverses compiled declarations to test both the required steps and the
absence of the preliminary frame in the application. Its local heartbeat
allowance applies only to this traversal.

Both corollaries use Theorem 1.2. The [rigidity client](../../test/independent/XuZhangFanoProductClient.lean)
also tests the equivalence with a compact Fano Kähler–Einstein factor
times the complex Gaussian, the original potential and triviality of
connected quotient coverings. The scalar conventions are as in the
[complex splitting review](#complex-splitting-for-corollary-14-at-bf6a2c68).
The [cone verdict](#theorem-15-at-e7c2ab90) applies without a change
of hypotheses or conclusion. A comparison against e7c2ab90 found no
change to its 192 local modules, three registered tests, toolchain,
Lake configuration or dependency manifest.

The archived reviews retain the reviewers' local filenames and log
references. Their `xzcheck` command used `lean -j2 -DautoImplicit=false
-DwarningAsError=true` with the pinned library path. The fifteen
additional clients are registered under `test/independent` with prefix
`XuZhang` and without the local suffix. The original logs stay outside
the library. The [routine check](../../scripts/check_independent.py)
replays the registered Lean files.

## Direct product at 6ed87c0c

Reviewer `source_order_review` recorded the [expected argument](Reviews/SourceOrderExpectationLocal.md)
before examining the proposed solution. The [assessment](Reviews/SourceOrderCurrentLocal.md)
includes the checked file digests and the registration recheck. At the
pause the test aggregator also imports the remaining batch tests, so
its hash has changed. The direct theorem and its test are unchanged.

**Corollary 1.4 passes for its own deduction from 1.2.** In complex
dimensions k and n−k the product has the original potential and a compact
Fano Kähler–Einstein factor. The [test](../../test/LeanGeometryTests/ShrinkerFanoProduct.lean)
calls the statement in that form. The more general Riemannian comparison
has a separate client and is outside this request.

**Theorem 1.2 and the full dependency chains of 1.3 and 1.4 remain open.**
The family supplier already uses parallel coordinates. The proof of
simple connectivity uses a splitting on the cover. The supplied family
and its downstream proof cannot replace the two Sun–Zhang inputs in their
source order. See the [local handoff](LocalPause.md) for the scalar,
distance and topology work, which still needs mathematical review.

## Scalar sign, covers and flows through c71d5c0c

The independent [initial expectation](Reviews/R-SZ0-Expectation.md) predates
review of the [comparison estimates](Reviews/sz02/R-SZ0-Ingredients.md),
[scalar argument](Reviews/sz02/R-SZ0-Scalar.md), [covering argument](Reviews/sz02/R-SZ0-Cover.md)
and [flows](Reviews/sz02/R-SZ0-Flow.md). The [reconciliation](Reviews/sz02/R-SZ0-Final.md)
matches the candidates to `39344ee7`, `bd76ff61` and `c71d5c0c`. These local
claims passed, including the small-subgroup supplement. Scalar nonnegativity
here concerns the Kähler case of Xu–Zhang Lemma 2.2 with no Ricci sign.
The compact simple-connectivity argument uses a weighted Dirac obstruction.
The compact algebraic statement and the noncompact reduction are still open.
No endpoint has been frozen.

The new [independent source record](Reviews/sz02/R-SZ3-Expectation.md)
covers the Hamiltonian, perturbation and covering steps of Sun–Zhang §3.

## Hamiltonian torus and covering arguments through d9c0f0d1

The [R-SZ3 initial judgment](Reviews/sz02/R-SZ3-Local.md) and
[reconciliation](Reviews/sz02/R-SZ3-Reconciliation.md) accept the local
claims at the revisions in their tables. The geometric coverage includes
the torus identification, individual normalized Hamiltonians and a
conditional quotient argument. For a finite stabilizer the proof uses
a local invariant gradient trajectory at a minimum in the fixed
component, followed by descent of fixedness. This accounts for a single
traversal of the geometric orbit. It differs from the source's description
by a global gradient contraction.

The original first judgment with SHA-256
`f35f5aae8ec27e6e01e2771b5286ffd92150ea9828d46f298f22ebb7add069eb`
and its logs are in the workspace's `scratch/sz02`. The repository copy
renders the local log links as filenames. The other records retain
their original contents.

## Convexity and perturbation through 19c77a2f

See the independent [expectation](Reviews/sz02/R-SZ12-Expectation.md),
[first judgment](Reviews/sz02/R-SZ12-Local.md) and
[reconciliation](Reviews/sz02/R-SZ12-Reconciliation.md).
The final torus action interface requires joint continuity. The actual
soliton torus gives a smooth proper moment map with closed convex range
and the uniform nearby estimates of Sun–Zhang Lemma 3.3 at any positive
scale. These claims do not include local polyhedrality. The latter is
not required by the level or perturbation arguments.

The [supplement through ad037c1b](Reviews/sz02/R-SZ12-Supplement.md)
also accepts moment-map invariance and the actual effective Hamiltonian
circle. For each sufficiently small positive level, its ordinary orbit
quotient being simply connected suffices for simple connectivity of X.
This implication still needs its premise. The reviewer compared and
rechecked 29 library modules and 21 registered tests, auditing 317
declarations with just the three standard axioms. The results concern
the hypotheses and revisions listed in the records.

## Local regular reduction through f2eee92a

The [first expectation](Reviews/sz02/R-SZ27-Expectation.md),
[initial judgment](Reviews/sz02/R-SZ27-Initial.md),
[extension](Reviews/sz02/R-SZ27-Extension.md) and
[reconciliation](Reviews/sz02/R-SZ27-Reconciliation.md) cover SZ27–30,
32–46 and 48 at `dad87358`. The reviewer accepted these local results
and replayed 31 production files and 23 tests. The audit found 459
declarations including 207 private declarations.

For the remaining smooth claims see the
[additional scope](Reviews/sz02/R-SZ27-AdditionalExpectation.md),
[first reading](Reviews/sz02/R-SZ27-SmoothInitial.md) and
[verdict](Reviews/sz02/R-SZ27-Supplement.md) at `f2eee92a`. The reviewer
accepted SZ47, 50 and 54. SZ53 had a supplementary check with prior
knowledge of the charts. The joint client uses one scale-one shrinker,
circle, quotient correction, chart, family and curvature. The height
formula holds on the chart, the derivative version near its center.
The second traversal covered nine production files and four tests,
with 146 declarations including 66 private. Both audits found only
`propext`, `Classical.choice` and `Quot.sound`.

Review probes, lists of file hashes and logs live in
`../scratch/sz02/R-SZ27-*` relative to the repository root. The two
repository copies that refer to local evidence display filenames in
place of local links. Original SHA-256 digests are
`6be7c312528b264876a1c8f6209babef313dd03208aa6e241a655bb56b2ed7d9`
for Initial and
`edceb95a7b79d08454707912279fc6f91a7ab3a971d851cc5d06e093c9ce0b6b`
for Supplement.

## Branch charts and the coordinate current

The separate [expectation](Reviews/sz02/R-SZ51-Expectation.md),
[first judgment](Reviews/sz02/R-SZ51-Initial.md) and
[final assessment](Reviews/sz02/R-SZ51-Final.md) give the precise
scope at the same Lean revision. SZ51 and 52 passed independent
review of the planar and coordinate Poincaré–Lelong formulas. The
reviewer verified the actual local power model and its Jacobian in
SZ49 and 55. The status display had exposed an author summary of these
two items after the expectations were locked and before the first
judgment. The fresh review requested for SZ49 and 55 is
[recorded below](#resumption-from-b169b3d3). All four modules and their clients passed individual
strict replays. The separate probe checked 37 entries for sorry and
axiom dependencies.

These findings leave the current on the coarse quotient, global log
pair and both structural inputs open. No paper endpoint is frozen.

## Resumption from b169b3d3

The reviews below concern specific local results. Each author recorded
an expectation from the original documents before candidate inspection
and an initial judgment before reconciliation. These are separate
reviewers from the provers and integrator. References to independent
probe files and raw logs in the local workspace are given as paths.
The staged Markdown records retain their mathematical judgments.
All four claims remain unfrozen.

| Scope and revision | Expectation | Initial assessment | Reconciliation |
| --- | --- | --- | --- |
| SZ49 and SZ55 at b169b3d3 | [Source](Reviews/sz03/49-55/Expectation.md) | [Chart and determinant](Reviews/sz03/49-55/Initial.md) | [Local pass](Reviews/sz03/49-55/Reconciliation.md) |
| SZ56 at e29e7988 and SZ70 at 7b44c578 | [Source](Reviews/sz03/Line/Expectation.md) | [Multipliers](Reviews/sz03/Line/Initial.md) and [bundle](Reviews/sz03/Line/Extension.md) | [Continuous Hermitian line](Reviews/sz03/Line/Reconciliation.md) |
| SZ57–69 and the SZ75 restriction through b459c2a7 | [Source](Reviews/sz03/Volume/Expectation.md) | [Slices](Reviews/sz03/Volume/Initial.md), [transfer](Reviews/sz03/Volume/Extension.md) and [power chart](Reviews/sz03/Volume/Branch.md) | [Local Ricci identity](Reviews/sz03/Volume/Reconciliation.md) |
| SZ71–80 through c940fc5a | [Source](Reviews/sz03/Arrangement/Expectation.md) | [Hyperplanes and transitions](Reviews/sz03/Arrangement/Initial.md) and [products](Reviews/sz03/Arrangement/Extension.md) | [Local scope](Reviews/sz03/Arrangement/Reconciliation.md) |
| Section 4 supporting steps through a95afa1f | [Source and exposure](Reviews/sz03/Section4/Expectation.md) | [Cutoffs and moments](Reviews/sz03/Section4/Initial.md) and [local energy, mass and limits](Reviews/sz03/Section4/Extension.md) | [Conditional steps](Reviews/sz03/Section4/Reconciliation.md) |
| Theorem 1.5 at 958e2ebb | [Source and exposure](Reviews/sz03/Theorem15/Expectation.md) | [Both dimensions](Reviews/sz03/Theorem15/Initial.md) | [Conclusions and method](Reviews/sz03/Theorem15/Reconciliation.md) |

The SZ49 and SZ55 review covers the actual orbit model at a generic
branch and its normal power. It leaves the printed codimension issue on
Sun–Zhang p. 6 unresolved. The SZ56 and SZ70 review verifies the same
power of the transition functions and the positive continuous metric
over each compact regular quotient. Holomorphic descent throughout
the singular quotient, the Q-Cartier class and (3.16) remain open.

The two reviews of the Ricci calculation meet at the restriction of
the regular slice. One fixes the measure, the order and the actual
derivative on a power chart. The other checks the sum over all
hyperplanes and the simultaneous comparison of their defining functions
through the same transition. They leave the full current on the normal
quotient open, including descent across intersections. Their source
records disclose the automatically supplied project history.

The supplementary Theorem 1.5 review confirms both conclusions under
the recorded analytic, Cartier and non-pluripolar conventions. A historical
hint in the automatic profile limits blindness. The registered and
independent clients passed and the check of 192 modules at 958e2ebb
reported 2,323 declarations with only the three standard axioms.
The compiled dependencies use an alternate cutoff, restricted weak
tests, the Hamilton identity and a direct energy argument. The
[printed sequence](Roadmap.md#the-original-singular-argument) remains
required, including the two moments and the mass computation along the
flow. The previous proof remains available for comparison.

At the [31 December pause](BranchPause.md#verification-at-a95afa1f)
the joint check superseded the provisional registry checks. The six
new §4 modules pass the qualified supporting-step review at a95afa1f.
The cutoff construction takes geometric input. The energy bound on a
sublevel takes local integrability and the test identity. The mass
argument uses a volume character. Establishing these premises in
manuscript order, then using the vanishing integral to deduce constancy
on the same cone, remains open. Both §4 reviewers disclosed a general
historical evaluation in the automatically supplied profile. Neither
review authorizes a new freeze.

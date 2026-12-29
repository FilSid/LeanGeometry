# Xu–Zhang 1.2–1.4, independent expected joint use

This is the pre-candidate record by joint_smooth_review. I read the local
TeX source of Tongxin Xu and Zhenlei Zhang, *On the Structure of Kähler-Ricci
Shrinkers*, ../references/manuscript.tex, SHA-256
0f1758e9293cca53b79d0df8d3b2886a8b7530718785c48e6069b307c092f5cf.
It is undated in the TeX. The line references below specify this edition.
I read AGENTS.md, docs/acceptance.md and the relevant skill instructions.
No Git, candidate, implementation, paper index, roadmap, previous review or
other scratch file was opened. Two user-authorized side messages arrived in
the initial context. They include suggestions on alternate prerequisites and
earlier exploratory routes, names of modules and some older observations.
I cannot claim blindness to those. The lead states these messages predate
the new joint composition under review and contain no judgment on it.
My scope is the new joint statements, witnesses and proof order, with no
participation in proving or fixing them. This is an unfrozen comparison,
not a manifest certification or a new judgment on all individual foundations.

## Prewritten application targets

Read lines 108–115, 123–136, 157–192, 233–255. For every finite complex
dimension n and complete Kähler–Ricci shrinker (X,g,J,f) as usual on a
nonempty connected manifold, with smooth real f and holomorphic real
gradient Q, Ric(g) + Hess_g f = a g for a positive real a, the following
uses must work. The preliminary normalization a = 1 is harmless if
specialization/rescaling reaches every a. The potential can have an additive
constant. Hamilton's normalized constant must be arranged inside the proof.
No curvature bound, prior topology of X, symmetry, noncollapse, fibration,
analytic estimates, decomposition, or extra regularity beyond smooth
shrinkers may be inputs. Both compact and noncompact cases are included.

1. At Ric ≥ 0 get one k with 0 ≤ k ≤ n, one compact connected Kähler–Ricci
   shrinker N of complex dimension n−k with nonnegative Ricci curvature,
   and one global holomorphic isometry with inverse between X and the
   product of standard complex Euclidean k-space and this N. The flat factor
   is Gaussian. Its potential in centered coordinates is a |z|²/2 up to
   translation and additive constants for the real metric convention.
   The factor shrinker has the same rate. The statement says holomorphic
   isometry. Compatibility of the soliton potential after centering, if given,
   is stronger and must concern the same isometry. Include k=0 and k=n.
2. Add positive definiteness of Ric at just one point (all nonzero real
   tangent vectors there). Get compactness of X. Use 1.2, exclude k>0 by
   a flat direction at that point and deduce compactness from the product.
3. Instead assume only constant scalar curvature. Obtain rigidity, here the
   user-approved direct product with compact positive Kähler–Einstein
   (Fano) factor and standard complex Gaussian, k complex, real dimension
   2k. The product realizes the paper's finite quotient with trivial group.
   Check the same product and potential and Einstein equation for that
   factor. Positive Ricci form represents positivity of the anticanonical
   bundle in this smooth compact convention. No Ricci sign supplied.
   The nonnegative Ricci step in the proof can also be used in its own right.

The client should consume these joint witnesses with precisely the above
inputs, checking the actual compactness, product identification, dimension
and curvature properties inside the definitions. The proof obligations
below must be derived, even when logically unnecessary for a different proof.

## Expected source argument and order

* Lines 167–179, 259–303, 539–558. With n=r+d obtain a single equivariant
  proper holomorphic fibration with compact connected fibres, invariant
  regular open base S of dimension d, proper surjective submersion on
  X°=π⁻¹(S) of full measure and dense, and descent of the complete flow
  Φ_s of Q to Ψ_s. The same fibres and base must carry all ensuing regular
  computations, including the descended field W and JW action. The full
  external algebraic structure theorem may be replaced by the analytic
  facts used. Obtaining π by first presupposing or proving the desired
  product, parallel Gaussian directions or the very saturation at issue
  would undo the requested proof order.
* Lines 321–394. For μ = π_*(ωⁿ/n!) on S identify its smooth positive
  density m as the fibre L² metric on the anticanonical direct image
  identified with K_S⁻¹. The vertical determinant cancels in that metric.
  Establish Θ_μ = −i∂∂̄ log m ≥ 0. The rank-one curvature input may use
  a proved alternative to the external theorem. For a complete real
  holomorphic flow with L_{JW}μ=0 the log normalized pullback density
  has second derivative −2Θ_μ(W,JW) along its orbits, including zeros.
  A lower bound on the future half-line then implies monotonicity.
* Lines 564–607. Let ε=e^(−2as). Positivity of Ric gives decreasing
  ω_s=ε Φ_s*ω bounded by ω for s≥0. With normalized f, F_s=ε f∘Φ_s
  tends locally uniformly to G, and U_s=2ε∫₀ˢ f∘Φ_t dt tends to G/a.
  We have ω_s=εω+i∂∂̄U_s and α=lim ω_s=i∂∂̄G/a with locally bounded
  coefficients and 0≤α≤ω_s. A shift of f does not change the limit.
  Restriction and plurisubharmonicity on compact connected fibres give
  G=π*b. Descend α=π*β with β=i∂∂̄b/a locally bounded. Need a genuine
  local positive lower bound on β or equivalent lower estimate for the
  densities, established before using the ultimate volume equality.
* Lines 397–537, 608–639. For η_s=ω_s−π*β use fibre integration and
  the mixed powers of εω and η_s on compact fibres, with the common
  unscaled V_F=∫_F ωʳ/r! (locally constant). Expand the normalized
  pushforward. The main term is ν=V_F βᵈ/d! and the remainder is
  nonnegative. Transgression via U_s−G/a, a local cutoff mass estimate
  for ε^(−r)π_*(η_s^(r+1)), and control of higher powers by the first
  excess power give local L¹ convergence. Account for the weak Hessians
  without assuming smoothness. The d=0 sum is empty. Smooth approximations
  or equivalent formulations of these estimates are possible.
  For this same π, μ_s=ε^(−r)π_*(ω_sⁿ/n!)=e^(−2ads) Ψ_s*μ ≥ν
  and μ_s tends to ν locally in L¹. Use the lower bound uniformly for
  s≥0 on each base compact and smoothness of μ_s. Equivariance and the
  Killing field JQ give JW-invariance. Apply the concavity result above
  to log(μ_s/μ) to get monotonicity, then ν≥μ_s for each fixed s≥0
  by convergence. Thus μ_s=ν=μ as measures for every s≥0, including zero.
  The attribution on line 620 points in the wrong direction. Curvature
  comes from lines 327–359, and concavity then uses curvature.
* Lines 640–702. By the projection formula on the same π, the pushforward
  of αᵈ/d! ∧ ωʳ/r! agrees with μ. Its density on X° relative to dV_g
  is the product of d eigenvalues in [0,1]. Zero pushforward of the
  nonnegative difference implies saturation a.e. on X°. Hence the real
  trace equation ΔG=2ad holds globally in distributions, using full
  measure and bounded coefficients. Elliptic regularity gives smooth G.
  The J-linear self-adjoint endomorphism P for α is an orthogonal
  projection of real rank 2d everywhere. Smooth descent gives a genuine
  Riemannian submersion on X° with vertical E=ker P and horizontal
  H=im P. Neither the initial ε-scaled flow nor μ_s is defined using P.
* Lines 703–741. The flow derivative identity dF_s=g_s(Q,·) passes to
  ∇G=PQ. Homogeneity and projection imply |∇G|²=2aG. The J-invariant
  Hessian component is a g(P·,·). The first Bochner equality and Ric≥0
  eliminate the complementary part to give Hess G=a g(P·,·).
* Lines 743–792. Closedness of ω−α gives horizontal integrability.
  The submersion and bracket give horizontal total geodesicity on X°,
  extended by density to all of X. Completeness and the Hessian equation
  on the horizontal leaves give their Euclidean geometry and hence flat
  regular base. Pullbacks of local flat holomorphic coordinates give
  harmonic functions with constant gradient lengths. A second Bochner
  argument gives parallel gradients spanning H, then ∇P=0 everywhere.
  External inputs, including global topology and de Rham, may be replaced
  or derived, but a local splitting or one only upstairs cannot suffice.
  Obtain the global J-compatible product for H,E, and show a compact
  regular fibre gives the full N slice. Restrict the product soliton
  equation, metric and Ricci sign to that same N. Here k=d.
* Lines 181–192 and 795–818. The first corollary uses the flat-direction
  obstruction above. For the second, first construct the full backward
  flow without assuming Ric≥0. Constant R and Hamilton yield an affine
  exponential law for f∘Φ_s. Integrating the derivative of the pulled
  back form gives Φ_s*ω=(Ric(ω)+e^(2as)i∂∂̄f)/a. Letting s→−∞ gives
  Ric≥0. Apply 1.2 and transfer scalar constancy to the same N.
  Integrate the traced equation there to obtain a harmonic, hence constant,
  factor potential and Ric_N=a g_N. The real trace reads
  Δ_N f_N=2a(n−k)−R_N. The formula on line 817 uses a dimension convention
  that must be adjusted if R and Δ are real traces.

This first version is preserved. No proposed final declarations or
implementation have been used to set these targets.

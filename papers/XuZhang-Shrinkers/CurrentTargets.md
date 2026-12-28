# Independent singular current and measure targets

Recorded before new candidate exposure. Source Xu–Zhang, supplied TeX 204–208, 305–315, 823–860 and 1197–1246. The following is a proposed proof route, based on source inspection through `3c04a405` and the pinned libraries. It has not been implemented or compiled.

## Meaning and acceptance

Let X be the affine variety in ℂᵈ, M its smooth locus, S the complement, j the inclusion and n = dim ℂ X. Write D = i∂∂̄. The continuous function F = f−f(o) satisfies D F = ω on M after rigidity. Prove its upper regularization from M agrees everywhere, then D F = ω for the **given** current on X. In particular D F is positive. A legitimate weak formulation uses upper regularization and positivity on ambient tests. Keep distinct the stronger assertion that F locally extends to an ambient plurisubharmonic function, or is subharmonic on every analytic disc including those contained in S. Equivalence on a normal space requires a removable-extension theorem or an explicitly accepted convention. I found no such equivalence on the pins.

The non-pluripolar product on the regular locus extended by zero over S is a possible convention for a normal variety. In this smooth-on-M setting it amounts to pushing forward the regular top wedge. This convention by itself supplies no proof that the locally bounded Bedford–Taylor product has no singular mass. A stronger route proves the recursive current identity below. No assertion about all pluripolar sets is needed for the paper's last equality once the top measure and nullity of S have been proved.

## Scalar test formulation

Use smooth compactly supported ambient real η and q = n−k complex linear forms ℓᵢ. Put αᵢ = D|ℓᵢ|². Test k-th powers against η α₁∧…∧α_q. These tests span all ambient real (q,q) tests. Prove this by polarizing the constant (1,1) coefficients, wedging them to obtain coordinate basis elements and taking real parts. Variable Dg factors then expand with smooth scalar coefficients. For a local chart of X restrict the support accordingly. A test on X may meet S.

Set T_k(η;g₁,…,g_q) = ∫_M η ωᵏ∧Dg₁∧…∧Dg_q / n!, with gᵢ = |ℓᵢ|² initially. All degrees use the **same** denominator. In coordinates use the symmetric determinant polarized so MD(A,…,A) = det A. The integrand against dV_g is η·MD(W,…,W,Dg₁,…,Dg_q)/det W for W the metric matrix. The rank-one specialization gives |det B|²/n! for the mixed determinant of n rows B, and dV_g in the standard real chart has factor 2ⁿ det W. Test both constants on standard affine space and n = 1. Prove positivity by rank-one decomposition of Hermitian positive semidefinite matrices, and tensoriality by the determinant transformation law.

The test law for the input current with local bounded potential ψ is ω(η α₁…α_{n−1})/n! = T₀(ψ;η,g₁,…,g_{n−1}). On supports avoiding S it also equals T₁(η;g). Do not assume this latter equality on all X. For powers the target recursion is

    T_k(η;g) = T_{k−1}(F;η,g).

The right side uses Dη and is compactly supported. This is precisely the weak definition D(F T_{k−1}) in these tests. For the regular IBP first prove symmetry for two compactly localized scalar tests in the smooth metric. `IsPositiveForm.integral_scaledGradient_divergence` gives the 2·trace identity. Multiply out the determinant using `measureOfVolume_independent` and polarize the remaining n−1 factors, using positive perturbations of ω by D|ℓ|². For noncompact M the derivative of the second test only needs localization near the first support. This mixed determinant and IBP work remains.

## Passing through S

Assume T_{k−1} locally finite with null S and scalar IBP symmetry. On a compact test neighbourhood take h a polynomial family cutting out S. Normalize u = log∑|hᵢ|² by subtracting an upper bound there. Put χ_j = θ(1+u/(j+1)) on M, zero at S. Take θ(s) = exp(1) s expNegInvGlue(s). It is smooth, zero on s ≤ 0, θ(1) = 1, with θ″(s) = exp(1−1/s)/s³ for s > 0. Thus both Dχ_j and D(χ_j²) are nonnegative. Use `expNegInvGlue.contDiff` and `localDDC_log_sum_sq_nonneg`. A bounded smooth step function is generally unsuitable for convexity. Check genuine ambient smoothness across S using vanishing on a neighbourhood, including the convention log 0 = 0.

Fix the positive rank-one tuple g. Write L(v) for the pointwise density of T_{k−1}(·;v,g). For nonnegative bump ρ equal to one on the test support,

    ∫ ρ L(χ_j) = ∫ χ_j L(ρ) → ∫ L(ρ) = 0.

Use compact localization for the constant one. The same holds for χ_j². Set E(a,b) = L(ab)−aL(b)−bL(a). Positivity gives E(a,a) ≥ 0 and 2|E(a,b)| ≤ t E(a,a)+t⁻¹E(b,b) for each t > 0. Hence the integral of |E(η,χ_j)| tends to zero, first sending j to infinity and then t to zero. The identity L(χ_j²) ≥ E(χ_j,χ_j) controls the cutoff term.

Regular IBP now gives T_k(χ_jη;g) = ∫ F L(χ_jη) → ∫ F L(η). For nonnegative bump η, Fatou first gives finite local mass. Dominated convergence then proves the recurrence for all η. The represented extension has no mass on S. For the next IBP symmetry apply the recurrence to η Dζ times the remaining constant factors and interchange Dη and Dζ on the right. When reducing this variable factor to constant forms explicitly prove D(η Dζ) = Dη∧Dζ by closedness under both differential operators. Coefficient expansion alone would leave derivative errors. At k = 1 repeat the passage using the defining test law for ψ instead of F. The same restriction on M yields the same limit, proving the full current equality. This needs bounded ψ on the local support, without differentiating ψ there. Use `lintegral_liminf_le` and `tendsto_integral_of_dominated_convergence` with genuine measurability and integrability.

## Base case from affine data

A closed integration current [X] of locally finite mass gives the T₀ symmetry directly. That geometric theorem is a dependency unless derived. The pinned `Orientation.integrationCurrent_comp_extDerivCLM` is on Euclidean open sets. It does not supply the singular statement.

A direct alternative first estimates rank-one completions v = (ℓ₁,…,ℓ_n). On each compact set the pushforward of the Jacobian-squared measure is bounded by a constant times Lebesgue measure on a bounded target. Use countably many disjoint Borel pieces of full-rank inverse-function charts and `lintegral_abs_det_fderiv_eq_addHaar_image`. Critical points have zero density. If v is algebraically dependent its image is null by `MvPolynomial.volume_setOfPred_eval_eq_zero`. Otherwise use `TauCeti.ringKrullDim_eq_toNat_trdeg` and `AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite`. Each ambient coordinate obeys a polynomial over ℂ[v]. Outside a single nonzero product of leading coefficients the product of their degrees bounds the number of possible coordinate tuples in a fibre. This provides the required uniform multiplicity.

For scalar symmetry fix u = (ℓ₁,…,ℓ_{n−1}). Since dim S ≤ n−2, take a nonzero polynomial P vanishing on u(S), multiplying relations over the finitely many irreducible components. Use a smooth cutoff in |P∘u|² that vanishes near zero and tends to one off zero. Every derivative hitting this cutoff wedges to zero against the n−1 fixed factors, so regular IBP applies with no derivative error. The omitted set is null for the tested densities by domination on compact sets by the sum of rank-one completions (u,z_j) and the same polynomial null-set lemma. This also handles rank deficiency. For S empty omit the cutoff. Treat dimension zero separately by counting measure. The affine-to-chart and determinant bridges in this argument are open.

## Final client

Obtain T_n = j_* dV_g as the recursively defined normalized measure and Ω_X = j_*Ω_M from the same dual frame. If φ = b+f on M check T_n = exp(−b) Ω_X on all Borel sets, including S. The shift in F leaves this constant unchanged. Verify local finiteness, allowing infinite total volume. A fake extension with an extra atom at a singular point must fail the test on a bump there. Neither the current nor an arbitrary singular top measure may be identified solely by its regular restriction.

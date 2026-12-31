# Xu–Zhang §4 · independent source expectation · stage 1

**Scope.** Lemmas 4.1, 4.2, 4.3 and 4.5, Remark 4.4, and the exact application in Theorem 1.5. This is a specification from the manuscript, before any candidate inspection. It gives no acceptance judgment.

**Exposure.** No inherited research conversation was present. Before the first command the platform automatically supplied a historical MEMORY_SUMMARY. Its Xu–Zhang entry explicitly said “Lemma 3.2 and Theorem 1.5 had generality limitations; consult the source.” This is prior high-level evaluative exposure about the target. It did not identify any particular limitation or disclose any proposed type, proof, test or supporting-lemma verdict. The summary also identified the historical project, branch, paused revision 47237b41, no PR or acceptance, earlier rollback to f054d378, handoff paths, experiment runs, the four target results, proof-order and reuse preferences, the dimension convention for Corollary 1.4, and status of smooth Sun–Zhang, scalar nonnegativity and topology work. No memory file, history, handoff, roadmap, candidate, search, other review or proof source was opened. The first two commands read the checkout AGENTS.md and ran the topic-free reviewer focus. The assignment named the scope, proof-order constraint and output path. The independence decision must take the automatic exposure into account.

**Edition.** Tongxin Xu and Zhenlei Zhang, *On the Structure of Kähler-Ricci Shrinkers*, undated local manuscript. SHA-256 of `../references/manuscript.tex` is `0f1758e9293cca53b79d0df8d3b2886a8b7530718785c48e6069b307c092f5cf`. SHA-256 of `../references/manuscript.pdf` is `12128f335a6759256a8e187772555e85449c84e3ae969f9ad58834252ee7e55c`. PDF metadata gives 12 December 2026. References below are TeX lines and printed body pages. The PDF contents lists §4 on p. 13, but the actual heading is on p. 11. I used the body. No external editions or errata were consulted.

## One geometric input throughout

Theorem 1.5 (204–208, p. 3), Definitions 2.3, 2.4 and 2.7 (260–277, 305–315, pp. 4–5) and §4 opening (821–860, pp. 11–12) quantify over **every** singular Kähler–Ricci shrinker on **any** polarized Fano cone. Use the identity Fano fibration, normal affine klt variety X, Q-Cartier anticanonical class, torus and unique fixed vertex o, with positive pairing of ξ with each occurring nonzero weight. Keep all points of X, its regular locus M and singular locus X ∖ M distinct. No isolated singularity, regular vertex, metric completeness of M, rational Reeb direction, nonnegative Ricci, preassigned Ricci-flat cone, or prior global potential is required.

Use the original ξ-invariant positive (1,1)-current ω with locally bounded potentials and smooth Kähler restriction on M. The original f₀ is continuous, proper, bounded below on X, smooth on M, with ξ = J∇f₀ there. Preserve the stated weighted integrability of every |∇f₀|ᵏ for k ≥ 0, including k = 0, and Ric(ω) + i∂∂̄f₀ = ω on M. The source does not specify an integer restriction on k. A formulation via integer moments should justify any extension it needs. The normalization of the shrinker equation is 1.

Take complex dimension n, dVg = ωⁿ/n!, μ = exp(−f) dVg, Δ_f v = Δ_g v − ⟨∇f,∇v⟩, div_μ W = div_g W − ⟨∇f,W⟩. Integrals on X of regular-locus data use this measure carried by M. Justify zero singular mass, 0 < μ(X) < ∞ and full support on M. Until Lemma 4.3 use f₀. Later μ refers to the shifted f. Keep real trace 2n. If dimension zero is admitted, the power n−1 needs a separate interpretation or a trivial point case, with empty punctured locus. No positive dimension restriction is stated explicitly.

Choose a positive integer m making L = K_X^(−m) a line bundle. Form H = exp(−mf) h_g with Θ_H/m = ω. The normalized local weights differ from bounded local potentials by pluriharmonic functions on M. Supply the normality/extension result needed for locally bounded weights on X. The torus action gives actual biholomorphisms Φ_t = exp(−itξ) on X for all real t preserving M and generated there by −Jξ = ∇f. Completeness here concerns this flow. Supply backward contraction to o from the cone data, including the weight-zero issue, when used below.

## Lemma 4.1 · singular cutoffs (862–914, pp. 12–13)

For every compact K ⊂ X, choose one neighborhood U of K and a sequence of smooth χⱼ on U ∩ M. Each vanishes near U ∩ (X ∖ M), with the neighborhood allowed to depend on j. Require 0 ≤ χⱼ ≤ 1, convergence to 1 locally uniformly on U ∩ M, and ∫_{K ∩ M}|∇χⱼ|² dμ → 0. K may meet the singular set. There is no global compact support requirement on χⱼ.

1. Use a proper resolution q isomorphic over M, a relatively compact U, and a divisor whose zero set covers the full exceptional preimage E = q⁻¹(X ∖ M) with no zeros off E. The proof needs full support even though the text says “supported on”. Arrange ℓ = log |σ|²_h ≤ 0 near q⁻¹(cl U), and F smooth convex nondecreasing with F = 0 through 0 and F(1) = 1. For j > 0 take χⱼ = F(1+ℓ/j) off E, extend by zero, then descend. Use properness for vanishing near singular points. Local uniform convergence is away from E.
2. Use T = (q*ω)^(n−1) and a nonnegative smooth η compactly supported in q⁻¹(U), equal to 1 near q⁻¹(K). Need positive closed current powers with locally finite mass, and control of exceptional-set mass for the limiting integral. Convexity and the curvature bound give i∂∂̄χⱼ ≥ −Cθ/j on the relevant compact region with fixed positive θ.
3. Integrate by parts against T. The cutoff energy with η equals ½∫ χⱼ² i∂∂̄η ∧ T − ∫ ηχⱼ i∂∂̄χⱼ ∧ T. Bound the latter contribution above by O(1/j). The former tends to zero by dominated convergence, no mass on E for the relevant trace measure, and closedness with compact support. Transfer to weighted g-energy using the Kähler gradient identity and local boundedness of f. The O(1/j) term alone gives no such rate for the whole energy.

## Lemma 4.2 · integration across singularities (917–1005, p. 13, (4.1))

For every smooth v on M with v and Δ_f v locally bounded up to X, prove finite ∫_{K ∩ M}|∇v|² dμ on each compact K ⊂ X. For **every** bounded ψ compactly supported in X, locally Lipschitz on M with finite weighted Dirichlet energy, prove integrability and
`∫ ψ Δ_f v dμ = −∫ ⟨∇ψ,∇v⟩ dμ`.
No support separation from the singular locus, global Lipschitz bound or initial ∇v energy hypothesis.

1. For K containing supp ψ descend a resolution cutoff equal to 1 near q⁻¹(K). Its support closure in X lies in K′ = q(supp η̃), and it has finite weighted energy from local mass of T. Apply 4.1 to K′. Products ηχⱼ extend by zero to smooth functions with compact support in M.
2. Test first with (ηχⱼ)²v on M. Absorb half the gradient term via Young's inequality to bound ∫ (ηχⱼ)²|∇v|² by C∫[(ηχⱼ)²+|∇(ηχⱼ)|²] uniformly in j. Use boundedness on K′ and the two cutoff estimates. Fatou on K proves local energy.
3. Test with χⱼψ via smooth approximation on M. The extra term is bounded in absolute value by ‖ψ‖∞ times the product of the two L² gradient norms on K, tending to zero by 4.1 and step 2. Use dominated convergence on the two other terms with local energy and Cauchy–Schwarz. Distinguish finite integrals from default values of integrals of nonintegrable functions.

## Lemma 4.3 and Remark 4.4 · normalization and volume character (1007–1094, p. 14, (4.2))

1. Affineness yields a global algebraic section of L nonzero at o. Choose one torus weight component s still nonzero there. Its closed invariant zero locus is empty by backward contraction of every orbit to o. Use this nowhere-zero frame, its inverse and the canonical measure Ω normalized by |s|_{h_g}^(2/m) Ω = dVg.
2. Set φ = −log |s|²_H / m. Obtain a locally bounded global plurisubharmonic potential smooth on M, i∂∂̄φ = ω and μ = e^(−φ)Ω. The weight gives **one real κ** with Φ_t*Ω = e^(κt)Ω for every t. Use ξ-invariance of μ and Ω to get ξφ = 0. Distinguish the character of Ω from the varying density of μ.
3. With dᶜφ = −dφ ∘ J use Cartan's identity 0 = −2df + d(∇f(φ)). Connectedness of M gives one constant. Shift f by half that discrepancy and rescale H accordingly so ∇f(φ) = 2f. Track the simultaneous shift of φ, constant rescaling of μ, unchanged derivatives, properness, moment assumptions and validity of 4.1–4.2. Then div_μ∇f = κ − 2f by differentiating the density, and Δ_g φ = 2n gives Δ_f φ = 2n − 2f.
4. On nonconstant regular orbits f is strictly increasing with finite backward limit. Integrating ∇f(φ) = 2f and boundedness of φ near o force this limit to vanish. Hence f > 0 on M ∖ {o}; for regular o use stationarity to obtain f(o) = 0. Handle singular o via continuity where needed. Monotonicity along the flow transports a local lower bound of φ to a global one. Scale the frame to make φ ≥ 0 and keep Ω normalized with that same frame. The shift is existential even for nonnormalized input f₀.
5. Remark 4.4 computes κ = 2n for standard ℂⁿ by dilating both real coordinates per complex coordinate. This is a normalization check only. General κ remains to be determined.

## Lemma 4.5 · moments, character and energy (1095–1195, p. 15)

Use the same normalized f, φ, κ, μ and Φ throughout. Write B = μ(X), with all integrals below taken against μ. Fix smooth nonincreasing θ on [0,∞) valued in [0,1], equal to 1 through 1 and 0 from 2 onwards. Put θ_R = θ(f/R) for R > 0. Properness gives compact support closure in X. Establish 4.2 eligibility separately for each test, including local finite energy of f, φ and φ−f from their equations, local bounds, and the chain and product rules.

1. Test Δ_f φ = 2n − 2f with θ_R. Obtain
   `∫ θ_R f = n∫ θ_R + (1/R)∫ f θ′(f/R) ≤ nB`.
   The error has magnitude at most 2‖θ′‖∞ μ{f ≥ R} → 0. Monotone convergence yields the **equality** ∫ f = nB, including finiteness.
2. Test the same equation with fθ_R. Obtain
   `∫ θ_R f² = (n+1)∫ θ_R f + (1/R)∫ f² θ′(f/R) ≤ (n+1)∫ f`.
   Monotone convergence gives **(4.3)** ∫ f² ≤ n(n+1)B. The source needs only this upper bound. No prior f-moment follows just from a bound on gradient moments.
3. For t > 0 integrate the difference of total masses of Φ_t*μ and μ. Use the derivative Φ_s*((κ−2f)μ), the fundamental theorem in s, and change of variables under each Φ_s. Justify signed Fubini by integrability of |κ−2f|, which follows from step 1, with the same total absolute integral after pullback. Get
   `0 = t(κB − 2∫ f)`.
   This uses invariance of *total* mass under a bijection. Pointwise invariance of μ under ∇f is generally false. Since B > 0 obtain κ = 2n and **(4.4)** Δ_f f = Δ_f φ = 2n − 2f, Δ_f(φ−f) = 0.
4. For R ≥ n test the equation for f with (R−f)₊. Account for its almost-everywhere gradient −1_{f<R}∇f, including the level set f = R. By step 1,
   `∫_{f<R}|∇f|² = 2R∫_{f≥R}(f−n) + 2∫_{f<R} f(f−n) ≤ 2∫ f(f−n) ≤ 2nB`.
   The first inequality uses f ≥ R ≥ n on the tail. The second uses both moments. Exhaust by sublevels for **(4.5)** ∫ |∇f|² ≤ 2nB. Finite gradient moments at the input give no sharp coefficient here.
5. For fixed a > 0 test Δ_f(φ−f) = 0 with θ_R exp(−aφ). Using ⟨∇f,∇φ⟩ = 2f gives
   `a∫ θ_R e^(−aφ)|∇φ|² = 2a∫ θ_R f e^(−aφ) + (1/R)∫ θ′(f/R)e^(−aφ)(2f−|∇f|²)`.
   The last term tends to zero by φ ≥ 0 and the established integrability of f and |∇f|². First let R → ∞ at fixed a, cancel the positive a, then let a ↓ 0. Monotone convergence gives ∫ |∇φ|² = 2∫ f = 2nB. Do not presume global φ-energy before this step.
6. Expand the square with the same mixed product. Then
   `0 ≤ ∫ |∇(φ−f)|² = ∫ |∇f|² − 2nB ≤ 0`.
   Use smoothness and positivity of the measure on every nonempty regular open set to pass from zero energy to pointwise zero gradient, then connectedness of M for one constant on all of M. The joint conclusion is κ = 2n and ∃ b ∈ ℝ, ∀ x ∈ M, φ(x)−f(x) = b.

## Intended client · Theorem 1.5 (1197–1247, p. 16)

From this b obtain i∂∂̄f = ω and dVg = CΩ with C = exp(−b) > 0 on M. Use the zero Ricci form of Ω to deduce Ric_g = 0. The shrinker equation, holomorphic gradient and mixed identity yield real Hess_g f = g and |∇f|² = 2f. Solve the orbital ODE, getting f ∘ Φ_t = exp(2t) f and Φ_t*ω = exp(2t)ω for all t **(4.6)**.

For r = √(2f) on M ∖ {o}, derive |∇r| = 1 and ∇f = r∇r. Each punctured regular orbit meets Σ = {r = 1} ∩ M once. The map (ρ,p) ↦ Φ_{log ρ}(p) identifies ((0,∞) × Σ, dρ² + ρ²g_Σ) isometrically with the punctured regular metric. Verify its smooth inverse using radius and backward flow, radial norm, orthogonality and tangential metric scaling. With ξ = J∇f the prescribed Reeb field is retained. This does not require compactness of the regular link or smoothness of r at the vertex.

Finally extend f = φ−b to X by continuity and uniqueness of plurisubharmonic extension, giving a nonnegative locally bounded global plurisubharmonic f. Justify that the Monge–Ampère measure of f and Ω give zero mass to X ∖ M. Extend (i∂∂̄f)ⁿ/n! = CΩ globally with the same constant. The conclusion concerns the **given ω** as a Ricci-flat Kähler cone metric in the pluripotential sense, combining the regular metric cone and global measure equation.

## Client tests for a later comparison

- Instantiate 4.1 at q(supp η̃) in 4.2, with K and the enlarged compact allowed to touch singularities. Verify local uniform convergence against arbitrary compact subsets of U ∩ M, the weighted energy limit on the original compact, and compact regular support of the products. Include empty singular locus and nonisolated singular sets.
- Instantiate 4.2 first for arbitrary admissible v and ψ, then for the four actual test pairs (φ,θ_R), (φ,fθ_R), (f,(R−f)₊) and (φ−f,θ_R exp(−aφ)). Obtain local energy and all integrability obligations without a hidden global assumption. A smooth-test-only statement misses the third pair.
- Starting from an arbitrary unnormalized shrinker, keep one choice of m, frame up to rescaling, Ω, shift, μ, φ and κ through 4.3, 4.5 and 1.5. Test an arbitrary additive constant in the Gaussian potential and the real factor 2n of the standard Reeb action. Neither the standard model nor a normalized character is an input to the general derivation.
- Check the proof dependencies as well as the final types. The two moments precede the integrated flow argument. The positive-part estimate precedes the exponential harmonic test. The regular cone construction precedes the final global measure extension. A caller should need no independently supplied integration formula, character value, moment or energy bound, equality up to a constant, or cone identification beyond the source hypotheses. Intermediate conditional lemmas need actual discharges at that caller.
- Test both a regular and a singular vertex, arbitrary allowed n, all real flow times, a strictly positive variable radius, and the global equation as equality of measures on X including the singular set. The intended endpoint cannot stop at a regular-locus tensor identity.

module

public import LeanGeometry.Ilmanen1995.HarmonicAnnularEnds
public import LeanGeometry.Ilmanen1995.BlowupAtlasLemma12
public import LeanGeometry.Ilmanen1995.BlowupAtlasRadialPunctureFilling
public import LeanGeometry.Ilmanen1995.BlowupAtlasUnconditionalEnds
public import TauCeti.Analysis.Complex.Conformal.ArgumentPrinciple
public import TauCeti.Analysis.Complex.Conformal.Hurwitz
public import TauCeti.Analysis.Complex.Conformal.Rouche
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Conformal uniformization of annular self-shrinker ends

Building on `HarmonicAnnularEnds.lean` (which constructs the positive smooth
`hodgeMatrix`-harmonic potential `v_lim` on `annulusOpen 0 (1 / 2)` and smooth local
isothermal coordinate charts), this module completes Sections 5c–6:

1. **Section 5c** (`polarHarmonicConj`, `harmonicConjExp`, `exists_harmonic_conjugate_exp`):
   from a smooth `a`-harmonic potential `v` on `annulusOpen ε r₀` with constant flux `2π`,
   constructs the single-valued `J_g`-holomorphic exponential map
   `Φ(z) = exp(-v(x) + i θ(x))`, proves its `C^∞` regularity via
   `exists_smooth_isothermal_chart_at`, computes its exact Jacobian
   `|det DΦ(z)| = exp(-2 v(x)) ⟨∇v(x), a(x) ∇v(x)⟩`, and establishes uniform convergence on
   exhausting compact sub-annuli.
2. **Section 5d** (`bijective_of_annulus_potential`, `exists_conformal_uniformization_on_punctured_disc`):
   proves finite-annulus bijectivity `Φ_n : A(ε_n, r₀) → A_ℂ(e^{-M_n}, 1)` via degree /
   multiplicity constancy and a radial bump test function; passes to the limit
   `Φ : A(0, r₀) → 𝔻*` via Hurwitz's theorem and the 1D vertical-segment capacity bound; and
   extracts a `C^∞` conformal punctured-disc reparametrization `Ψ = Φ⁻¹ : 𝔻* → A(0, r₀)` with
   finite Dirichlet energy on `ball 0 (3 / 4)` and limit `c` at `0`.
3. **Section 6** (`exists_conformal_punctured_disc_ends`):
   applies this to every annular end from `unconditional_theorem1_punctureFilling` to produce
   pairwise-disjoint conformal punctured-disc embeddings solving denominator-free eq. (5) on `𝔻*`.
-/

namespace LeanGeometry.Ilmanen1995

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti TauCeti.PDE
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Laplacian Manifold Matrix NNReal
  Topology

local notation "Plane" => ℝ × ℝ
local notation "P2" => EuclideanSpace ℝ (Fin 2)
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

/-! ## Section 1: Elementary Euclidean, annulus, polar, and maximum-principle helpers -/

section Helpers

@[simp] private lemma p2ToComplex_apply' (x : P2) :
    p2ToComplex x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
  simp [p2ToComplex, Fin.sum_univ_two, Complex.orthonormalBasisOneI, Complex.real_smul]

@[simp] private lemma p2ToComplex_symm_apply_0' (z : ℂ) : (p2ToComplex.symm z) 0 = z.re := by
  simp [p2ToComplex, Complex.orthonormalBasisOneI]

@[simp] private lemma p2ToComplex_symm_apply_1' (z : ℂ) : (p2ToComplex.symm z) 1 = z.im := by
  simp [p2ToComplex, Complex.orthonormalBasisOneI]

@[simp] private lemma p2ToComplex_e0' : p2ToComplex p2E0 = 1 := by simp [p2E0]
@[simp] private lemma p2ToComplex_e1' : p2ToComplex p2E1 = Complex.I := by simp [p2E1]

@[simp] private lemma p2E0_apply_0 : p2E0 0 = 1 := by simp [p2E0]
@[simp] private lemma p2E0_apply_1 : p2E0 1 = 0 := by simp [p2E0]
@[simp] private lemma p2E1_apply_0 : p2E1 0 = 0 := by simp [p2E1]
@[simp] private lemma p2E1_apply_1 : p2E1 1 = 1 := by simp [p2E1]

private lemma p2_eq_lin_comb' (v : P2) : v = v 0 • p2E0 + v 1 • p2E1 := by
  ext i; fin_cases i <;> simp [p2E0, p2E1]

private lemma p2_inner_eq' (v w : P2) : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma p2_norm_sq_eq' (v : P2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, p2_inner_eq']; ring

private lemma p2_gradient_apply_0' (ψ : P2 → ℝ) (x : P2) :
    (∇ ψ x) 0 = fderiv ℝ ψ x p2E0 := by
  have h : ⟪∇ ψ x, p2E0⟫_ℝ = fderiv ℝ ψ x p2E0 := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  rw [p2_inner_eq'] at h; simpa using h

private lemma p2_gradient_apply_1' (ψ : P2 → ℝ) (x : P2) :
    (∇ ψ x) 1 = fderiv ℝ ψ x p2E1 := by
  have h : ⟪∇ ψ x, p2E1⟫_ℝ = fderiv ℝ ψ x p2E1 := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  rw [p2_inner_eq'] at h; simpa using h

private lemma dotProduct_eq_p2_inner (u v : P2) :
    dotProduct u.ofLp v.ofLp = ⟪u, v⟫_ℝ := by
  rw [dotProduct, Fin.sum_univ_two, p2_inner_eq']

private lemma p2_mem_annulusOpen {r₁ r₂ : ℝ} {x : P2} :
    x ∈ (annulusOpen r₁ r₂ : Set P2) ↔ r₁ < ‖x‖ ∧ ‖x‖ < r₂ := by
  change x ∈ ball (0 : P2) r₂ \ closedBall (0 : P2) r₁ ↔ r₁ < ‖x‖ ∧ ‖x‖ < r₂
  simp [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, and_comm]

private lemma p2_isBounded_annulusOpen (r₁ r₂ : ℝ) :
    Bornology.IsBounded (annulusOpen r₁ r₂ : Set P2) :=
  Metric.isBounded_ball.subset Set.sdiff_subset

private lemma p2_closure_annulusOpen_subset {r₁ r₂ : ℝ} :
    closure (annulusOpen r₁ r₂ : Set P2) ⊆ closedBall (0 : P2) r₂ \ ball (0 : P2) r₁ := by
  have hcl : IsClosed (closedBall (0 : P2) r₂ \ ball (0 : P2) r₁) :=
    isClosed_closedBall.sdiff isOpen_ball
  refine closure_minimal (fun x hx ↦ ?_) hcl
  have hx' := p2_mem_annulusOpen.mp hx
  exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx'.2.le,
    by simp [Metric.mem_ball, dist_zero_right, not_lt.mpr hx'.1.le]⟩

private lemma p2_frontier_annulusOpen_subset {r₁ r₂ : ℝ} :
    frontier (annulusOpen r₁ r₂ : Set P2) ⊆ Metric.sphere (0 : P2) r₁ ∪ Metric.sphere (0 : P2) r₂ := by
  intro x ⟨hx_cl, hx_int⟩
  have h1 := p2_closure_annulusOpen_subset hx_cl
  have hle : ‖x‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using h1.1
  have hge : r₁ ≤ ‖x‖ := by
    have := h1.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; exact this
  rw [(annulusOpen r₁ r₂).isOpen.interior_eq] at hx_int
  by_cases hlt1 : r₁ < ‖x‖
  · right
    have hge2 : r₂ ≤ ‖x‖ := by
      by_contra hlt2; push Not at hlt2
      exact hx_int (p2_mem_annulusOpen.mpr ⟨hlt1, hlt2⟩)
    rw [Metric.mem_sphere, dist_zero_right]; linarith
  · left
    rw [Metric.mem_sphere, dist_zero_right]; linarith

private lemma polarDir_apply_0 (θ : ℝ) : (polarDir θ) 0 = Real.cos θ := by
  simp [polarDir]

private lemma polarDir_apply_1 (θ : ℝ) : (polarDir θ) 1 = Real.sin θ := by
  simp [polarDir]

private lemma p2ToComplex_polarDir (θ : ℝ) :
    p2ToComplex (polarDir θ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  simp [polarDir]

private lemma p2ToComplex_smul_polarDir (r θ : ℝ) :
    p2ToComplex (r • polarDir θ) = Complex.polarCoord.symm (r, θ) := by
  rw [map_smul, Complex.real_smul, p2ToComplex_polarDir, Complex.polarCoord_symm_apply]

private lemma p2ToComplex_symm_polarCoord (r θ : ℝ) :
    p2ToComplex.symm (Complex.polarCoord.symm (r, θ)) = r • polarDir θ := by
  rw [← p2ToComplex_smul_polarDir, p2ToComplex.symm_apply_apply]

private lemma polarDir_norm (θ : ℝ) : ‖polarDir θ‖ = 1 := by
  have h : ‖polarDir θ‖ ^ 2 = 1 := by
    rw [p2_norm_sq_eq', polarDir_apply_0, polarDir_apply_1, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (polarDir θ)]

private lemma polarDir_add_two_pi (θ : ℝ) : polarDir (θ + 2 * Real.pi) = polarDir θ := by
  ext i; fin_cases i <;> simp [polarDir, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma hasDerivAt_polarDir (θ : ℝ) :
    HasDerivAt polarDir (-Real.sin θ • p2E0 + Real.cos θ • p2E1) θ := by
  have h0 : HasDerivAt (fun t : ℝ ↦ Real.cos t • p2E0) (-Real.sin θ • p2E0) θ :=
    (Real.hasDerivAt_cos θ).smul_const p2E0
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin t • p2E1) (Real.cos θ • p2E1) θ :=
    (Real.hasDerivAt_sin θ).smul_const p2E1
  exact h0.add h1

private lemma contDiff_polarDir : ContDiff ℝ ∞ polarDir :=
  ((Real.contDiff_cos).smul contDiff_const).add ((Real.contDiff_sin).smul contDiff_const)

private lemma polarDir_arg_eq {x : P2} (hx : x ≠ 0) :
    ‖x‖ • polarDir (Complex.arg (p2ToComplex x)) = x := by
  have _ := hx
  apply p2ToComplex.injective
  rw [p2ToComplex_smul_polarDir, Complex.polarCoord_symm_apply]
  have hnorm : ‖p2ToComplex x‖ = ‖x‖ := p2ToComplex.norm_map x
  rw [← hnorm]
  simp

private lemma matrixBilinearForm_eq_sum (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : P2) :
    matrixBilinearForm M u v = dotProduct u.ofLp (M *ᵥ v.ofLp) := by
  rw [matrixBilinearForm_apply]

private lemma matrix_2x2_decomp {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M.IsSymm) (hpos : 0 < M 0 0) (hdet : 0 ≤ M.det) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    let v₁ : P2 := M 0 0 • p2E0 + M 0 1 • p2E1
    ∑ i : Fin 2, ∑ j : Fin 2, M i j * H i j =
      (1 / M 0 0) * (∑ i : Fin 2, ∑ j : Fin 2, v₁ i * v₁ j * H i j) +
        (M.det / M 0 0) * H 1 1 := by
  have _ := hdet
  intro v₁
  have h10 : M 1 0 = M 0 1 := by
    have := congrFun (congrFun hsym 0) 1
    simpa [Matrix.transpose_apply] using this
  have hdet_eq : M.det = M 0 0 * M 1 1 - M 0 1 * M 0 1 := by
    rw [Matrix.det_fin_two, h10]
  have hv0 : v₁.ofLp 0 = M 0 0 := by simp [v₁]
  have hv1 : v₁.ofLp 1 = M 0 1 := by simp [v₁]
  simp only [Fin.sum_univ_two, hv0, hv1, h10, hdet_eq]
  field_simp [hpos.ne']
  ring

private lemma hessian_quad_nonpos_of_isLocalMax {w : P2 → ℝ} {x₀ : P2}
    (hw : ContDiffAt ℝ 2 w x₀) (hmax : IsLocalMax w x₀) (v : P2) :
    fderiv ℝ (fun y ↦ fderiv ℝ w y v) x₀ v ≤ 0 := by
  let γ : ℝ → ℝ := fun t ↦ w (x₀ + t • v)
  have hγ_max : IsLocalMax γ 0 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ x₀ + t • v) 0 := by fun_prop
    have hmax' : ∀ᶠ y in 𝓝 x₀, w y ≤ w x₀ := hmax
    filter_upwards [hcont.tendsto.eventually (by simpa using hmax')] with t ht
    simpa [γ] using ht
  have hw_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ w y := by
    have h1 := hw.eventually (by simp)
    filter_upwards [h1] with y hy using hy.differentiableAt (by simp)
  have hγ_d1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (fderiv ℝ w (x₀ + t • v) v) t := by
    have hcont : ContinuousAt (fun t : ℝ ↦ x₀ + t • v) 0 := by fun_prop
    filter_upwards [hcont.tendsto.eventually (by simpa using hw_ev)] with t ht
    have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v |>.const_add x₀
    exact ht.hasFDerivAt.comp_hasDerivAt t hline
  have hγ'_0 : deriv γ 0 = 0 := hγ_max.deriv_eq_zero
  have hfd_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ w y v) x₀ :=
    ((ContinuousLinearMap.apply ℝ ℝ v).differentiableAt).comp x₀
      ((hw.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt (by norm_num))
  have hline0 : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x₀
  have hγ_d2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ w (x₀ + t • v) v)
      (fderiv ℝ (fun y ↦ fderiv ℝ w y v) x₀ v) 0 := by
    have hfd_at : HasFDerivAt (fun y ↦ fderiv ℝ w y v) (fderiv ℝ (fun y ↦ fderiv ℝ w y v) x₀) (x₀ + (0 : ℝ) • v) := by
      simpa using hfd_diff.hasFDerivAt
    exact hfd_at.comp_hasDerivAt 0 hline0
  -- If the second derivative at 0 were strictly positive, then γ'(t) > 0 for small t > 0
  -- and γ'(0) = 0, forcing γ(t) > γ(0) for small t > 0, contradicting hγ_max.
  by_contra hpos
  push Not at hpos
  have hγ'_eq : deriv γ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ w (x₀ + t • v) v :=
    hγ_d1.mono fun t ht ↦ ht.deriv
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hγ_d2).eventually (Ioi_mem_nhds hpos)
  have hmem_max : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ≤ γ 0 ∧ HasDerivAt γ (fderiv ℝ w (x₀ + t • v) v) t :=
    (eventually_nhdsWithin_of_eventually_nhds hγ_max).and
      (eventually_nhdsWithin_of_eventually_nhds hγ_d1)
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv γ t := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (fderiv ℝ w (x₀ + t • v) v - fderiv ℝ w (x₀ + (0 : ℝ) • v) v) := by
      have hsub := hslope.filter_mono (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := {0}ᶜ) fun t ht ↦ ne_of_gt ht)
      simpa [zero_add, smul_eq_mul] using hsub
    have h2 := eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ)) hγ'_eq
    filter_upwards [h1, h2, self_mem_nhdsWithin] with t ht1 ht2 htpos
    rw [ht2]
    have h0 : fderiv ℝ w (x₀ + (0 : ℝ) • v) v = 0 := by
      have hs0 : deriv γ 0 = fderiv ℝ w (x₀ + (0 : ℝ) • v) v := hγ'_eq.self_of_nhds
      rw [← hs0, hγ'_0]
    rw [h0, sub_zero] at ht1
    have hpos_mul : 0 < t * (t⁻¹ * fderiv ℝ w (x₀ + t • v) v) := mul_pos htpos ht1
    rwa [← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul] at hpos_mul
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp (hpos_ev.and hmem_max)
  have hmono : StrictMonoOn γ (Icc 0 (δ / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2)) ?_ ?_
    · intro t ht
      have hdist : t ∈ ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
      by_cases ht0 : t = 0
      · subst ht0; exact (hγ_d1.self_of_nhds).continuousAt.continuousWithinAt
      · exact ((hδ_prop ⟨hdist, lt_of_le_of_ne ht.1 (Ne.symm ht0)⟩).2.2).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hdist : t ∈ ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]
      exact (hδ_prop ⟨hdist, ht.1⟩).1
  have hlt : γ 0 < γ (δ / 2) :=
    hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hle : γ (δ / 2) ≤ γ 0 :=
    (hδ_prop ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith,
      by change 0 < δ / 2; linarith⟩).2.1
  linarith

private lemma varDivGrad_eq_trace_hessian_of_fderiv_eq_zero
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {w : P2 → ℝ} {x₀ : P2}
    (ha : ∀ i j, DifferentiableAt ℝ (fun x ↦ a x i j) x₀)
    (hw : ContDiffAt ℝ 2 w x₀) (hgrad0 : fderiv ℝ w x₀ = 0) :
    varDivGrad a w x₀ =
      ∑ i : Fin 2, ∑ j : Fin 2,
        a x₀ i j * fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single j 1)) x₀
          (EuclideanSpace.single i 1) := by
  have hg_diff (j : Fin 2) : DifferentiableAt ℝ (fun y ↦ (∇ w y) j) x₀ := by
    have heq : (fun y ↦ (∇ w y) j) = fun y ↦ fderiv ℝ w y (EuclideanSpace.single j 1) := by
      ext y; fin_cases j
      · exact p2_gradient_apply_0' w y
      · exact p2_gradient_apply_1' w y
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ _).differentiableAt.comp x₀
      ((hw.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt (by norm_num))
  have hg0 (j : Fin 2) : (∇ w x₀) j = 0 := by
    fin_cases j
    · change (∇ w x₀) 0 = 0; rw [p2_gradient_apply_0', hgrad0]; simp
    · change (∇ w x₀) 1 = 0; rw [p2_gradient_apply_1', hgrad0]; simp
  have hcomp (i : Fin 2) :
      fderiv ℝ (fun y ↦ (a y *ᵥ (∇ w y).ofLp) i) x₀ (EuclideanSpace.single i 1) =
        ∑ j : Fin 2, a x₀ i j *
          fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single j 1)) x₀
            (EuclideanSpace.single i 1) := by
    have heq : (fun y ↦ (a y *ᵥ (∇ w y).ofLp) i) =
        fun y ↦ a y i 0 * (∇ w y) 0 + a y i 1 * (∇ w y) 1 := by
      ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    have hd0 := ((ha i 0).hasFDerivAt.mul (hg_diff 0).hasFDerivAt)
    have hd1 := ((ha i 1).hasFDerivAt.mul (hg_diff 1).hasFDerivAt)
    have hsum := (hd0.add hd1).fderiv
    change fderiv ℝ (((fun x ↦ a x i 0) * fun y ↦ (∇ w y).ofLp 0) +
      ((fun x ↦ a x i 1) * fun y ↦ (∇ w y).ofLp 1)) x₀ (EuclideanSpace.single i 1) = _
    rw [hsum]
    simp only [add_apply, smul_apply, smul_eq_mul,
      hg0 0, hg0 1, zero_mul, add_zero, Fin.sum_univ_two]
    congr 1
    · congr 1
      have : (fun y ↦ (∇ w y) 0) = fun y ↦ fderiv ℝ w y (EuclideanSpace.single 0 1) := by
        ext y; exact p2_gradient_apply_0' w y
      rw [this]
    · congr 1
      have : (fun y ↦ (∇ w y) 1) = fun y ↦ fderiv ℝ w y (EuclideanSpace.single 1 1) := by
        ext y; exact p2_gradient_apply_1' w y
      rw [this]
  rw [varDivGrad, Fin.sum_univ_two]
  change fderiv ℝ (fun y ↦ (a y *ᵥ (∇ w y).ofLp) 0) x₀ (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun y ↦ (a y *ᵥ (∇ w y).ofLp) 1) x₀ (EuclideanSpace.single 1 1) = _
  rw [hcomp 0, hcomp 1]

private lemma varDivGrad_add
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {u v : P2 → ℝ} {x : P2}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y ↦ a y i j) x)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    varDivGrad a (fun y ↦ u y + v y) x = varDivGrad a u x + varDivGrad a v x := by
  have hu_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hv_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y :=
    (hv.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hcomp_eq (k : Fin 2) :
      (fun y ↦ (a y *ᵥ (∇ (fun z ↦ u z + v z) y).ofLp) k) =ᶠ[𝓝 x]
        fun y ↦ (a y *ᵥ (∇ u y).ofLp) k + (a y *ᵥ (∇ v y).ofLp) k := by
    filter_upwards [hu_ev, hv_ev] with y huy hvy
    have hgr : ∇ (fun z ↦ u z + v z) y = ∇ u y + ∇ v y := by
      dsimp only [gradient]
      rw [fderiv_fun_add huy hvy, map_add]
    rw [hgr]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hdiff (w : P2 → ℝ) (hw : ContDiffAt ℝ 2 w x) (k : Fin 2) :
      DifferentiableAt ℝ (fun y ↦ (a y *ᵥ (∇ w y).ofLp) k) x := by
    have heq : (fun y ↦ (a y *ᵥ (∇ w y).ofLp) k) =
        fun y ↦ a y k 0 * fderiv ℝ w y p2E0 + a y k 1 * fderiv ℝ w y p2E1 := by
      ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        p2_gradient_apply_0', p2_gradient_apply_1']
    rw [heq]
    have hfd := (hw.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt (by norm_num)
    exact ((ha k 0).mul ((ContinuousLinearMap.apply ℝ ℝ p2E0).differentiableAt.comp x hfd)).add
      ((ha k 1).mul ((ContinuousLinearMap.apply ℝ ℝ p2E1).differentiableAt.comp x hfd))
  have h0 : fderiv ℝ (fun y ↦ (a y *ᵥ (∇ (fun z ↦ u z + v z) y).ofLp) 0) x p2E0 =
      fderiv ℝ (fun y ↦ (a y *ᵥ (∇ u y).ofLp) 0) x p2E0 +
      fderiv ℝ (fun y ↦ (a y *ᵥ (∇ v y).ofLp) 0) x p2E0 := by
    rw [(hcomp_eq 0).fderiv_eq, fderiv_fun_add (hdiff u hu 0) (hdiff v hv 0),
      add_apply]
  have h1 : fderiv ℝ (fun y ↦ (a y *ᵥ (∇ (fun z ↦ u z + v z) y).ofLp) 1) x p2E1 =
      fderiv ℝ (fun y ↦ (a y *ᵥ (∇ u y).ofLp) 1) x p2E1 +
      fderiv ℝ (fun y ↦ (a y *ᵥ (∇ v y).ofLp) 1) x p2E1 := by
    rw [(hcomp_eq 1).fderiv_eq, fderiv_fun_add (hdiff u hu 1) (hdiff v hv 1),
      add_apply]
  rw [varDivGrad, varDivGrad, varDivGrad, h0, h1]; ring

/-- Classical weak maximum principle for `varDivGrad a u = 0` on an annulus `annulusOpen r₁ r₂`. -/
private lemma divGrad_le_zero_of_frontier_le_zero
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {V : Set P2} {lam Lam r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hV_open : IsOpen V)
    (hcl_V : closedBall (0 : P2) r₂ \ ball (0 : P2) r₁ ⊆ V)
    (hell : UniformlyEllipticOn V a lam Lam)
    (hsym : ∀ x ∈ V, (a x).IsSymm)
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) V)
    {u : P2 → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (annulusOpen r₁ r₂ : Set P2))
    (hdiv : ∀ x ∈ (annulusOpen r₁ r₂ : Set P2), varDivGrad a u x = 0)
    (hbd : ∀ x ∈ frontier (annulusOpen r₁ r₂ : Set P2),
      ∃ L : ℝ, L ≤ 0 ∧ Tendsto u (𝓝[(annulusOpen r₁ r₂ : Set P2)] x) (𝓝 L)) :
    ∀ x ∈ (annulusOpen r₁ r₂ : Set P2), u x ≤ 0 := by
  let Ω : Set P2 := annulusOpen r₁ r₂
  let cl : Set P2 := closedBall (0 : P2) r₂ \ ball (0 : P2) r₁
  have hcl_cpt : IsCompact cl := (isCompact_closedBall (0 : P2) r₂).diff isOpen_ball
  have hdiv_cont : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ a y 0 0) x p2E0 +
      fderiv ℝ (fun y ↦ a y 1 0) x p2E1) cl := by
    have h0 : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ a y 0 0) x p2E0) V :=
      (ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn
        (((ha_cd 0 0).fderiv_of_isOpen hV_open (m := (0 : ℕ∞ω)) (by norm_num)).continuousOn)
    have h1 : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ a y 1 0) x p2E1) V :=
      (ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn
        (((ha_cd 1 0).fderiv_of_isOpen hV_open (m := (0 : ℕ∞ω)) (by norm_num)).continuousOn)
    exact (h0.add h1).mono hcl_V
  obtain ⟨B, hB⟩ := hcl_cpt.exists_bound_of_continuousOn hdiv_cont
  have hlam : 0 < lam := hell.pos
  let α : ℝ := (max B 0 + 1) / lam
  have hα_pos : 0 < α := by positivity
  let ψ : P2 → ℝ := fun x ↦ Real.exp (α * x 0)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    Real.contDiff_exp.comp (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : P2 →L[ℝ] ℝ).contDiff)
  have hψ_div_pos : ∀ x ∈ Ω, 0 < varDivGrad a ψ x := by
    intro x hx
    have hxcl : x ∈ cl := p2_closure_annulusOpen_subset (subset_closure hx)
    have hxV : x ∈ V := hcl_V hxcl
    have ha_diff (i j : Fin 2) : DifferentiableAt ℝ (fun y ↦ a y i j) x :=
      ((ha_cd i j).contDiffAt (hV_open.mem_nhds hxV)).differentiableAt (by simp)
    have hψ_grad (y : P2) : ∇ ψ y = (α * ψ y) • p2E0 := by
      let p0 : P2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
      have hfd : HasFDerivAt ψ ((α * ψ y) • p0) y := by
        have hlin : HasFDerivAt (fun z : P2 ↦ α * z 0) (α • p0) y :=
          p0.hasFDerivAt.const_mul α
        have h1 := (Real.hasDerivAt_exp (α * y 0)).comp_hasFDerivAt y hlin
        refine h1.congr_fderiv ?_
        ext v; simp [ψ, p0]; ring
      ext i; fin_cases i
      · change (∇ ψ y).ofLp 0 = _; rw [p2_gradient_apply_0', hfd.fderiv]; simp [p0]
      · change (∇ ψ y).ofLp 1 = _; rw [p2_gradient_apply_1', hfd.fderiv]; simp [p0]
    have hcomp (k : Fin 2) :
        (fun y ↦ (a y *ᵥ (∇ ψ y).ofLp) k) = fun y ↦ a y k 0 * (α * ψ y) := by
      ext y; rw [hψ_grad y]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hterm (k : Fin 2) (v : P2) :
        fderiv ℝ (fun y ↦ (a y *ᵥ (∇ ψ y).ofLp) k) x v =
          fderiv ℝ (fun y ↦ a y k 0) x v * (α * ψ x) +
          a x k 0 * (α * (α * ψ x * v 0)) := by
      rw [hcomp k]
      let p0 : P2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
      have hlin : HasFDerivAt (fun z : P2 ↦ α * z 0) (α • p0) x :=
        p0.hasFDerivAt.const_mul α
      have hψ_d : HasFDerivAt (fun y ↦ α * ψ y) ((α * (α * ψ x)) • p0) x := by
        have h1 : HasFDerivAt ψ ((α * ψ x) • p0) x := by
          refine ((Real.hasDerivAt_exp (α * x 0)).comp_hasFDerivAt x hlin).congr_fderiv ?_
          ext w; simp [ψ, p0]; ring
        refine (h1.const_mul α).congr_fderiv ?_
        ext w; simp [mul_assoc]
      rw [fderiv_fun_mul (ha_diff k 0) hψ_d.differentiableAt, hψ_d.fderiv]
      simp [p0, smul_eq_mul]; ring
    rw [varDivGrad, hterm 0 p2E0, hterm 1 p2E1]
    simp only [p2E0_apply_0, p2E1_apply_0, mul_one, mul_zero, add_zero]
    have ha00 : lam ≤ a x 0 0 := by
      have h1 := hell.lower_bound hxV p2E0
      have hnorm : ‖p2E0‖ ^ 2 = 1 := by rw [p2_norm_sq_eq']; simp
      rw [hnorm, mul_one, Matrix.toQuadraticForm'_apply] at h1
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h1
    have hbd_x : -(max B 0) ≤ fderiv ℝ (fun y ↦ a y 0 0) x p2E0 +
        fderiv ℝ (fun y ↦ a y 1 0) x p2E1 := by
      have h1 := (abs_le.mp (show |fderiv ℝ (fun y ↦ a y 0 0) x p2E0 +
          fderiv ℝ (fun y ↦ a y 1 0) x p2E1| ≤ B by simpa [Real.norm_eq_abs] using hB x hxcl)).1
      linarith [le_max_left B 0]
    have hψ_pos : 0 < ψ x := Real.exp_pos _
    have hcoef : 0 < α * (fderiv ℝ (fun y ↦ a y 0 0) x p2E0 +
        fderiv ℝ (fun y ↦ a y 1 0) x p2E1 + α * a x 0 0) := by
      refine mul_pos hα_pos ?_
      have hαlam : α * lam = max B 0 + 1 := by dsimp [α]; field_simp [hlam.ne']
      nlinarith [mul_le_mul_of_nonneg_left ha00 hα_pos.le]
    nlinarith
  have hle_delta : ∀ δ : ℝ, 0 < δ → ∀ x ∈ Ω, u x ≤ δ * Real.exp (α * r₂) := by
    intro δ hδ
    let M : ℝ := δ * Real.exp (α * r₂)
    classical
    let w_ext : P2 → ℝ := fun x ↦ if x ∈ Ω then max (u x) 0 + δ * ψ x else δ * ψ x
    have hw_cont : ContinuousOn w_ext (closure Ω) := by
      intro x hx
      by_cases hxΩ : x ∈ Ω
      · have hu_ca : ContinuousAt u x := hu_cd.continuousOn.continuousAt ((annulusOpen r₁ r₂).isOpen.mem_nhds hxΩ)
        have hψ_ca : ContinuousAt ψ x := hψ_cd.continuous.continuousAt
        have h1 : ContinuousAt (fun y : P2 ↦ max (u y) 0 + δ * ψ y) x :=
          (hu_ca.max (continuousAt_const (y := (0 : ℝ)))).add ((continuousAt_const (y := δ)).mul hψ_ca)
        refine (h1.congr ?_).continuousWithinAt
        filter_upwards [(annulusOpen r₁ r₂).isOpen.mem_nhds hxΩ] with y hy
        dsimp only [w_ext]; rw [ite_eq_left hy]
      · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [(annulusOpen r₁ r₂).isOpen.interior_eq]⟩
        obtain ⟨L, hL, htL⟩ := hbd x hxfr
        have hmax_t : Tendsto (fun y ↦ max (u y) 0) (𝓝[Ω] x) (𝓝 0) := by
          simpa [max_eq_right hL] using htL.max (tendsto_const_nhds (x := (0 : ℝ)))
        have ht_w : Tendsto w_ext (𝓝[closure Ω] x) (𝓝 (δ * ψ x)) := by
          rw [Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          have h1 := Metric.tendsto_nhdsWithin_nhds.mp hmax_t (ε / 2) (by linarith)
          have h2 := Metric.eventually_nhds_iff.mp
            ((continuousAt_const.mul hψ_cd.continuous.continuousAt).tendsto.eventually
              (Metric.ball_mem_nhds (δ * ψ x) (half_pos hε)))
          obtain ⟨δ₁, hδ₁, h1'⟩ := h1
          obtain ⟨δ₂, hδ₂, h2'⟩ := h2
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist ↦ ?_⟩
          have hd2 : dist (δ * ψ y) (δ * ψ x) < ε / 2 := h2' (lt_of_lt_of_le hdist (min_le_right _ _))
          by_cases hyΩ : y ∈ Ω
          · have hd1 := h1' hyΩ (lt_of_lt_of_le hdist (min_le_left _ _))
            simp only [w_ext, hyΩ, ↓reduceIte, Real.dist_eq] at hd1 hd2 ⊢
            rw [show max (u y) 0 + δ * ψ y - δ * ψ x = max (u y) 0 + (δ * ψ y - δ * ψ x) by ring]
            exact (abs_add_le _ _).trans_lt (by rw [sub_zero] at hd1; linarith)
          · simp only [w_ext, hyΩ, ↓reduceIte]
            exact hd2.trans (by linarith)
        simpa [ContinuousWithinAt, w_ext, hxΩ] using ht_w
    have hΩ_ne : (closure Ω).Nonempty := by
      refine ⟨((r₁ + r₂) / 2) • p2E0, subset_closure (p2_mem_annulusOpen.mpr ?_)⟩
      have hnorm : ‖((r₁ + r₂) / 2) • p2E0‖ = (r₁ + r₂) / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith),
          show ‖p2E0‖ = 1 by have : ‖p2E0‖ ^ 2 = 1 := by rw [p2_norm_sq_eq']; simp
                             nlinarith [norm_nonneg p2E0], mul_one]
      rw [hnorm]; constructor <;> linarith
    obtain ⟨x_max, hx_max_cl, hx_max⟩ :=
      (hcl_cpt.of_isClosed_subset isClosed_closure p2_closure_annulusOpen_subset).exists_isMaxOn
        hΩ_ne hw_cont
    have hbound_max : w_ext x_max ≤ M := by
      by_contra hgt; push Not at hgt
      have hψ_le_M : ∀ x ∈ closure Ω, δ * ψ x ≤ M := fun x hx ↦ by
        have hxcl := p2_closure_annulusOpen_subset hx
        have hxnorm : ‖x‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hxcl.1
        have hx0 : x 0 ≤ r₂ := (le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x (0 : Fin 2)).trans hxnorm)
        dsimp [M, ψ]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx0 hα_pos.le)) hδ.le
      have hx_Ω : x_max ∈ Ω := by
        by_contra hnot
        have : w_ext x_max = δ * ψ x_max := by simp [w_ext, hnot]
        linarith [hψ_le_M x_max hx_max_cl]
      have hu_pos : 0 < u x_max := by
        by_contra hle; push Not at hle
        have : w_ext x_max = δ * ψ x_max := by simp [w_ext, hx_Ω, max_eq_right hle]
        linarith [hψ_le_M x_max hx_max_cl]
      let w : P2 → ℝ := fun y ↦ u y + δ * ψ y
      have hw_loc_max : IsLocalMax w x_max := by
        have hu_ca : ContinuousAt u x_max :=
          hu_cd.continuousOn.continuousAt ((annulusOpen r₁ r₂).isOpen.mem_nhds hx_Ω)
        have hpos_ev := hu_ca.eventually (Ioi_mem_nhds hu_pos)
        filter_upwards [(annulusOpen r₁ r₂).isOpen.mem_nhds hx_Ω, hpos_ev] with y hyΩ hypos
        have hyΩ' : y ∈ Ω := hyΩ
        have hle_m : w_ext y ≤ w_ext x_max := hx_max (subset_closure hyΩ')
        dsimp only [w_ext] at hle_m
        rw [ite_eq_left hyΩ', ite_eq_left hx_Ω, max_eq_left hypos.le, max_eq_left hu_pos.le] at hle_m
        exact hle_m
      have hw_c2 : ContDiffAt ℝ 2 w x_max :=
        (hu_cd.contDiffAt ((annulusOpen r₁ r₂).isOpen.mem_nhds hx_Ω)).add
          (contDiffAt_const.mul (hψ_cd.contDiffAt.of_le (by simp)))
      have hgrad0 : fderiv ℝ w x_max = 0 := hw_loc_max.fderiv_eq_zero
      have hxV : x_max ∈ V := hcl_V (p2_closure_annulusOpen_subset hx_max_cl)
      have ha_diff (i j : Fin 2) : DifferentiableAt ℝ (fun y ↦ a y i j) x_max :=
        ((ha_cd i j).contDiffAt (hV_open.mem_nhds hxV)).differentiableAt (by simp)
      have htr_eq := varDivGrad_eq_trace_hessian_of_fderiv_eq_zero ha_diff hw_c2 hgrad0
      have ha00_pos : 0 < a x_max 0 0 := by
        have h1 := hell.lower_bound hxV p2E0
        have hnorm : ‖p2E0‖ ^ 2 = 1 := by rw [p2_norm_sq_eq']; simp
        rw [hnorm, mul_one, Matrix.toQuadraticForm'_apply] at h1
        have h2 : lam ≤ a x_max 0 0 := by simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h1
        linarith
      have hdet_nn : 0 ≤ (a x_max).det := by
        have h10 : a x_max 1 0 = a x_max 0 1 := by
          have := congrFun (congrFun (hsym x_max hxV) 0) 1
          simpa [Matrix.transpose_apply] using this
        let ξ : P2 := a x_max 0 1 • p2E0 - a x_max 0 0 • p2E1
        have h1 := hell.lower_bound hxV ξ
        rw [Matrix.toQuadraticForm'_apply] at h1
        have hquad_eq : dotProduct ξ.ofLp (a x_max *ᵥ ξ.ofLp) =
            a x_max 0 0 * (a x_max).det := by
          rw [Matrix.det_fin_two, h10]
          simp [ξ, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]; ring
        have h1' : lam * ‖ξ‖ ^ 2 ≤ a x_max 0 0 * (a x_max).det := by
          simpa [hquad_eq] using h1
        nlinarith [sq_nonneg ‖ξ‖]
      let H : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
        fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single j 1)) x_max (EuclideanSpace.single i 1)
      have hdecomp := matrix_2x2_decomp (hsym x_max hxV) ha00_pos hdet_nn H
      let v₁ : P2 := a x_max 0 0 • p2E0 + a x_max 0 1 • p2E1
      have hH_v1 : (∑ i : Fin 2, ∑ j : Fin 2, v₁ i * v₁ j * H i j) =
          fderiv ℝ (fun y ↦ fderiv ℝ w y v₁) x_max v₁ := by
        have hfd := (hw_c2.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt (by norm_num)
        have hd_j (j : Fin 2) :
            DifferentiableAt ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single j 1)) x_max :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1 : P2)).differentiableAt.comp x_max hfd
        have hlin_fn : (fun y ↦ fderiv ℝ w y v₁) =
            fun y ↦ v₁ 0 * fderiv ℝ w y (EuclideanSpace.single 0 1) +
              v₁ 1 * fderiv ℝ w y (EuclideanSpace.single 1 1) := by
          ext y
          conv_lhs => rw [p2_eq_lin_comb' v₁]
          simp [p2E0, p2E1]
        have hf_sum : fderiv ℝ (fun y ↦ v₁ 0 * fderiv ℝ w y (EuclideanSpace.single 0 1) +
              v₁ 1 * fderiv ℝ w y (EuclideanSpace.single 1 1)) x_max =
            v₁ 0 • fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single 0 1)) x_max +
              v₁ 1 • fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single 1 1)) x_max := by
          rw [(((hd_j 0).hasFDerivAt.const_mul (v₁ 0)).fun_add
            ((hd_j 1).hasFDerivAt.const_mul (v₁ 1))).fderiv]
        rw [hlin_fn, hf_sum]
        conv_rhs => rw [p2_eq_lin_comb' v₁]
        simp only [add_apply, smul_apply, map_add,
          map_smul, smul_eq_mul, Fin.sum_univ_two, H, p2E0, p2E1,
          WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          PiLp.single_apply]
        norm_num
        ring
      have htr_nonpos : varDivGrad a w x_max ≤ 0 := by
        rw [htr_eq]
        change ∑ i : Fin 2, ∑ j : Fin 2, a x_max i j * H i j ≤ 0
        rw [hdecomp, hH_v1]
        have h1 : fderiv ℝ (fun y ↦ fderiv ℝ w y v₁) x_max v₁ ≤ 0 :=
          hessian_quad_nonpos_of_isLocalMax hw_c2 hw_loc_max v₁
        have h2 : H 1 1 ≤ 0 :=
          hessian_quad_nonpos_of_isLocalMax hw_c2 hw_loc_max (EuclideanSpace.single 1 1)
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1)
          (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hdet_nn ha00_pos.le) h2)
      have htr_pos : 0 < varDivGrad a w x_max := by
        have hadd := varDivGrad_add (v := fun y ↦ δ * ψ y) ha_diff
          (hu_cd.contDiffAt ((annulusOpen r₁ r₂).isOpen.mem_nhds hx_Ω))
          ((contDiffAt_const (c := δ)).mul (hψ_cd.contDiffAt.of_le (by simp)))
        change varDivGrad a (fun y ↦ u y + δ * ψ y) x_max > 0
        rw [hadd, hdiv x_max hx_Ω, zero_add]
        have hsmul : varDivGrad a (fun y ↦ δ * ψ y) x_max = δ * varDivGrad a ψ x_max := by
          have hgr_eq : ∀ y : P2, ∇ (fun z ↦ δ * ψ z) y = δ • ∇ ψ y := fun y ↦ by
            simp [gradient, fderiv_const_mul (hψ_cd.differentiable (by simp) y)]
          have hc (k : Fin 2) : (fun y ↦ (a y *ᵥ (∇ (fun z ↦ δ * ψ z) y).ofLp) k) =
              fun y ↦ δ * (a y *ᵥ (∇ ψ y).ofLp) k := by
            ext y; rw [hgr_eq y]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
          have hd (k : Fin 2) : DifferentiableAt ℝ (fun y ↦ (a y *ᵥ (∇ ψ y).ofLp) k) x_max := by
            have heq : (fun y ↦ (a y *ᵥ (∇ ψ y).ofLp) k) =
                fun y ↦ a y k 0 * fderiv ℝ ψ y p2E0 + a y k 1 * fderiv ℝ ψ y p2E1 := by
              ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
                p2_gradient_apply_0', p2_gradient_apply_1']
            rw [heq]
            have hfd := ((hψ_cd.contDiffAt (x := x_max)).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).fderiv_right
              (m := (1 : ℕ∞ω)) (by norm_num) |>.differentiableAt (by simp)
            exact ((ha_diff k 0).mul ((ContinuousLinearMap.apply ℝ ℝ p2E0).differentiableAt.comp x_max hfd)).add
              ((ha_diff k 1).mul ((ContinuousLinearMap.apply ℝ ℝ p2E1).differentiableAt.comp x_max hfd))
          rw [varDivGrad, varDivGrad, hc 0, hc 1,
            fderiv_const_mul (hd 0), fderiv_const_mul (hd 1)]
          simp only [smul_apply, smul_eq_mul]; ring
        rw [hsmul]
        exact mul_pos hδ (hψ_div_pos x_max hx_Ω)
      linarith
    intro x hx
    have h1 := hx_max (subset_closure hx)
    have hψ_nn : 0 ≤ δ * ψ x := mul_nonneg hδ.le (Real.exp_pos _).le
    have h2 : u x ≤ w_ext x := by
      simp only [w_ext, hx, ↓reduceIte]; linarith [le_max_left (u x) 0]
    exact h2.trans (h1.trans hbound_max)
  intro x hx
  have hpos_e : 0 < Real.exp (α * r₂) := Real.exp_pos _
  by_contra hgt; push Not at hgt
  have h1 := hle_delta (u x / (2 * Real.exp (α * r₂))) (by positivity) x hx
  have h2 : u x / (2 * Real.exp (α * r₂)) * Real.exp (α * r₂) = u x / 2 := by
    field_simp [hpos_e.ne']
  linarith

/-- Polar-coordinate integration identity for a radial `C¹` profile against a divergence-free
flux `a ∇g` on an annulus `annulusOpen r₁ r₂`. -/
private lemma setIntegral_radial_mul_fluxAt'
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (_hr₁₂ : r₁ < r₂)
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {g : P2 → ℝ} {η : ℝ → ℝ}
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) (annulusOpen r₁ r₂ : Set P2))
    (hg_cd : ContDiffOn ℝ 2 g (annulusOpen r₁ r₂ : Set P2))
    (hη_cd : ContDiff ℝ 1 η)
    {s₁ s₂ : ℝ} (hs₁ : r₁ < s₁) (hs₁₂ : s₁ < s₂) (hs₂ : s₂ < r₂)
    (hη_const1 : ∀ t, t ≤ s₁ → η t = η s₁)
    (hη_const2 : ∀ t, s₂ ≤ t → η t = η s₂)
    {F : ℝ} (hflux : ∀ ρ ∈ Ioo r₁ r₂, fluxAt a g ρ = F) :
    ∫ x in (annulusOpen r₁ r₂ : Set P2),
      matrixBilinearForm (a x) (∇ (fun y : P2 ↦ η ‖y‖) x) (∇ g x) =
      (η s₁ - η s₂) * F := by
  let Ω : Set P2 := annulusOpen r₁ r₂
  let hP : P2 → ℝ := fun x ↦
    matrixBilinearForm (a x) (∇ (fun y : P2 ↦ η ‖y‖) x) (∇ g x)
  let hC : ℂ → ℝ := fun z ↦ hP (p2ToComplex.symm z)
  have hgrad_rad : ∀ x : P2, x ≠ 0 →
      ∇ (fun y : P2 ↦ η ‖y‖) x = (deriv η ‖x‖ / ‖x‖) • x := by
    intro x hx
    have hnorm_d : HasFDerivAt (fun y : P2 ↦ ‖y‖)
        ((1 / ‖x‖) • (innerSL ℝ x)) x := by
      have hsq : HasFDerivAt (fun y : P2 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
        have h : HasFDerivAt (fun y : P2 ↦ ⟪y, y⟫_ℝ) _ x :=
          (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
        have hfun : (fun y : P2 ↦ ⟪y, y⟫_ℝ) = fun y ↦ ‖y‖ ^ 2 :=
          funext fun y ↦ real_inner_self_eq_norm_sq y
        exact (hfun ▸ h).congr_fderiv <| by
          ext v; simp [real_inner_comm v x, two_mul]
      have hsqrt := (Real.hasDerivAt_sqrt (by positivity : ‖x‖ ^ 2 ≠ 0)).comp_hasFDerivAt x hsq
      have hsimp : ((fun t : ℝ ↦ Real.sqrt t) ∘ fun y : P2 ↦ ‖y‖ ^ 2) = fun y ↦ ‖y‖ :=
        funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
      rw [hsimp, Real.sqrt_sq (norm_nonneg x)] at hsqrt
      refine hsqrt.congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      field_simp [norm_ne_zero_iff.mpr hx]
    have hcomp := (hη_cd.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x hnorm_d
    ext i
    rw [show (∇ (fun y : P2 ↦ η ‖y‖) x).ofLp i =
        fderiv ℝ (fun y : P2 ↦ η ‖y‖) x (EuclideanSpace.single i 1) by
      fin_cases i
      · exact p2_gradient_apply_0' _ x
      · exact p2_gradient_apply_1' _ x]
    rw [show (fun y : P2 ↦ η ‖y‖) = η ∘ norm from rfl, hcomp.fderiv]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, one_mul]
    change deriv η ‖x‖ * (1 / ‖x‖ * x.ofLp i) = (deriv η ‖x‖ / ‖x‖) * x.ofLp i
    ring
  have hderiv_zero_of_le : ∀ t, t ≤ s₁ → deriv η t = 0 := fun t ht ↦ by
    have h1 := hasDerivAt_iff_tendsto_slope.mp (hη_cd.differentiable (by simp) t).hasDerivAt
    have hl := h1.mono_left (nhdsWithin_mono t (s := Iio t) (t := {t}ᶜ) fun u hu ↦ ne_of_lt hu)
    have hconst_t : Tendsto (slope η t) (𝓝[<] t) (𝓝 0) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with u hu
        simp [slope_def_field, hη_const1 u (hu.le.trans ht), hη_const1 t ht]
    exact tendsto_nhds_unique hl hconst_t
  have hderiv_zero_of_ge : ∀ t, s₂ ≤ t → deriv η t = 0 := fun t ht ↦ by
    have h1 := hasDerivAt_iff_tendsto_slope.mp (hη_cd.differentiable (by simp) t).hasDerivAt
    have hr := h1.mono_left (nhdsWithin_mono t (s := Ioi t) (t := {t}ᶜ) fun u hu ↦ ne_of_gt hu)
    have hconst_t : Tendsto (slope η t) (𝓝[>] t) (𝓝 0) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with u hu
        simp [slope_def_field, hη_const2 u (ht.trans hu.le), hη_const2 t ht]
    exact tendsto_nhds_unique hr hconst_t
  have hP_zero : ∀ x : P2, x ∈ Ω → (‖x‖ ≤ s₁ ∨ s₂ ≤ ‖x‖) → hP x = 0 := by
    intro x hx hbd
    have hx_ne : x ≠ 0 := by
      intro h0
      have hpos : 0 < ‖x‖ := hr₁.trans (p2_mem_annulusOpen.mp hx).1
      rw [h0, norm_zero] at hpos; exact lt_irrefl 0 hpos
    dsimp [hP]
    rw [hgrad_rad x hx_ne]
    rcases hbd with hle | hge
    · rw [hderiv_zero_of_le ‖x‖ hle, zero_div, zero_smul, matrixBilinearForm_apply]; simp
    · rw [hderiv_zero_of_ge ‖x‖ hge, zero_div, zero_smul, matrixBilinearForm_apply]; simp
  let hP_ext : P2 → ℝ := Set.indicator Ω hP
  let hC_ext : ℂ → ℝ := fun z ↦ hP_ext (p2ToComplex.symm z)
  have hstep1 : ∫ x in Ω, hP x = ∫ z : ℂ, hC_ext z := by
    rw [← integral_indicator (annulusOpen r₁ r₂).isOpen.measurableSet]
    exact (p2ToComplex.symm.measurePreserving.integral_comp
      p2ToComplex.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding hP_ext).symm
  rw [hstep1, ← Complex.integral_comp_polarCoord_symm hC_ext]
  -- Evaluate the polar integral on `Ioi 0 ×ˢ Ioo (-π) π` via Fubini
  let G : ℝ × ℝ → ℝ := fun p ↦
    p.1 * deriv η p.1 *
      dotProduct (polarDir p.2).ofLp (a (p.1 • polarDir p.2) *ᵥ (∇ g (p.1 • polarDir p.2)).ofLp)
  have hG_eq : ∀ p ∈ polarCoord.target,
      p.1 • hC_ext (Complex.polarCoord.symm p) =
        (Icc s₁ s₂ ×ˢ Ioo (-Real.pi) Real.pi).indicator G p := by
    intro ⟨r, θ⟩ hp
    have hr_pos : 0 < r := hp.1
    have hθ_mem : θ ∈ Ioo (-Real.pi) Real.pi := hp.2
    have hsymm : p2ToComplex.symm (Complex.polarCoord.symm (r, θ)) = r • polarDir θ :=
      p2ToComplex_symm_polarCoord r θ
    have hnorm_r : ‖r • polarDir θ‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, polarDir_norm, mul_one]
    have hne : r • polarDir θ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm_r; linarith
    by_cases hmem : r ∈ Icc s₁ s₂
    · have hmemΩ : r • polarDir θ ∈ Ω := p2_mem_annulusOpen.mpr ⟨by rw [hnorm_r]; linarith [hmem.1], by rw [hnorm_r]; linarith [hmem.2]⟩
      have hpair : (r, θ) ∈ Icc s₁ s₂ ×ˢ Ioo (-Real.pi) Real.pi := ⟨hmem, hθ_mem⟩
      rw [indicator_of_mem hpair]
      simp only [hC_ext, hsymm, hP_ext, indicator_of_mem hmemΩ, hP, smul_eq_mul,
        hgrad_rad _ hne, hnorm_r, matrixBilinearForm_apply]
      dsimp only [G]
      rw [show (deriv η r / r) • (r • polarDir θ) = deriv η r • polarDir θ by
        rw [smul_smul]; congr 1; field_simp [hr_pos.ne']]
      simp [dotProduct, Fin.sum_univ_two]; ring
    · have hnotpair : (r, θ) ∉ Icc s₁ s₂ ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hmem h.1
      rw [indicator_of_notMem hnotpair]
      simp only [hC_ext, hsymm, hP_ext, smul_eq_mul]
      by_cases hmemΩ : r • polarDir θ ∈ Ω
      · rw [indicator_of_mem hmemΩ]
        have hbd : ‖r • polarDir θ‖ ≤ s₁ ∨ s₂ ≤ ‖r • polarDir θ‖ := by
          rw [hnorm_r]; simp only [mem_Icc, not_and_or, not_le] at hmem
          exact hmem.imp le_of_lt le_of_lt
        rw [hP_zero _ hmemΩ hbd, mul_zero]
      · rw [indicator_of_notMem hmemΩ, mul_zero]
  have hsub_tgt : Icc s₁ s₂ ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    fun ⟨r, θ⟩ ⟨hr, hθ⟩ ↦ ⟨hr₁.trans (hs₁.trans_le hr.1), hθ⟩
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hG_eq,
    setIntegral_indicator (measurableSet_Icc.prod measurableSet_Ioo),
    inter_eq_right.mpr hsub_tgt]
  have hG_cont : ContinuousOn G (Icc s₁ s₂ ×ˢ Icc (-Real.pi) Real.pi) := by
    have hmap_mem : ∀ p ∈ Icc s₁ s₂ ×ˢ Icc (-Real.pi) Real.pi, p.1 • polarDir p.2 ∈ Ω := by
      rintro ⟨r, θ⟩ ⟨hr, _⟩
      refine p2_mem_annulusOpen.mpr ?_
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hr.1]), polarDir_norm, mul_one]
      exact ⟨hs₁.trans_le hr.1, hr.2.trans_lt hs₂⟩
    have hpos_cont : Continuous (fun p : ℝ × ℝ ↦ p.1 • polarDir p.2) :=
      continuous_fst.smul (contDiff_polarDir.continuous.comp continuous_snd)
    have hη'_cont : Continuous (fun p : ℝ × ℝ ↦ p.1 * deriv η p.1) :=
      continuous_fst.mul ((hη_cd.continuous_deriv (by norm_num)).comp continuous_fst)
    have ha_cont (i j : Fin 2) : ContinuousOn (fun p : ℝ × ℝ ↦ a (p.1 • polarDir p.2) i j)
        (Icc s₁ s₂ ×ˢ Icc (-Real.pi) Real.pi) :=
      (ha_cd i j).continuousOn.comp hpos_cont.continuousOn hmap_mem
    have hg_fd : ContinuousOn (fun x ↦ fderiv ℝ g x) Ω :=
      (hg_cd.fderiv_of_isOpen (annulusOpen r₁ r₂).isOpen (m := (1 : ℕ∞ω)) (by norm_num)).continuousOn
    have hgr_cont (j : Fin 2) : ContinuousOn (fun p : ℝ × ℝ ↦ (∇ g (p.1 • polarDir p.2)) j)
        (Icc s₁ s₂ ×ˢ Icc (-Real.pi) Real.pi) := by
      have heq : ∀ x : P2, (∇ g x) j = fderiv ℝ g x (EuclideanSpace.single j 1) := by
        intro x; fin_cases j
        · exact p2_gradient_apply_0' g x
        · exact p2_gradient_apply_1' g x
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1 : P2)).continuous.comp_continuousOn hg_fd).comp
        hpos_cont.continuousOn hmap_mem
      exact hcomp.congr fun p _ ↦ heq _
    have hpol_cont (j : Fin 2) : Continuous (fun p : ℝ × ℝ ↦ (polarDir p.2) j) :=
      (EuclideanSpace.proj j).continuous.comp (contDiff_polarDir.continuous.comp continuous_snd)
    have hG_eq' : G = fun p ↦ p.1 * deriv η p.1 *
        ((polarDir p.2) 0 * (a (p.1 • polarDir p.2) 0 0 * (∇ g (p.1 • polarDir p.2)) 0 +
          a (p.1 • polarDir p.2) 0 1 * (∇ g (p.1 • polarDir p.2)) 1) +
         (polarDir p.2) 1 * (a (p.1 • polarDir p.2) 1 0 * (∇ g (p.1 • polarDir p.2)) 0 +
          a (p.1 • polarDir p.2) 1 1 * (∇ g (p.1 • polarDir p.2)) 1)) := by
      ext p; simp [G, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hG_eq']
    exact hη'_cont.continuousOn.mul
      ((((hpol_cont 0).continuousOn.mul (((ha_cont 0 0).mul (hgr_cont 0)).add ((ha_cont 0 1).mul (hgr_cont 1))))).add
       (((hpol_cont 1).continuousOn.mul (((ha_cont 1 0).mul (hgr_cont 0)).add ((ha_cont 1 1).mul (hgr_cont 1))))))
  have hG_int : IntegrableOn G (Icc s₁ s₂ ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
    (hG_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Subset.rfl Ioo_subset_Icc_self)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.setIntegral_prod G hG_int]
  have hinner : ∀ r ∈ Icc s₁ s₂,
      ∫ θ in Ioo (-Real.pi) Real.pi, G (r, θ) = deriv η r * (-F) := by
    intro r hr
    have hrΩ : r ∈ Ioo r₁ r₂ := ⟨hs₁.trans_le hr.1, hr.2.trans_lt hs₂⟩
    have hpull : ∫ θ in Ioo (-Real.pi) Real.pi, G (r, θ) =
        deriv η r * ∫ θ in Ioo (-Real.pi) Real.pi,
          r * dotProduct (polarDir θ).ofLp (a (r • polarDir θ) *ᵥ (∇ g (r • polarDir θ)).ofLp) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      dsimp only [G]; ring
    rw [hpull]
    congr 1
    let φ : ℝ → ℝ := fun θ ↦
      r * dotProduct (polarDir θ).ofLp (a (r • polarDir θ) *ᵥ (∇ g (r • polarDir θ)).ofLp)
    have hper : Function.Periodic φ (2 * Real.pi) := fun θ ↦ by
      simp [φ, polarDir_add_two_pi]
    have hshift : ∫ θ in Ioo (-Real.pi) Real.pi, φ θ = ∫ θ in (-Real.pi)..Real.pi, φ θ := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hshift]
    have hcont_φ : Continuous φ := by
      have hpos : Continuous (fun θ : ℝ ↦ r • polarDir θ) :=
        (continuous_const (y := r)).smul contDiff_polarDir.continuous
      have hmap : ∀ θ : ℝ, r • polarDir θ ∈ Ω := fun θ ↦ p2_mem_annulusOpen.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hr.1]), polarDir_norm, mul_one]
        exact hrΩ
      have ha_c (i j : Fin 2) : Continuous (fun θ : ℝ ↦ a (r • polarDir θ) i j) :=
        (ha_cd i j).continuousOn.comp_continuous hpos hmap
      have hg_fd : ContinuousOn (fun x ↦ fderiv ℝ g x) Ω :=
        (hg_cd.fderiv_of_isOpen (annulusOpen r₁ r₂).isOpen (m := (1 : ℕ∞ω)) (by norm_num)).continuousOn
      have hgr_c (j : Fin 2) : Continuous (fun θ : ℝ ↦ (∇ g (r • polarDir θ)) j) := by
        have heq : ∀ x : P2, (∇ g x) j = fderiv ℝ g x (EuclideanSpace.single j 1) := by
          intro x; fin_cases j
          · exact p2_gradient_apply_0' g x
          · exact p2_gradient_apply_1' g x
        exact (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1 : P2)).continuous.comp_continuousOn hg_fd).comp_continuous
          hpos hmap).congr fun θ ↦ (heq _).symm
      have hpol_c (j : Fin 2) : Continuous (fun θ : ℝ ↦ (polarDir θ) j) :=
        (EuclideanSpace.proj j).continuous.comp contDiff_polarDir.continuous
      have hφ_eq : φ = fun θ ↦ r *
          ((polarDir θ) 0 * (a (r • polarDir θ) 0 0 * (∇ g (r • polarDir θ)) 0 +
            a (r • polarDir θ) 0 1 * (∇ g (r • polarDir θ)) 1) +
           (polarDir θ) 1 * (a (r • polarDir θ) 1 0 * (∇ g (r • polarDir θ)) 0 +
            a (r • polarDir θ) 1 1 * (∇ g (r • polarDir θ)) 1)) := by
        ext θ; simp [φ, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rw [hφ_eq]
      exact continuous_const.mul
        (((hpol_c 0).mul (((ha_c 0 0).mul (hgr_c 0)).add ((ha_c 0 1).mul (hgr_c 1)))).add
         ((hpol_c 1).mul (((ha_c 1 0).mul (hgr_c 0)).add ((ha_c 1 1).mul (hgr_c 1)))))
    have hper_eq := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper_eq
    rw [hper_eq]
    have hfl := hflux r hrΩ
    dsimp only [fluxAt] at hfl
    linarith
  rw [setIntegral_congr_fun measurableSet_Icc hinner,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hs₁₂.le,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_deriv_eq_sub
      (fun r _ ↦ hη_cd.differentiable (by simp) r)
      ((hη_cd.continuous_deriv (by norm_num)).intervalIntegrable s₁ s₂)]
  ring

end Helpers

/-! ## Section 5c: Polar harmonic conjugate and `J_g`-holomorphic exponential map -/

section HarmonicConjugate

/-- Explicit polar harmonic conjugate `θ(x)` of an `a`-harmonic function `v` on an annulus,
normalized by `θ(r_mid • e₀) = 0`. -/
public noncomputable def polarHarmonicConj
    (a : P2 → Matrix (Fin 2) (Fin 2) ℝ) (v : P2 → ℝ) (r_mid : ℝ) (x : P2) : ℝ :=
  (∫ s in r_mid..‖x‖, (a (s • p2E0) *ᵥ (∇ v (s • p2E0)).ofLp) 1) +
    (∫ τ in (0 : ℝ)..(Complex.arg (p2ToComplex x)),
      -‖x‖ * dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp))

/-- Exponential conformal map `Φ(z) = exp(-v(x) + i θ(x))` associated to an `a`-harmonic
potential `v` with constant flux `2π`. -/
public noncomputable def harmonicConjExp
    (a : P2 → Matrix (Fin 2) (Fin 2) ℝ) (v : P2 → ℝ) (r_mid : ℝ) (z : ℂ) : ℂ :=
  let x := p2ToComplex.symm z
  Complex.exp ((-v x : ℂ) + (polarHarmonicConj a v r_mid x : ℂ) * Complex.I)

@[simp] public lemma norm_harmonicConjExp
    (a : P2 → Matrix (Fin 2) (Fin 2) ℝ) (v : P2 → ℝ) (r_mid : ℝ) (z : ℂ) :
    ‖harmonicConjExp a v r_mid z‖ = Real.exp (-v (p2ToComplex.symm z)) := by
  dsimp only [harmonicConjExp]
  rw [Complex.norm_exp]
  simp [Complex.add_re, Complex.mul_re]

public lemma harmonicConjExp_ne_zero
    (a : P2 → Matrix (Fin 2) (Fin 2) ℝ) (v : P2 → ℝ) (r_mid : ℝ) (z : ℂ) :
    harmonicConjExp a v r_mid z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Helper: partial derivatives of a `C¹` 1-form component `ω_k = ±(a ∇v)_{1-k}` in polar
coordinates, showing `∂_r θ_polar(r, t) = cos t ω₀(r e_r(t)) + sin t ω₁(r e_r(t))` and
`∂_t θ_polar(r, t) = r (-sin t ω₀(r e_r(t)) + cos t ω₁(r e_r(t)))`. -/
private lemma hasFDerivAt_polarHarmonicConj_aux
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {v : P2 → ℝ} {ε r₀ r_mid : ℝ}
    (hε : 0 ≤ ε) (hr_mid : r_mid ∈ Ioo ε r₀)
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) (annulusOpen ε r₀ : Set P2))
    (hv_cd : ContDiffOn ℝ 2 v (annulusOpen ε r₀ : Set P2))
    (hdiv : ∀ x ∈ (annulusOpen ε r₀ : Set P2), varDivGrad a v x = 0)
    {r₀' t₀ : ℝ} (hr₀' : r₀' ∈ Ioo ε r₀) :
    let θp : ℝ × ℝ → ℝ := fun p ↦
      (∫ s in r_mid..p.1, (a (s • p2E0) *ᵥ (∇ v (s • p2E0)).ofLp) 1) +
        (∫ τ in (0 : ℝ)..p.2,
          -p.1 * dotProduct (polarDir τ).ofLp (a (p.1 • polarDir τ) *ᵥ (∇ v (p.1 • polarDir τ)).ofLp))
    let ω₀ : P2 → ℝ := fun x ↦ (a x *ᵥ (∇ v x).ofLp) 1
    let ω₁ : P2 → ℝ := fun x ↦ -(a x *ᵥ (∇ v x).ofLp) 0
    HasDerivAt (fun r ↦ θp (r, t₀))
      (Real.cos t₀ * ω₀ (r₀' • polarDir t₀) + Real.sin t₀ * ω₁ (r₀' • polarDir t₀)) r₀' ∧
    HasDerivAt (fun t ↦ θp (r₀', t))
      (r₀' * (-Real.sin t₀ * ω₀ (r₀' • polarDir t₀) + Real.cos t₀ * ω₁ (r₀' • polarDir t₀))) t₀ := by
  intro θp ω₀ ω₁
  let Ω : Set P2 := annulusOpen ε r₀
  have hω_cd (k : Fin 2) : ContDiffOn ℝ 1 (fun x ↦ (a x *ᵥ (∇ v x).ofLp) k) Ω := by
    have heq : (fun x ↦ (a x *ᵥ (∇ v x).ofLp) k) =
        fun x ↦ a x k 0 * fderiv ℝ v x p2E0 + a x k 1 * fderiv ℝ v x p2E1 := by
      ext x; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        p2_gradient_apply_0', p2_gradient_apply_1']
    rw [heq]
    have hfd := hv_cd.fderiv_of_isOpen (annulusOpen ε r₀).isOpen (m := (1 : ℕ∞ω)) (by norm_num)
    exact ((ha_cd k 0).mul ((ContinuousLinearMap.apply ℝ ℝ p2E0).contDiff.comp_contDiffOn hfd)).add
      ((ha_cd k 1).mul ((ContinuousLinearMap.apply ℝ ℝ p2E1).contDiff.comp_contDiffOn hfd))
  have hω0_cd : ContDiffOn ℝ 1 ω₀ Ω := hω_cd 1
  have hω1_cd : ContDiffOn ℝ 1 ω₁ Ω := (hω_cd 0).neg
  have hclosed : ∀ x ∈ Ω, fderiv ℝ ω₁ x p2E0 = fderiv ℝ ω₀ x p2E1 := by
    intro x hx
    have h0 := hdiv x hx
    rw [varDivGrad] at h0
    have hneg : fderiv ℝ ω₁ x p2E0 = -fderiv ℝ (fun y ↦ (a y *ᵥ (∇ v y).ofLp) 0) x p2E0 := by
      change fderiv ℝ (-(fun y ↦ (a y *ᵥ (∇ v y).ofLp) 0)) x p2E0 = _
      rw [fderiv_neg]; rfl
    linarith
  have hr₀'_pos : 0 < r₀' := lt_of_le_of_lt hε hr₀'.1
  let F : ℝ → ℝ → ℝ := fun r τ ↦
    -r * dotProduct (polarDir τ).ofLp (a (r • polarDir τ) *ᵥ (∇ v (r • polarDir τ)).ofLp)
  have hF_eq : ∀ r τ, F r τ = r * (-Real.sin τ * ω₀ (r • polarDir τ) + Real.cos τ * ω₁ (r • polarDir τ)) := by
    intro r τ; dsimp only [F, ω₀, ω₁]
    simp only [dotProduct, Fin.sum_univ_two, polarDir_apply_0, polarDir_apply_1]; ring
  have hpt_mem : ∀ r ∈ Ioo ε r₀, ∀ τ : ℝ, r • polarDir τ ∈ Ω := fun r hr τ ↦ by
    refine p2_mem_annulusOpen.mpr ?_
    rw [norm_smul, Real.norm_of_nonneg (lt_of_le_of_lt hε hr.1).le, polarDir_norm, mul_one]
    exact hr
  have hF_cont_at : ∀ r ∈ Ioo ε r₀, Continuous (F r) := by
    intro r hr
    have heq : F r = fun τ ↦
        r * (-Real.sin τ * ω₀ (r • polarDir τ) + Real.cos τ * ω₁ (r • polarDir τ)) :=
      funext (hF_eq r)
    rw [heq]
    have hpos : Continuous (fun τ : ℝ ↦ r • polarDir τ) :=
      contDiff_polarDir.continuous.const_smul r
    have h0 : Continuous (fun τ : ℝ ↦ ω₀ (r • polarDir τ)) :=
      hω0_cd.continuousOn.comp_continuous hpos fun τ ↦ hpt_mem r hr τ
    have h1 : Continuous (fun τ : ℝ ↦ ω₁ (r • polarDir τ)) :=
      hω1_cd.continuousOn.comp_continuous hpos fun τ ↦ hpt_mem r hr τ
    exact continuous_const.mul ((Real.continuous_sin.neg.mul h0).add (Real.continuous_cos.mul h1))
  -- t-derivative via FTC
  have ht_deriv : HasDerivAt (fun t ↦ θp (r₀', t))
      (r₀' * (-Real.sin t₀ * ω₀ (r₀' • polarDir t₀) + Real.cos t₀ * ω₁ (r₀' • polarDir t₀))) t₀ := by
    have hF_cont := hF_cont_at r₀' hr₀'
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hF_cont.intervalIntegrable 0 t₀)
      (hF_cont.stronglyMeasurableAtFilter volume (𝓝 t₀))
      hF_cont.continuousAt
    rw [hF_eq r₀' t₀] at hftc
    have hθ_eq : (fun t ↦ θp (r₀', t)) =
        fun t ↦ (∫ s in r_mid..r₀', ω₀ (s • p2E0)) + ∫ τ in (0 : ℝ)..t, F r₀' τ := by
      ext t; dsimp only [θp, F]
    rw [hθ_eq]
    exact hftc.const_add (∫ s in r_mid..r₀', ω₀ (s • p2E0))
  -- r-derivative via Leibniz rule + closedness
  have hr_deriv : HasDerivAt (fun r ↦ θp (r, t₀))
      (Real.cos t₀ * ω₀ (r₀' • polarDir t₀) + Real.sin t₀ * ω₁ (r₀' • polarDir t₀)) r₀' := by
    let δ : ℝ := min (r₀' - ε) (r₀ - r₀') / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith [lt_min (sub_pos.mpr hr₀'.1) (sub_pos.mpr hr₀'.2)]
    have hIcc_sub : Icc (r₀' - δ) (r₀' + δ) ⊆ Ioo ε r₀ := fun r hr ↦ by
      have hd1 : δ ≤ (r₀' - ε) / 2 := by dsimp [δ]; linarith [min_le_left (r₀' - ε) (r₀ - r₀')]
      have hd2 : δ ≤ (r₀ - r₀') / 2 := by dsimp [δ]; linarith [min_le_right (r₀' - ε) (r₀ - r₀')]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    let dF : ℝ → ℝ → ℝ := fun r τ ↦
      (-Real.sin τ * ω₀ (r • polarDir τ) + Real.cos τ * ω₁ (r • polarDir τ)) +
      r * (-Real.sin τ * fderiv ℝ ω₀ (r • polarDir τ) (polarDir τ) +
           Real.cos τ * fderiv ℝ ω₁ (r • polarDir τ) (polarDir τ))
    have hF_hasDeriv : ∀ r ∈ Ioo ε r₀, ∀ τ : ℝ, HasDerivAt (fun s ↦ F s τ) (dF r τ) r := by
      intro r hr τ
      have hline : HasDerivAt (fun s : ℝ ↦ s • polarDir τ) (polarDir τ) r := by
        simpa using (hasDerivAt_id r).smul_const (polarDir τ)
      have hω0_fd : HasFDerivAt ω₀ (fderiv ℝ ω₀ (r • polarDir τ)) (r • polarDir τ) :=
        ((hω0_cd.contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds (hpt_mem r hr τ))).differentiableAt
          (by norm_num)).hasFDerivAt
      have hω1_fd : HasFDerivAt ω₁ (fderiv ℝ ω₁ (r • polarDir τ)) (r • polarDir τ) :=
        ((hω1_cd.contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds (hpt_mem r hr τ))).differentiableAt
          (by norm_num)).hasFDerivAt
      have h0d : HasDerivAt (fun s : ℝ ↦ ω₀ (s • polarDir τ))
          (fderiv ℝ ω₀ (r • polarDir τ) (polarDir τ)) r := by
        exact hω0_fd.comp_hasDerivAt (f := fun s : ℝ ↦ s • polarDir τ) r hline
      have h1d : HasDerivAt (fun s : ℝ ↦ ω₁ (s • polarDir τ))
          (fderiv ℝ ω₁ (r • polarDir τ) (polarDir τ)) r := by
        exact hω1_fd.comp_hasDerivAt (f := fun s : ℝ ↦ s • polarDir τ) r hline
      have hsum := (h0d.const_mul (-Real.sin τ)).add (h1d.const_mul (Real.cos τ))
      have hprod := (hasDerivAt_id r).mul hsum
      have heq : (fun s ↦ F s τ) = fun s ↦ s * (-Real.sin τ * ω₀ (s • polarDir τ) + Real.cos τ * ω₁ (s • polarDir τ)) :=
        funext fun s ↦ hF_eq s τ
      rw [heq]
      refine hprod.congr_deriv ?_
      simp only [dF, id_eq, Pi.add_apply]; ring
    let box : Set (ℝ × ℝ) := Icc (r₀' - δ) (r₀' + δ) ×ˢ uIcc 0 t₀
    have hdF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dF p.1 p.2) box := by
      have hpos : Continuous (fun p : ℝ × ℝ ↦ p.1 • polarDir p.2) :=
        continuous_fst.smul (contDiff_polarDir.continuous.comp continuous_snd)
      have hmap : ∀ p ∈ box, p.1 • polarDir p.2 ∈ Ω :=
        fun p hp ↦ hpt_mem p.1 (hIcc_sub hp.1) p.2
      have h0 : ContinuousOn (fun p : ℝ × ℝ ↦ ω₀ (p.1 • polarDir p.2)) box :=
        hω0_cd.continuousOn.comp hpos.continuousOn hmap
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ ω₁ (p.1 • polarDir p.2)) box :=
        hω1_cd.continuousOn.comp hpos.continuousOn hmap
      have hfd0 : ContinuousOn (fun x ↦ fderiv ℝ ω₀ x) Ω :=
        (hω0_cd.fderiv_of_isOpen (annulusOpen ε r₀).isOpen (m := (0 : ℕ∞ω)) (by norm_num)).continuousOn
      have hfd1 : ContinuousOn (fun x ↦ fderiv ℝ ω₁ x) Ω :=
        (hω1_cd.fderiv_of_isOpen (annulusOpen ε r₀).isOpen (m := (0 : ℕ∞ω)) (by norm_num)).continuousOn
      have hpol : Continuous (fun p : ℝ × ℝ ↦ polarDir p.2) :=
        contDiff_polarDir.continuous.comp continuous_snd
      have hd0 : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ ω₀ (p.1 • polarDir p.2) (polarDir p.2)) box :=
        (hfd0.comp hpos.continuousOn hmap).clm_apply hpol.continuousOn
      have hd1 : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ ω₁ (p.1 • polarDir p.2) (polarDir p.2)) box :=
        (hfd1.comp hpos.continuousOn hmap).clm_apply hpol.continuousOn
      have hsin : ContinuousOn (fun p : ℝ × ℝ ↦ -Real.sin p.2) box :=
        (Real.continuous_sin.comp continuous_snd).neg.continuousOn
      have hcos : ContinuousOn (fun p : ℝ × ℝ ↦ Real.cos p.2) box :=
        (Real.continuous_cos.comp continuous_snd).continuousOn
      exact ((hsin.mul h0).add (hcos.mul h1)).add
        (continuous_fst.continuousOn.mul ((hsin.mul hd0).add (hcos.mul hd1)))
    have hbox_cpt : IsCompact box := isCompact_Icc.prod isCompact_uIcc
    obtain ⟨B, hB⟩ := hbox_cpt.exists_bound_of_continuousOn hdF_cont
    have hball_Icc : ∀ r ∈ ball r₀' δ, r ∈ Icc (r₀' - δ) (r₀' + δ) := fun r hr ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hr
      exact ⟨by linarith [(abs_lt.mp hr).1], by linarith [(abs_lt.mp hr).2]⟩
    have h_int_r : HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..t₀, F r τ)
        (∫ τ in (0 : ℝ)..t₀, dF r₀' τ) r₀' := by
      have hmeas_F : ∀ᶠ r in 𝓝 r₀', AEStronglyMeasurable (F r) (volume.restrict (uIoc 0 t₀)) := by
        filter_upwards [ball_mem_nhds r₀' hδ_pos] with r hr
        exact (hF_cont_at r (hIcc_sub (hball_Icc r hr))).aestronglyMeasurable
      have hint_F : IntervalIntegrable (F r₀') volume 0 t₀ :=
        (hF_cont_at r₀' hr₀').intervalIntegrable 0 t₀
      have hmeas_dF : AEStronglyMeasurable (dF r₀') (volume.restrict (uIoc 0 t₀)) := by
        have hslice : ContinuousOn (fun τ : ℝ ↦ (r₀', τ)) (uIcc 0 t₀) :=
          (continuous_const.prodMk continuous_id).continuousOn
        have hmaps : MapsTo (fun τ : ℝ ↦ (r₀', τ)) (uIcc 0 t₀) box := fun τ hτ ↦
          ⟨⟨by linarith, by linarith⟩, hτ⟩
        have hcont_dF : ContinuousOn (dF r₀') (uIcc 0 t₀) :=
          hdF_cont.comp (f := fun τ : ℝ ↦ (r₀', τ)) (g := fun p : ℝ × ℝ ↦ dF p.1 p.2) hslice hmaps
        exact (hcont_dF.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      have hbd_dF : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t₀ → ∀ r ∈ ball r₀' δ, ‖dF r τ‖ ≤ B :=
        Filter.Eventually.of_forall fun τ hτ r hr ↦ hB (r, τ) ⟨hball_Icc r hr, uIoc_subset_uIcc hτ⟩
      have hder_F : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t₀ → ∀ r ∈ ball r₀' δ, HasDerivAt (F · τ) (dF r τ) r :=
        Filter.Eventually.of_forall fun τ _ r hr ↦ hF_hasDeriv r (hIcc_sub (hball_Icc r hr)) τ
      exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F) (F' := dF) (bound := fun _ ↦ B) (μ := volume) (a := 0) (b := t₀) (x₀ := r₀') (s := ball r₀' δ)
        (ball_mem_nhds r₀' hδ_pos) hmeas_F hint_F hmeas_dF hbd_dF intervalIntegrable_const hder_F).2
    -- Identify dF r₀' τ as d/dτ (cos τ * ω₀(r₀' e_r(τ)) + sin τ * ω₁(r₀' e_r(τ)))
    let G : ℝ → ℝ := fun τ ↦ Real.cos τ * ω₀ (r₀' • polarDir τ) + Real.sin τ * ω₁ (r₀' • polarDir τ)
    have hG_deriv : ∀ τ : ℝ, HasDerivAt G (dF r₀' τ) τ := by
      intro τ
      have hpos_d : HasDerivAt (fun s : ℝ ↦ r₀' • polarDir s)
          (r₀' • (-Real.sin τ • p2E0 + Real.cos τ • p2E1)) τ :=
        (hasDerivAt_polarDir τ).const_smul r₀'
      have h0d := ((hω0_cd.contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds (hpt_mem r₀' hr₀' τ))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt τ hpos_d
      have h1d := ((hω1_cd.contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds (hpt_mem r₀' hr₀' τ))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt τ hpos_d
      have hGd := ((Real.hasDerivAt_cos τ).mul h0d).add ((Real.hasDerivAt_sin τ).mul h1d)
      refine hGd.congr_deriv ?_
      have hcl := hclosed (r₀' • polarDir τ) (hpt_mem r₀' hr₀' τ)
      have h0e : fderiv ℝ ω₀ (r₀' • polarDir τ) (polarDir τ) =
          Real.cos τ * fderiv ℝ ω₀ (r₀' • polarDir τ) p2E0 +
          Real.sin τ * fderiv ℝ ω₀ (r₀' • polarDir τ) p2E1 := by
        change fderiv ℝ ω₀ (r₀' • polarDir τ) (Real.cos τ • p2E0 + Real.sin τ • p2E1) = _
        simp [map_add, map_smul, smul_eq_mul]
      have h1e : fderiv ℝ ω₁ (r₀' • polarDir τ) (polarDir τ) =
          Real.cos τ * fderiv ℝ ω₁ (r₀' • polarDir τ) p2E0 +
          Real.sin τ * fderiv ℝ ω₁ (r₀' • polarDir τ) p2E1 := by
        change fderiv ℝ ω₁ (r₀' • polarDir τ) (Real.cos τ • p2E0 + Real.sin τ • p2E1) = _
        simp [map_add, map_smul, smul_eq_mul]
      dsimp only [dF]
      rw [h0e, h1e]
      simp only [map_add, map_smul, smul_eq_mul, Function.comp_apply, ω₀, ω₁]
      linear_combination -r₀' * (Real.cos τ ^ 2 + Real.sin τ ^ 2) * hcl
    have hdF_int : IntervalIntegrable (dF r₀') volume 0 t₀ :=
      (hdF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦
        ⟨⟨by linarith, by linarith⟩, hτ⟩).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hG_deriv τ) hdF_int] at h_int_r
    -- Add derivative of the radial segment integral
    have hrad_cont : ContinuousOn (fun s : ℝ ↦ ω₀ (s • p2E0)) (Ioo ε r₀) :=
      hω0_cd.continuousOn.comp (continuous_id.smul continuous_const).continuousOn fun s hs ↦ by
        refine p2_mem_annulusOpen.mpr ?_
        rw [norm_smul, Real.norm_of_nonneg (lt_of_le_of_lt hε hs.1).le,
          show ‖p2E0‖ = 1 by have : ‖p2E0‖ ^ 2 = 1 := by rw [p2_norm_sq_eq']; simp
                             nlinarith [norm_nonneg p2E0], mul_one]
        exact hs
    have hrad_int : IntervalIntegrable (fun s : ℝ ↦ ω₀ (s • p2E0)) volume r_mid r₀' :=
      (hrad_cont.mono ((convex_Ioo ε r₀).ordConnected.uIcc_subset hr_mid hr₀')).intervalIntegrable
    have hrad_d : HasDerivAt (fun r ↦ ∫ s in r_mid..r, ω₀ (s • p2E0)) (ω₀ (r₀' • p2E0)) r₀' :=
      intervalIntegral.integral_hasDerivAt_right hrad_int
        ⟨Ioo ε r₀, isOpen_Ioo.mem_nhds hr₀', hrad_cont.aestronglyMeasurable isOpen_Ioo.measurableSet⟩
        (hrad_cont.continuousAt (isOpen_Ioo.mem_nhds hr₀'))
    have htot := hrad_d.add h_int_r
    convert htot using 1
    simp [G, polarDir]
  exact ⟨hr_deriv, ht_deriv⟩

/-- Exact real Jacobian determinant of a `ℂ`-linear map `z ↦ c * z` is `‖c‖ ^ 2`. -/
private lemma det_mulLeft_complex (c : ℂ) :
    LinearMap.det (ContinuousLinearMap.mulLeftRight ℝ ℂ c 1).toLinearMap = ‖c‖ ^ 2 := by
  let b := Complex.basisOneI
  have hmat := LinearMap.toMatrix_apply b b (ContinuousLinearMap.mulLeftRight ℝ ℂ c 1).toLinearMap
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = 1 := by simp [b, Complex.basisOneI]
  have hb1 : b 1 = Complex.I := by simp [b, Complex.basisOneI]
  have hr0 (z : ℂ) : b.repr z 0 = z.re := by simp [b, Complex.basisOneI]
  have hr1 (z : ℂ) : b.repr z 1 = z.im := by simp [b, Complex.basisOneI]
  have h00 : LinearMap.toMatrix b b (ContinuousLinearMap.mulLeftRight ℝ ℂ c 1).toLinearMap 0 0 = c.re := by
    rw [hmat, hb0, hr0]; simp
  have h10 : LinearMap.toMatrix b b (ContinuousLinearMap.mulLeftRight ℝ ℂ c 1).toLinearMap 1 0 = c.im := by
    rw [hmat, hb0, hr1]; simp
  have h01 : LinearMap.toMatrix b b (ContinuousLinearMap.mulLeftRight ℝ ℂ c 1).toLinearMap 0 1 = -c.im := by
    rw [hmat, hb1, hr0]; simp
  have h11 : LinearMap.toMatrix b b (ContinuousLinearMap.mulLeftRight ℝ ℂ c 1).toLinearMap 1 1 = c.re := by
    rw [hmat, hb1, hr1]; simp
  rw [h00, h10, h01, h11, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Local `C¹` derivative, `J_g`-holomorphy, and exact Jacobian determinant of `harmonicConjExp`
on `p2ToComplex '' annulusOpen ε r₀`. -/
private lemma harmonicConjExp_local_props
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : P2 → E} {U : Set P2} (hU : IsOpen U)
    (hf_smooth : ContDiffOn ℝ ∞ f U)
    (hf_imm : ∀ x ∈ U, Injective (fderiv ℝ f x))
    {ε r₀ r_mid : ℝ} (hε : 0 ≤ ε) (hr_mid : r_mid ∈ Ioo ε r₀)
    (hsub : (annulusOpen ε r₀ : Set P2) ⊆ U)
    {v : P2 → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (annulusOpen ε r₀ : Set P2))
    (hdiv : ∀ x ∈ (annulusOpen ε r₀ : Set P2), varDivGrad (hodgeMatrix f) v x = 0)
    (hflux : ∀ ρ ∈ Ioo ε r₀, fluxAt (hodgeMatrix f) v ρ = 2 * Real.pi) :
    let a := hodgeMatrix f
    let Φ := harmonicConjExp a v r_mid
    let ΩC : Set ℂ := p2ToComplex '' (annulusOpen ε r₀ : Set P2)
    ContDiffOn ℝ 1 Φ ΩC ∧
    (∀ z ∈ ΩC, ∀ u : ℂ,
      fderiv ℝ Φ z (hodgeACS f (p2ToComplex.symm z) u) = Complex.I * fderiv ℝ Φ z u) ∧
    (∀ z ∈ ΩC,
      |(fderiv ℝ Φ z).det| =
        Real.exp (-2 * v (p2ToComplex.symm z)) *
          matrixBilinearForm (a (p2ToComplex.symm z))
            (∇ v (p2ToComplex.symm z)) (∇ v (p2ToComplex.symm z))) ∧
    (∀ z ∈ ΩC,
      Bijective (fderiv ℝ Φ z) ↔ ∇ v (p2ToComplex.symm z) ≠ 0) := by
  intro a Φ ΩC
  have ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) (annulusOpen ε r₀ : Set P2) := fun i j ↦
    (((contDiffOn_pb_and_hodgeMatrix hU hf_smooth hf_imm).2.2.2.2.2 i j).mono hsub).of_le (by simp)
  have hv_c2 : ContDiffOn ℝ 2 v (annulusOpen ε r₀ : Set P2) := hv_cd.of_le (by simp)
  have hpoint : ∀ z₀ ∈ ΩC,
      ContDiffAt ℝ 1 Φ z₀ ∧
      (∀ u : ℂ, fderiv ℝ Φ z₀ (hodgeACS f (p2ToComplex.symm z₀) u) = Complex.I * fderiv ℝ Φ z₀ u) ∧
      |(fderiv ℝ Φ z₀).det| =
        Real.exp (-2 * v (p2ToComplex.symm z₀)) *
          matrixBilinearForm (a (p2ToComplex.symm z₀))
            (∇ v (p2ToComplex.symm z₀)) (∇ v (p2ToComplex.symm z₀)) ∧
      (Bijective (fderiv ℝ Φ z₀) ↔ ∇ v (p2ToComplex.symm z₀) ≠ 0) := by
    intro z₀ hz₀
    obtain ⟨x₀, hx₀, rfl⟩ := hz₀
    have hx₀_ann := p2_mem_annulusOpen.mp hx₀
    have hr₀_pos : 0 < r₀ := hx₀_ann.1.trans_le (le_of_lt hx₀_ann.2) |>.trans_le' hε
    have hx₀_pos : 0 < ‖x₀‖ := lt_of_le_of_lt hε hx₀_ann.1
    have hx₀_ne : x₀ ≠ 0 := norm_ne_zero_iff.mp hx₀_pos.ne'
    have hz₀_ne : p2ToComplex x₀ ≠ 0 := fun h ↦ hx₀_ne (p2ToComplex.injective (by simpa using h))
    -- Smooth local angle α near z₀ = p2ToComplex x₀
    obtain ⟨α, hα_cd, hα_polar, hα_fd⟩ := hasSmoothLocalAngle_at_complex hz₀_ne
    let ω₀ : P2 → ℝ := fun x ↦ (a x *ᵥ (∇ v x).ofLp) 1
    let ω₁ : P2 → ℝ := fun x ↦ -(a x *ᵥ (∇ v x).ofLp) 0
    let θp : ℝ × ℝ → ℝ := fun p ↦
      (∫ s in r_mid..p.1, ω₀ (s • p2E0)) +
        (∫ τ in (0 : ℝ)..p.2,
          -p.1 * dotProduct (polarDir τ).ofLp (a (p.1 • polarDir τ) *ᵥ (∇ v (p.1 • polarDir τ)).ofLp))
    let θ_loc : P2 → ℝ := fun x ↦ θp (‖x‖, α (p2ToComplex x))
    -- Show Φ equals exp(-v + i θ_loc) near p2ToComplex x₀
    have hΦ_eq_loc : Φ =ᶠ[𝓝 (p2ToComplex x₀)]
        fun z ↦ Complex.exp ((-v (p2ToComplex.symm z) : ℂ) +
          (θ_loc (p2ToComplex.symm z) : ℂ) * Complex.I) := by
      have hne_ev : ∀ᶠ z in 𝓝 (p2ToComplex x₀), z ≠ 0 :=
        (isOpen_compl_singleton (x := (0 : ℂ))).mem_nhds hz₀_ne
      have hΩ_open : IsOpen ΩC := p2ToComplex.toHomeomorph.isOpenMap _ (annulusOpen ε r₀).isOpen
      have hΩ_ev : ∀ᶠ z in 𝓝 (p2ToComplex x₀), z ∈ ΩC :=
        hΩ_open.mem_nhds ⟨x₀, hx₀, rfl⟩
      filter_upwards [hα_polar, hne_ev, hΩ_ev] with z hz_pol hz_ne hzΩ
      have hx_mem : p2ToComplex.symm z ∈ (annulusOpen ε r₀ : Set P2) := by
        obtain ⟨y, hy, hyz⟩ := hzΩ; rw [← hyz, p2ToComplex.symm_apply_apply]; exact hy
      have hr_mem : ‖p2ToComplex.symm z‖ ∈ Ioo ε r₀ := p2_mem_annulusOpen.mp hx_mem
      have hnorm_eq : ‖p2ToComplex.symm z‖ = ‖z‖ := p2ToComplex.symm.norm_map z
      -- α z - arg z is an integer multiple of 2π
      have hexp_eq : Complex.exp (((α z - Complex.arg z : ℝ) : ℂ) * Complex.I) = 1 := by
        have hz_norm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
        have h1 : (‖z‖ : ℂ) * Complex.exp ((α z : ℂ) * Complex.I) =
            (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
          rw [← hz_pol, Complex.norm_mul_exp_arg_mul_I]
        have h2 := mul_left_cancel₀ hz_norm_ne h1
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h2, div_self (Complex.exp_ne_zero _)]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_eq
      have hα_sub : α z = Complex.arg z + (k : ℝ) * (2 * Real.pi) := by
        have hk'' : ((α z - Complex.arg z : ℝ) : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
          mul_right_cancel₀ Complex.I_ne_zero (by simpa [mul_assoc] using hk)
        linarith [Complex.ofReal_injective hk'']
      -- Periodicity of integrand gives θ_loc = polarHarmonicConj + k * 2π
      let F_r : ℝ → ℝ := fun τ ↦
        -‖p2ToComplex.symm z‖ * dotProduct (polarDir τ).ofLp
          (a (‖p2ToComplex.symm z‖ • polarDir τ) *ᵥ (∇ v (‖p2ToComplex.symm z‖ • polarDir τ)).ofLp)
      have hF_per : Function.Periodic F_r (2 * Real.pi) := fun τ ↦ by
        simp [F_r, polarDir_add_two_pi]
      have hF_cont : Continuous F_r := by
        have hpos : Continuous (fun τ : ℝ ↦ ‖p2ToComplex.symm z‖ • polarDir τ) :=
          contDiff_polarDir.continuous.const_smul ‖p2ToComplex.symm z‖
        have hmap : ∀ τ : ℝ, ‖p2ToComplex.symm z‖ • polarDir τ ∈ (annulusOpen ε r₀ : Set P2) := fun τ ↦
          p2_mem_annulusOpen.mpr <| by
            rw [norm_smul, Real.norm_of_nonneg (lt_of_le_of_lt hε hr_mem.1).le, polarDir_norm, mul_one]
            exact hr_mem
        have ha_c (i j : Fin 2) : Continuous (fun τ : ℝ ↦ a (‖p2ToComplex.symm z‖ • polarDir τ) i j) :=
          continuous_iff_continuousAt.mpr fun τ ↦
            ContinuousAt.comp (g := fun x ↦ a x i j) (f := fun τ : ℝ ↦ ‖p2ToComplex.symm z‖ • polarDir τ)
              ((ha_cd i j).continuousOn.continuousAt ((annulusOpen ε r₀).isOpen.mem_nhds (hmap τ))) hpos.continuousAt
        have hv_fd : ContinuousOn (fun x ↦ fderiv ℝ v x) (annulusOpen ε r₀ : Set P2) :=
          (hv_c2.fderiv_of_isOpen (annulusOpen ε r₀).isOpen (m := (1 : ℕ∞ω)) (by norm_num)).continuousOn
        have hgr_c (j : Fin 2) : Continuous (fun τ : ℝ ↦ (∇ v (‖p2ToComplex.symm z‖ • polarDir τ)) j) := by
          have heq : (fun τ : ℝ ↦ (∇ v (‖p2ToComplex.symm z‖ • polarDir τ)) j) =
              fun τ ↦ fderiv ℝ v (‖p2ToComplex.symm z‖ • polarDir τ) (EuclideanSpace.single j 1) := by
            ext τ; fin_cases j
            · exact p2_gradient_apply_0' v _
            · exact p2_gradient_apply_1' v _
          rw [heq]
          exact continuous_iff_continuousAt.mpr fun τ ↦
            ContinuousAt.comp (g := fun x ↦ fderiv ℝ v x (EuclideanSpace.single j 1))
              (f := fun τ : ℝ ↦ ‖p2ToComplex.symm z‖ • polarDir τ)
              (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp_continuousOn hv_fd).continuousAt
                ((annulusOpen ε r₀).isOpen.mem_nhds (hmap τ)))
              hpos.continuousAt
        have hpol_c (j : Fin 2) : Continuous (fun τ : ℝ ↦ (polarDir τ) j) :=
          (EuclideanSpace.proj j).continuous.comp contDiff_polarDir.continuous
        have hFeq : F_r = fun τ ↦ -‖p2ToComplex.symm z‖ *
            ((polarDir τ) 0 * (a (‖p2ToComplex.symm z‖ • polarDir τ) 0 0 * (∇ v (‖p2ToComplex.symm z‖ • polarDir τ)) 0 +
              a (‖p2ToComplex.symm z‖ • polarDir τ) 0 1 * (∇ v (‖p2ToComplex.symm z‖ • polarDir τ)) 1) +
             (polarDir τ) 1 * (a (‖p2ToComplex.symm z‖ • polarDir τ) 1 0 * (∇ v (‖p2ToComplex.symm z‖ • polarDir τ)) 0 +
              a (‖p2ToComplex.symm z‖ • polarDir τ) 1 1 * (∇ v (‖p2ToComplex.symm z‖ • polarDir τ)) 1)) := by
          ext τ; simp [F_r, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        rw [hFeq]
        exact continuous_const.mul
          (((hpol_c 0).mul (((ha_c 0 0).mul (hgr_c 0)).add ((ha_c 0 1).mul (hgr_c 1)))).add
           ((hpol_c 1).mul (((ha_c 1 0).mul (hgr_c 0)).add ((ha_c 1 1).mul (hgr_c 1)))))
      have hshift_int : ∫ τ in (0 : ℝ)..(α z), F_r τ =
          (∫ τ in (0 : ℝ)..(Complex.arg z), F_r τ) + (k : ℝ) * (2 * Real.pi) := by
        rw [hα_sub, ← intervalIntegral.integral_add_adjacent_intervals
          (hF_cont.intervalIntegrable 0 (Complex.arg z))
          (hF_cont.intervalIntegrable (Complex.arg z) (Complex.arg z + (k : ℝ) * (2 * Real.pi)))]
        congr 1
        have hper_z : ∀ m : ℤ, ∀ s : ℝ,
            ∫ τ in s..(s + (m : ℝ) * (2 * Real.pi)), F_r τ = (m : ℝ) * (2 * Real.pi) := by
          have h1 : ∀ s : ℝ, ∫ τ in s..(s + 2 * Real.pi), F_r τ = 2 * Real.pi := fun s ↦ by
            have hp := hF_per.intervalIntegral_add_eq s 0
            rw [zero_add] at hp
            rw [hp]
            have hfl := hflux ‖p2ToComplex.symm z‖ hr_mem
            dsimp only [fluxAt] at hfl
            have hneg : ∫ τ in (0 : ℝ)..(2 * Real.pi), F_r τ =
                -∫ τ in (0 : ℝ)..(2 * Real.pi),
                  ‖p2ToComplex.symm z‖ * dotProduct (polarDir τ).ofLp
                    (a (‖p2ToComplex.symm z‖ • polarDir τ) *ᵥ
                      (∇ v (‖p2ToComplex.symm z‖ • polarDir τ)).ofLp) := by
              rw [← intervalIntegral.integral_neg]; congr 1; ext τ; dsimp [F_r]; ring
            linarith
          intro m
          induction m using Int.induction_on with
          | zero => intro s; simp
          | succ n ih =>
            intro s
            have heq : s + ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) =
                (s + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
            rw [heq, ← intervalIntegral.integral_add_adjacent_intervals
              (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _)]
            have ihs := ih s
            push_cast at ihs ⊢
            rw [ihs, h1 (s + (n : ℝ) * (2 * Real.pi))]
            ring
          | pred n ih =>
            intro s
            have heq : s + (-(n : ℤ) : ℝ) * (2 * Real.pi) =
                (s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
            have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (hF_cont.intervalIntegrable s (s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)))
              (hF_cont.intervalIntegrable (s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
                ((s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi))
            have ihs := ih s
            rw [← heq] at hadd
            have h1s := h1 (s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
            simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at hadd ihs h1s ⊢
            rw [show s + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
              s + -(n : ℝ) * (2 * Real.pi) by ring] at h1s
            linarith
        exact hper_z k (Complex.arg z)
      have hθ_rel : θ_loc (p2ToComplex.symm z) =
          polarHarmonicConj a v r_mid (p2ToComplex.symm z) + (k : ℝ) * (2 * Real.pi) := by
        dsimp only [θ_loc, θp, polarHarmonicConj, ω₀]
        rw [p2ToComplex.apply_symm_apply]
        change (∫ s in r_mid..‖p2ToComplex.symm z‖, _) + ∫ τ in (0 : ℝ)..(α z), F_r τ = _
        rw [hshift_int]; ring
      dsimp only [Φ, harmonicConjExp]
      rw [hθ_rel, Complex.ofReal_add, add_mul, ← add_assoc]
      have hper_exp : Complex.exp ((((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [Complex.exp_eq_one_iff]
        refine ⟨k, ?_⟩
        push_cast; ring
      calc Complex.exp (-(v (p2ToComplex.symm z) : ℂ) +
              (polarHarmonicConj a v r_mid (p2ToComplex.symm z) : ℂ) * Complex.I)
          = Complex.exp (-(v (p2ToComplex.symm z) : ℂ) +
              (polarHarmonicConj a v r_mid (p2ToComplex.symm z) : ℂ) * Complex.I) * 1 := by
              rw [mul_one]
        _ = Complex.exp (-(v (p2ToComplex.symm z) : ℂ) +
              (polarHarmonicConj a v r_mid (p2ToComplex.symm z) : ℂ) * Complex.I) *
              Complex.exp ((((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by rw [hper_exp]
        _ = Complex.exp (-(v (p2ToComplex.symm z) : ℂ) +
              (polarHarmonicConj a v r_mid (p2ToComplex.symm z) : ℂ) * Complex.I +
              (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := (Complex.exp_add _ _).symm
    -- Compute fderiv of θ_loc at any point x near x₀, showing it equals (ω₀ x, ω₁ x)
    have hθ_fderiv_ev : ∀ᶠ x in 𝓝 x₀,
        HasFDerivAt θ_loc
          ((ω₀ x) • (EuclideanSpace.proj (0 : Fin 2) : P2 →L[ℝ] ℝ) +
           (ω₁ x) • (EuclideanSpace.proj (1 : Fin 2) : P2 →L[ℝ] ℝ)) x := by
      have hα_c1_ev : ∀ᶠ z in 𝓝 (p2ToComplex x₀), ContDiffAt ℝ 1 α z :=
        (hα_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
      have hα_fd_ev : ∀ᶠ x in 𝓝 x₀,
          ∀ u : ℂ, fderiv ℝ α (p2ToComplex x) u = ((p2ToComplex x)⁻¹ * u).im := by
        -- derive directly from hα_polar!
        have hpol_ev : ∀ᶠ z in 𝓝 (p2ToComplex x₀),
            z = (‖z‖ : ℂ) * Complex.exp ((α z : ℂ) * Complex.I) := hα_polar
        have hopen_ev : ∀ᶠ z in 𝓝 (p2ToComplex x₀),
            ∀ᶠ w in 𝓝 z, w = (‖w‖ : ℂ) * Complex.exp ((α w : ℂ) * Complex.I) :=
          eventually_eventually_nhds.mpr hpol_ev
        have hne_ev : ∀ᶠ z in 𝓝 (p2ToComplex x₀), z ≠ 0 :=
          (isOpen_compl_singleton (x := (0 : ℂ))).mem_nhds hz₀_ne
        filter_upwards [p2ToComplex.continuous.continuousAt.tendsto.eventually hα_c1_ev,
          p2ToComplex.continuous.continuousAt.tendsto.eventually hopen_ev,
          p2ToComplex.continuous.continuousAt.tendsto.eventually hne_ev] with x hx_c1 hx_pol hx_ne u
        have hα_d : DifferentiableAt ℝ α (p2ToComplex x) := hx_c1.differentiableAt (by simp)
        let z : ℂ := p2ToComplex x
        have hz_norm_d : HasFDerivAt (fun w : ℂ ↦ ‖w‖)
            ((1 / ‖z‖) • (innerSL ℝ z)) z := by
          have hsq : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
            have h0 := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
            have heq_f : (fun t : ℂ ↦ ⟪id t, id t⟫_ℝ) = fun w ↦ ‖w‖ ^ 2 := funext fun w ↦ real_inner_self_eq_norm_sq w
            rw [heq_f] at h0
            refine h0.congr_fderiv ?_
            ext v
            simp [fderivInnerCLM_apply, real_inner_comm v z, two_mul]
          have hsqrt := (Real.hasDerivAt_sqrt (by positivity : ‖z‖ ^ 2 ≠ 0)).comp_hasFDerivAt z hsq
          have hsimp : Real.sqrt ∘ (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w ↦ ‖w‖ := by
            ext w; exact Real.sqrt_sq (norm_nonneg w)
          rw [hsimp, Real.sqrt_sq (norm_nonneg z)] at hsqrt
          convert hsqrt using 1
          ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
          field_simp [norm_ne_zero_iff.mpr hx_ne]
        have hexp_d : HasFDerivAt (fun w : ℂ ↦ Complex.exp ((α w : ℂ) * Complex.I))
            (Complex.exp ((α z : ℂ) * Complex.I) •
              (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ α z)))) z := by
          have hlin : HasFDerivAt (fun w : ℂ ↦ (α w : ℂ) * Complex.I)
              ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (Complex.ofRealCLM.comp (fderiv ℝ α z))) z := by
            have h0 := (ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt.comp z
              (Complex.ofRealCLM.hasFDerivAt.comp z hα_d.hasFDerivAt)
            exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp [mul_comm])
          have h := (Complex.hasDerivAt_exp ((α z : ℂ) * Complex.I)).comp_hasFDerivAt z hlin
          refine h.congr_fderiv ?_
          ext v; simp [mul_comm]
        have hprod := (Complex.ofRealCLM.hasFDerivAt.comp z hz_norm_d).mul hexp_d
        have heq_id : HasFDerivAt id _ z := hprod.congr_of_eventuallyEq hx_pol
        have hlin_u := DFunLike.congr_fun (heq_id.unique (hasFDerivAt_id z)) u
        have hz_eq : z = (‖z‖ : ℂ) * Complex.exp ((α z : ℂ) * Complex.I) := hx_pol.self_of_nhds
        have hmul_inv : z⁻¹ * u = ((((1 / ‖z‖) * ⟪z, u⟫_ℝ / ‖z‖ : ℝ) : ℂ)) +
            (fderiv ℝ α z u : ℂ) * Complex.I := by
          have h1 : (‖z‖ : ℂ) * Complex.exp ((α z : ℂ) * Complex.I) = z := hz_eq.symm
          simp only [ContinuousLinearMap.id_apply, add_apply,
            smul_apply, ContinuousLinearMap.comp_apply,
            Complex.ofRealCLM_apply, innerSL_apply_apply,
            smul_eq_mul] at hlin_u
          have hnorm_ne' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx_ne)
          have hlin_u' : u = (‖z‖ : ℂ) * (Complex.exp ((α z : ℂ) * Complex.I) * (Complex.I * (fderiv ℝ α z u : ℂ))) +
              Complex.exp ((α z : ℂ) * Complex.I) * ((1 / ‖z‖ * ⟪z, u⟫_ℝ : ℝ) : ℂ) := by
            conv_lhs => rw [← hlin_u]
            simp only [Function.comp_apply, Complex.ofRealCLM_apply,
              Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
          calc z⁻¹ * u = z⁻¹ * ((‖z‖ : ℂ) * (Complex.exp ((α z : ℂ) * Complex.I) *
                (Complex.I * (fderiv ℝ α z u : ℂ))) +
                Complex.exp ((α z : ℂ) * Complex.I) * ((1 / ‖z‖ * ⟪z, u⟫_ℝ : ℝ) : ℂ)) :=
                congrArg (z⁻¹ * ·) hlin_u'
            _ = _ := by
                conv_lhs => arg 1; arg 1; rw [← h1]
                push_cast
                field_simp [hnorm_ne', Complex.exp_ne_zero _]
                ring
        have him := congrArg Complex.im hmul_inv
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at him
        simpa [z] using him.symm
      have hα_c1_p : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 α (p2ToComplex x) :=
        p2ToComplex.continuous.continuousAt.tendsto.eventually hα_c1_ev
      have hθp_c1_ev : ∀ᶠ x in 𝓝 x₀,
          let ω₀' := ω₀ x
          let ω₁' := ω₁ x
          HasFDerivAt θ_loc
            ((ω₀') • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
             (ω₁') • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
        filter_upwards [(annulusOpen ε r₀).isOpen.mem_nhds hx₀, hα_c1_p, hα_fd_ev,
          p2ToComplex.continuous.continuousAt.tendsto.eventually hα_polar]
          with x hx hαx hαfdx hz_pol_x_raw
        have hrx := p2_mem_annulusOpen.mp hx
        have hrx_pos : 0 < ‖x‖ := lt_of_le_of_lt hε hrx.1
        have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hrx_pos.ne'
        have hθp_d := hasFDerivAt_polarHarmonicConj_aux hε hr_mid ha_cd hv_c2 hdiv
          (r₀' := ‖x‖) (t₀ := α (p2ToComplex x)) hrx
        -- Prove HasFDerivAt θp at (‖x‖, α (p2ToComplex x)) via continuous partial derivatives
        have hθp_fd : HasFDerivAt θp
            ((Real.cos (α (p2ToComplex x)) * ω₀ (‖x‖ • polarDir (α (p2ToComplex x))) +
              Real.sin (α (p2ToComplex x)) * ω₁ (‖x‖ • polarDir (α (p2ToComplex x)))) •
                ContinuousLinearMap.fst ℝ ℝ ℝ +
             (‖x‖ * (-Real.sin (α (p2ToComplex x)) * ω₀ (‖x‖ • polarDir (α (p2ToComplex x))) +
              Real.cos (α (p2ToComplex x)) * ω₁ (‖x‖ • polarDir (α (p2ToComplex x))))) •
                ContinuousLinearMap.snd ℝ ℝ ℝ)
            (‖x‖, α (p2ToComplex x)) := by
          -- Use C¹ criterion: partial derivatives exist and are continuous near (‖x‖, α(z))
          have hω0_c : ContinuousOn ω₀ (annulusOpen ε r₀ : Set P2) := by
            have heq : ω₀ = fun y ↦ a y 1 0 * fderiv ℝ v y p2E0 + a y 1 1 * fderiv ℝ v y p2E1 := by
              ext y; simp [ω₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
                p2_gradient_apply_0', p2_gradient_apply_1']
            rw [heq]
            have hfd := (hv_c2.fderiv_of_isOpen (annulusOpen ε r₀).isOpen (m := 1) (by norm_num)).continuousOn
            exact ((ha_cd 1 0).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd)).add
              ((ha_cd 1 1).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd))
          have hω1_c : ContinuousOn ω₁ (annulusOpen ε r₀ : Set P2) := by
            have heq : ω₁ = fun y ↦ -(a y 0 0 * fderiv ℝ v y p2E0 + a y 0 1 * fderiv ℝ v y p2E1) := by
              ext y; simp [ω₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
                p2_gradient_apply_0', p2_gradient_apply_1']
            rw [heq]
            have hfd := (hv_c2.fderiv_of_isOpen (annulusOpen ε r₀).isOpen (m := 1) (by norm_num)).continuousOn
            exact (((ha_cd 0 0).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd)).add
              ((ha_cd 0 1).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd))).neg
          let pr : ℝ × ℝ → ℝ := fun p ↦
            Real.cos p.2 * ω₀ (p.1 • polarDir p.2) + Real.sin p.2 * ω₁ (p.1 • polarDir p.2)
          let pt : ℝ × ℝ → ℝ := fun p ↦
            p.1 * (-Real.sin p.2 * ω₀ (p.1 • polarDir p.2) + Real.cos p.2 * ω₁ (p.1 • polarDir p.2))
          have hpos_c : Continuous (fun p : ℝ × ℝ ↦ p.1 • polarDir p.2) :=
            continuous_fst.smul (contDiff_polarDir.continuous.comp continuous_snd)
          have hW_open : IsOpen (Ioo ε r₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
          have hW_mem : (‖x‖, α (p2ToComplex x)) ∈ Ioo ε r₀ ×ˢ (univ : Set ℝ) := ⟨hrx, mem_univ _⟩
          have hmap_W : ∀ p ∈ Ioo ε r₀ ×ˢ (univ : Set ℝ), p.1 • polarDir p.2 ∈ (annulusOpen ε r₀ : Set P2) :=
            fun p hp ↦ p2_mem_annulusOpen.mpr <| by
              rw [norm_smul, Real.norm_of_nonneg (lt_of_le_of_lt hε hp.1.1).le, polarDir_norm, mul_one]
              exact hp.1
          have hpr_c : ContinuousOn pr (Ioo ε r₀ ×ˢ (univ : Set ℝ)) :=
            ((Real.continuous_cos.comp continuous_snd).continuousOn.mul (hω0_c.comp hpos_c.continuousOn hmap_W)).add
              ((Real.continuous_sin.comp continuous_snd).continuousOn.mul (hω1_c.comp hpos_c.continuousOn hmap_W))
          have hpt_c : ContinuousOn pt (Ioo ε r₀ ×ˢ (univ : Set ℝ)) :=
            continuous_fst.continuousOn.mul
              (((Real.continuous_sin.comp continuous_snd).neg.continuousOn.mul (hω0_c.comp hpos_c.continuousOn hmap_W)).add
               ((Real.continuous_cos.comp continuous_snd).continuousOn.mul (hω1_c.comp hpos_c.continuousOn hmap_W)))
          -- Direct ε-δ MVT proof of HasFDerivAt θp from continuous partial derivatives!
          rw [hasFDerivAt_iff_isLittleO_nhds_zero]
          refine Asymptotics.isLittleO_iff.mpr fun η hη ↦ ?_
          have hpr_ca := hpr_c.continuousAt (hW_open.mem_nhds hW_mem)
          have hpt_ca := hpt_c.continuousAt (hW_open.mem_nhds hW_mem)
          have hev_all : ∀ᶠ p : ℝ × ℝ in 𝓝 (‖x‖, α (p2ToComplex x)),
              p ∈ Ioo ε r₀ ×ˢ (univ : Set ℝ) ∧
              pr p ∈ ball (pr (‖x‖, α (p2ToComplex x))) (η / 2) ∧
              pt p ∈ ball (pt (‖x‖, α (p2ToComplex x))) (η / 2) :=
            Filter.inter_mem (hW_open.mem_nhds hW_mem)
              (Filter.inter_mem (hpr_ca.eventually (Metric.ball_mem_nhds _ (half_pos hη)))
                (hpt_ca.eventually (Metric.ball_mem_nhds _ (half_pos hη))))
          obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev_all
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with h hh
          have hh_norm : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
          have hh1 : |h.1| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_fst_le h
          have hh2 : |h.2| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_snd_le h
          have hseg1 : ∀ s ∈ uIcc 0 h.1, (‖x‖ + s, α (p2ToComplex x)) ∈ ball (‖x‖, α (p2ToComplex x)) δ := by
            intro s hs
            have hs_abs : |s| ≤ |h.1| := by
              rcases le_total 0 h.1 with h0 | h0
              · rw [uIcc_of_le h0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
              · rw [uIcc_of_ge h0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
            simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, add_sub_cancel_left,
              sub_self, abs_zero]
            exact ⟨hs_abs.trans_lt (hh1.trans_lt hh_norm), hδ⟩
          have hseg2 : ∀ s ∈ uIcc 0 h.2, (‖x‖ + h.1, α (p2ToComplex x) + s) ∈ ball (‖x‖, α (p2ToComplex x)) δ := by
            intro s hs
            have hs_abs : |s| ≤ |h.2| := by
              rcases le_total 0 h.2 with h0 | h0
              · rw [uIcc_of_le h0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
              · rw [uIcc_of_ge h0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
            simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, add_sub_cancel_left]
            exact ⟨hh1.trans_lt hh_norm, hs_abs.trans_lt (hh2.trans_lt hh_norm)⟩
          have hd1_mvt : |θp (‖x‖ + h.1, α (p2ToComplex x)) - θp (‖x‖, α (p2ToComplex x)) -
              pr (‖x‖, α (p2ToComplex x)) * h.1| ≤ (η / 2) * |h.1| := by
            let φ1 : ℝ → ℝ := fun s ↦ θp (‖x‖ + s, α (p2ToComplex x)) - pr (‖x‖, α (p2ToComplex x)) * s
            have hφ1_d : ∀ s ∈ uIcc 0 h.1, HasDerivAt φ1 (pr (‖x‖ + s, α (p2ToComplex x)) - pr (‖x‖, α (p2ToComplex x))) s := by
              intro s hs
              have hmem := (hδ_ball (hseg1 s hs)).1
              have hpd : HasDerivAt (fun r ↦ θp (r, α (p2ToComplex x)))
                  (pr (‖x‖ + s, α (p2ToComplex x))) (‖x‖ + s) :=
                (hasFDerivAt_polarHarmonicConj_aux hε hr_mid ha_cd hv_c2 hdiv
                  (r₀' := ‖x‖ + s) (t₀ := α (p2ToComplex x)) hmem.1).1
              have hcomp := hpd.comp s ((hasDerivAt_id s).const_add ‖x‖)
              have hcomp' : HasDerivAt (fun s ↦ θp (‖x‖ + s, α (p2ToComplex x)))
                  (pr (‖x‖ + s, α (p2ToComplex x))) s := by
                simpa [Function.comp_def] using hcomp
              have hlin_d : HasDerivAt (fun s : ℝ ↦ pr (‖x‖, α (p2ToComplex x)) * s)
                  (pr (‖x‖, α (p2ToComplex x))) s := by
                simpa using (hasDerivAt_id s).const_mul (pr (‖x‖, α (p2ToComplex x)))
              exact hcomp'.sub hlin_d
            have hbd : ∀ s ∈ uIcc 0 h.1, ‖pr (‖x‖ + s, α (p2ToComplex x)) - pr (‖x‖, α (p2ToComplex x))‖ ≤ η / 2 := by
              intro s hs
              have hmem : dist (pr (‖x‖ + s, α (p2ToComplex x))) (pr (‖x‖, α (p2ToComplex x))) < η / 2 :=
                (hδ_ball (hseg1 s hs)).2.1
              rw [Real.dist_eq, ← Real.norm_eq_abs] at hmem
              exact hmem.le
            have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (f := φ1) (s := uIcc 0 h.1) (C := η / 2)
              (fun s hs ↦ (hφ1_d s hs).hasDerivWithinAt) hbd
              (convex_uIcc 0 h.1) left_mem_uIcc right_mem_uIcc
            rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
            have heq : φ1 h.1 - φ1 0 = θp (‖x‖ + h.1, α (p2ToComplex x)) - θp (‖x‖, α (p2ToComplex x)) -
                pr (‖x‖, α (p2ToComplex x)) * h.1 := by
              dsimp only [φ1]; rw [add_zero, mul_zero, sub_zero]; ring
            rwa [heq] at hmvt
          have hd2_mvt : |θp (‖x‖ + h.1, α (p2ToComplex x) + h.2) - θp (‖x‖ + h.1, α (p2ToComplex x)) -
              pt (‖x‖, α (p2ToComplex x)) * h.2| ≤ (η / 2) * |h.2| := by
            let φ2 : ℝ → ℝ := fun s ↦ θp (‖x‖ + h.1, α (p2ToComplex x) + s) - pt (‖x‖, α (p2ToComplex x)) * s
            have hφ2_d : ∀ s ∈ uIcc 0 h.2, HasDerivAt φ2 (pt (‖x‖ + h.1, α (p2ToComplex x) + s) - pt (‖x‖, α (p2ToComplex x))) s := by
              intro s hs
              have hmem := (hδ_ball (hseg2 s hs)).1
              have hpd : HasDerivAt (fun t ↦ θp (‖x‖ + h.1, t))
                  (pt (‖x‖ + h.1, α (p2ToComplex x) + s)) (α (p2ToComplex x) + s) :=
                (hasFDerivAt_polarHarmonicConj_aux hε hr_mid ha_cd hv_c2 hdiv
                  (r₀' := ‖x‖ + h.1) (t₀ := α (p2ToComplex x) + s) hmem.1).2
              have hcomp := hpd.comp s ((hasDerivAt_id s).const_add (α (p2ToComplex x)))
              have hcomp' : HasDerivAt (fun s ↦ θp (‖x‖ + h.1, α (p2ToComplex x) + s))
                  (pt (‖x‖ + h.1, α (p2ToComplex x) + s)) s := by
                simpa [Function.comp_def] using hcomp
              have hlin_d : HasDerivAt (fun s : ℝ ↦ pt (‖x‖, α (p2ToComplex x)) * s)
                  (pt (‖x‖, α (p2ToComplex x))) s := by
                simpa using (hasDerivAt_id s).const_mul (pt (‖x‖, α (p2ToComplex x)))
              exact hcomp'.sub hlin_d
            have hbd : ∀ s ∈ uIcc 0 h.2, ‖pt (‖x‖ + h.1, α (p2ToComplex x) + s) - pt (‖x‖, α (p2ToComplex x))‖ ≤ η / 2 := by
              intro s hs
              have hmem : dist (pt (‖x‖ + h.1, α (p2ToComplex x) + s)) (pt (‖x‖, α (p2ToComplex x))) < η / 2 :=
                (hδ_ball (hseg2 s hs)).2.2
              rw [Real.dist_eq, ← Real.norm_eq_abs] at hmem
              exact hmem.le
            have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (f := φ2) (s := uIcc 0 h.2) (C := η / 2)
              (fun s hs ↦ (hφ2_d s hs).hasDerivWithinAt) hbd
              (convex_uIcc 0 h.2) left_mem_uIcc right_mem_uIcc
            rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
            have heq : φ2 h.2 - φ2 0 = θp (‖x‖ + h.1, α (p2ToComplex x) + h.2) - θp (‖x‖ + h.1, α (p2ToComplex x)) -
                pt (‖x‖, α (p2ToComplex x)) * h.2 := by
              dsimp only [φ2]; rw [add_zero, mul_zero, sub_zero]; ring
            rwa [heq] at hmvt
          simp only [Real.norm_eq_abs, add_apply, smul_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
          have htri : |θp (‖x‖ + h.1, α (p2ToComplex x) + h.2) - θp (‖x‖, α (p2ToComplex x)) -
              (pr (‖x‖, α (p2ToComplex x)) * h.1 + pt (‖x‖, α (p2ToComplex x)) * h.2)| ≤
              |θp (‖x‖ + h.1, α (p2ToComplex x)) - θp (‖x‖, α (p2ToComplex x)) - pr (‖x‖, α (p2ToComplex x)) * h.1| +
              |θp (‖x‖ + h.1, α (p2ToComplex x) + h.2) - θp (‖x‖ + h.1, α (p2ToComplex x)) - pt (‖x‖, α (p2ToComplex x)) * h.2| := by
            rw [show θp (‖x‖ + h.1, α (p2ToComplex x) + h.2) - θp (‖x‖, α (p2ToComplex x)) -
                (pr (‖x‖, α (p2ToComplex x)) * h.1 + pt (‖x‖, α (p2ToComplex x)) * h.2) =
              (θp (‖x‖ + h.1, α (p2ToComplex x)) - θp (‖x‖, α (p2ToComplex x)) - pr (‖x‖, α (p2ToComplex x)) * h.1) +
              (θp (‖x‖ + h.1, α (p2ToComplex x) + h.2) - θp (‖x‖ + h.1, α (p2ToComplex x)) - pt (‖x‖, α (p2ToComplex x)) * h.2) by ring]
            exact abs_add_le _ _
          have hsum_le : (η / 2) * |h.1| + (η / 2) * |h.2| ≤ η * ‖h‖ := by
            calc (η / 2) * |h.1| + (η / 2) * |h.2|
                ≤ (η / 2) * ‖h‖ + (η / 2) * ‖h‖ :=
                  add_le_add (mul_le_mul_of_nonneg_left hh1 (half_pos hη).le)
                    (mul_le_mul_of_nonneg_left hh2 (half_pos hη).le)
              _ = η * ‖h‖ := by ring
          exact htri.trans ((add_le_add hd1_mvt hd2_mvt).trans hsum_le)
        -- Chain rule: compose θp with x ↦ (‖x‖, α (p2ToComplex x))
        have hnorm_d : HasFDerivAt (fun y : P2 ↦ ‖y‖) ((1 / ‖x‖) • innerSL ℝ x) x := by
          have hsq : HasFDerivAt (fun y : P2 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
            have h0 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
            have hfn : (fun y : P2 ↦ ⟪id y, id y⟫_ℝ) = fun y : P2 ↦ ‖y‖ ^ 2 := by
              ext y; exact real_inner_self_eq_norm_sq y
            rw [hfn] at h0
            convert h0 using 1
            ext w
            simp [fderivInnerCLM_apply, real_inner_comm, two_mul]
          have hsqrt := (Real.hasDerivAt_sqrt (by positivity : ‖x‖ ^ 2 ≠ 0)).comp_hasFDerivAt x hsq
          have hsimp : (fun y : P2 ↦ Real.sqrt (‖y‖ ^ 2)) = fun y ↦ ‖y‖ := by
            ext y; exact Real.sqrt_sq (norm_nonneg y)
          change HasFDerivAt (fun y : P2 ↦ Real.sqrt (‖y‖ ^ 2)) _ x at hsqrt
          rw [hsimp, Real.sqrt_sq (norm_nonneg x)] at hsqrt
          convert hsqrt using 1
          ext w; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
          field_simp [norm_ne_zero_iff.mpr hx_ne]
        have hα_comp : HasFDerivAt (fun y : P2 ↦ α (p2ToComplex y))
            ((fderiv ℝ α (p2ToComplex x)).comp p2ToComplex.toContinuousLinearMap) x :=
          (hαx.differentiableAt (by simp)).hasFDerivAt.comp x p2ToComplex.hasFDerivAt
        have hcomp := hθp_fd.comp x (hnorm_d.prodMk hα_comp)
        -- Show the resulting CLM equals ω₀ x • proj 0 + ω₁ x • proj 1
        have hz_pol_x : p2ToComplex x = (‖x‖ : ℂ) * Complex.exp ((α (p2ToComplex x) : ℂ) * Complex.I) := by
          rw [← p2ToComplex.norm_map x]
          exact hz_pol_x_raw
        refine hcomp.congr_fderiv ?_
        ext w
        have hcos : Real.cos (α (p2ToComplex x)) = x 0 / ‖x‖ := by
          have hre := congrArg Complex.re hz_pol_x
          rw [Complex.exp_mul_I, p2ToComplex_apply'] at hre
          rw [eq_div_iff hrx_pos.ne', mul_comm]
          have hre' : x 0 = ‖x‖ * Real.cos (α (p2ToComplex x)) := by
            simpa [Complex.mul_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using hre
          exact hre'.symm
        have hsin : Real.sin (α (p2ToComplex x)) = x 1 / ‖x‖ := by
          have him := congrArg Complex.im hz_pol_x
          rw [Complex.exp_mul_I, p2ToComplex_apply'] at him
          rw [eq_div_iff hrx_pos.ne', mul_comm]
          have him' : x 1 = ‖x‖ * Real.sin (α (p2ToComplex x)) := by
            simpa [Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using him
          exact him'.symm
        have hpol_x : ‖x‖ • polarDir (α (p2ToComplex x)) = x := by
          ext i; fin_cases i
          · change ‖x‖ * (polarDir (α (p2ToComplex x))) 0 = x 0
            rw [polarDir_apply_0, hcos]; field_simp [hrx_pos.ne']
          · change ‖x‖ * (polarDir (α (p2ToComplex x))) 1 = x 1
            rw [polarDir_apply_1, hsin]; field_simp [hrx_pos.ne']
        change
          (Real.cos (α (p2ToComplex x)) * ω₀ (‖x‖ • polarDir (α (p2ToComplex x))) +
            Real.sin (α (p2ToComplex x)) * ω₁ (‖x‖ • polarDir (α (p2ToComplex x)))) * ((1 / ‖x‖) * ⟪x, w⟫_ℝ) +
          (‖x‖ * (-Real.sin (α (p2ToComplex x)) * ω₀ (‖x‖ • polarDir (α (p2ToComplex x))) +
            Real.cos (α (p2ToComplex x)) * ω₁ (‖x‖ • polarDir (α (p2ToComplex x))))) *
            (fderiv ℝ α (p2ToComplex x) (p2ToComplex w)) =
          (ω₀ x) * w 0 + (ω₁ x) * w 1
        rw [hpol_x, hαfdx (p2ToComplex w)]
        have hinv_im : ((p2ToComplex x)⁻¹ * p2ToComplex w).im =
            (x 0 * w 1 - x 1 * w 0) / ‖x‖ ^ 2 := by
          rw [Complex.inv_def, Complex.normSq_eq_norm_sq, p2ToComplex.norm_map x]
          simp [Complex.mul_im]
          rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
          field_simp [hrx_pos.ne']
          ring
        rw [hinv_im, p2_inner_eq', hcos, hsin]
        field_simp [hrx_pos.ne']
        have hsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := (p2_norm_sq_eq' x).symm
        rw [← hsq]; ring
      exact hθp_c1_ev
    -- Deduce ContDiffAt ℝ 1 Φ, J_g-holomorphy, and exact Jacobian at p2ToComplex x₀
    let w_loc : ℂ → ℂ := fun z ↦
      (-v (p2ToComplex.symm z) : ℂ) + (θ_loc (p2ToComplex.symm z) : ℂ) * Complex.I
    have hΦ_eq_exp : Φ =ᶠ[𝓝 (p2ToComplex x₀)] fun z ↦ Complex.exp (w_loc z) := hΦ_eq_loc
    have hθ_c1_at : ContDiffAt ℝ 1 θ_loc x₀ := by
      have hfd_c : ContinuousOn (fun x ↦ (ω₀ x) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
          (ω₁ x) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) (annulusOpen ε r₀ : Set P2) := by
        have hfdv := (hv_c2.fderiv_of_isOpen (annulusOpen ε r₀).isOpen (m := 1) (by norm_num)).continuousOn
        have hω0_co : ContinuousOn ω₀ (annulusOpen ε r₀ : Set P2) := by
          have heq : ω₀ = fun y ↦ a y 1 0 * fderiv ℝ v y p2E0 + a y 1 1 * fderiv ℝ v y p2E1 := by
            ext y; simp [ω₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              p2_gradient_apply_0', p2_gradient_apply_1']
          rw [heq]
          exact ((ha_cd 1 0).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfdv)).add
            ((ha_cd 1 1).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfdv))
        have hω1_co : ContinuousOn ω₁ (annulusOpen ε r₀ : Set P2) := by
          have heq : ω₁ = fun y ↦ -(a y 0 0 * fderiv ℝ v y p2E0 + a y 0 1 * fderiv ℝ v y p2E1) := by
            ext y; simp [ω₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              p2_gradient_apply_0', p2_gradient_apply_1']
          rw [heq]
          exact (((ha_cd 0 0).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfdv)).add
            ((ha_cd 0 1).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfdv))).neg
        exact (hω0_co.smul continuousOn_const).add (hω1_co.smul continuousOn_const)
      exact contDiffAt_succ_iff_hasFDerivAt.mpr
        ⟨fun x ↦ (ω₀ x) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
            (ω₁ x) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)),
         Filter.eventually_iff_exists_mem.mp hθ_fderiv_ev,
         contDiffAt_zero.mpr ⟨_, (annulusOpen ε r₀).isOpen.mem_nhds hx₀, hfd_c⟩⟩
    have hw_c1 : ContDiffAt ℝ 1 w_loc (p2ToComplex x₀) := by
      have hv_at : ContDiffAt ℝ 1 (fun z : ℂ ↦ -v (p2ToComplex.symm z)) (p2ToComplex x₀) := by
        have hv1 : ContDiffAt ℝ 1 (fun x : P2 ↦ -v x) (p2ToComplex.symm (p2ToComplex x₀)) := by
          rw [p2ToComplex.symm_apply_apply]
          exact ((hv_c2.contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds hx₀)).of_le (by norm_num)).neg
        exact hv1.comp (p2ToComplex x₀) p2ToComplex.symm.contDiff.contDiffAt
      have hθ_at : ContDiffAt ℝ 1 (fun z : ℂ ↦ θ_loc (p2ToComplex.symm z)) (p2ToComplex x₀) := by
        have hθ' : ContDiffAt ℝ 1 θ_loc (p2ToComplex.symm (p2ToComplex x₀)) := by
          rwa [p2ToComplex.symm_apply_apply]
        exact hθ'.comp (p2ToComplex x₀) p2ToComplex.symm.contDiff.contDiffAt
      have h1 : ContDiffAt ℝ 1 (fun z : ℂ ↦ ((-v (p2ToComplex.symm z) : ℝ) : ℂ)) (p2ToComplex x₀) :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp _ hv_at
      have h2 : ContDiffAt ℝ 1 (fun z : ℂ ↦ (θ_loc (p2ToComplex.symm z) : ℂ) * Complex.I) (p2ToComplex x₀) :=
        (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hθ_at).mul contDiffAt_const
      exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp [w_loc])
    have hΦ_c1 : ContDiffAt ℝ 1 Φ (p2ToComplex x₀) := by
      have hexp_cd : ContDiff ℝ 1 (Complex.exp : ℂ → ℂ) :=
        (Complex.contDiff_exp (𝕜 := ℂ) (n := (1 : ℕ∞ω))).restrict_scalars ℝ
      exact (hexp_cd.contDiffAt.comp (p2ToComplex x₀) hw_c1).congr_of_eventuallyEq hΦ_eq_exp
    have hfd_Φ : fderiv ℝ Φ (p2ToComplex x₀) =
        (ContinuousLinearMap.mulLeftRight ℝ ℂ (Φ (p2ToComplex x₀)) 1).comp
          (fderiv ℝ w_loc (p2ToComplex x₀)) := by
      rw [hΦ_eq_exp.fderiv_eq]
      have h1 := ((Complex.hasDerivAt_exp (w_loc (p2ToComplex x₀))).hasFDerivAt.restrictScalars ℝ).comp
        (p2ToComplex x₀) (hw_c1.differentiableAt (by simp)).hasFDerivAt
      change fderiv ℝ (Complex.exp ∘ w_loc) (p2ToComplex x₀) = _
      rw [h1.fderiv]
      ext u
      change (fderiv ℝ w_loc (p2ToComplex x₀) u) * Complex.exp (w_loc (p2ToComplex x₀)) =
        Φ (p2ToComplex x₀) * (fderiv ℝ w_loc (p2ToComplex x₀) u) * 1
      rw [hΦ_eq_exp.self_of_nhds, mul_one, mul_comm]
    have hθ_fd0 := hθ_fderiv_ev.self_of_nhds
    have hgrad_neg : ∇ (fun y : P2 ↦ -v y) x₀ = -∇ v x₀ := by
      simp [gradient]
    have hd0 : fderiv ℝ θ_loc x₀ p2E0 = -(a x₀ *ᵥ (∇ (fun y ↦ -v y) x₀).ofLp) 1 := by
      rw [hθ_fd0.fderiv, hgrad_neg]
      simp [ω₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hd1 : fderiv ℝ θ_loc x₀ p2E1 = (a x₀ *ᵥ (∇ (fun y ↦ -v y) x₀).ofLp) 0 := by
      rw [hθ_fd0.fderiv, hgrad_neg]
      simp [ω₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hw_J : ∀ u : ℂ,
        fderiv ℝ w_loc (p2ToComplex x₀) (hodgeACS f x₀ u) =
          Complex.I * fderiv ℝ w_loc (p2ToComplex x₀) u := by
      have hw_eq : w_loc = fun z ↦ ((-v) (p2ToComplex.symm z) : ℂ) + (θ_loc (p2ToComplex.symm z) : ℂ) * Complex.I := by
        ext z; simp [w_loc]
      rw [hw_eq]
      exact intertwines_hodgeACS_of_hodge_dual (hf_imm x₀ (hsub hx₀))
        (((hv_c2.contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds hx₀)).differentiableAt (by simp)).neg)
        hθ_fd0.differentiableAt hd0 hd1
    have hΦ_J : ∀ u : ℂ,
        fderiv ℝ Φ (p2ToComplex x₀) (hodgeACS f x₀ u) =
          Complex.I * fderiv ℝ Φ (p2ToComplex x₀) u := by
      intro u
      rw [hfd_Φ]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, mul_one, hw_J u]
      ring
    -- Exact Jacobian determinant: |det DΦ| = ‖Φ‖² * det(Dw_loc) = exp(-2v) * ⟨∇v, a ∇v⟩
    have hdet_w : LinearMap.det (fderiv ℝ w_loc (p2ToComplex x₀)).toLinearMap =
        matrixBilinearForm (a x₀) (∇ v x₀) (∇ v x₀) := by
      let b := Complex.basisOneI
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have hw_app : ∀ u : ℂ, fderiv ℝ w_loc (p2ToComplex x₀) u =
          ((-fderiv ℝ v x₀ (p2ToComplex.symm u)) : ℂ) +
          (fderiv ℝ θ_loc x₀ (p2ToComplex.symm u) : ℂ) * Complex.I := by
        intro u
        have h1 : HasFDerivAt (fun z : ℂ ↦ Complex.ofRealCLM (-v (p2ToComplex.symm z)))
            (Complex.ofRealCLM.comp ((-(fderiv ℝ v x₀)).comp p2ToComplex.symm.toContinuousLinearMap))
            (p2ToComplex x₀) := by
          have hv' : HasFDerivAt v (fderiv ℝ v x₀) (p2ToComplex.symm (p2ToComplex x₀)) := by
            rw [p2ToComplex.symm_apply_apply]
            exact ((hv_c2.contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds hx₀)).differentiableAt (by simp)).hasFDerivAt
          have hcomp := Complex.ofRealCLM.hasFDerivAt.comp (p2ToComplex x₀)
            (hv'.comp (p2ToComplex x₀) p2ToComplex.symm.hasFDerivAt).neg
          exact hcomp.congr_fderiv (by ext w; simp)
        have h2 : HasFDerivAt (fun z : ℂ ↦ (ContinuousLinearMap.mulLeftRight ℝ ℂ 1 Complex.I) (Complex.ofRealCLM (θ_loc (p2ToComplex.symm z))))
            ((ContinuousLinearMap.mulLeftRight ℝ ℂ 1 Complex.I).comp
              (Complex.ofRealCLM.comp ((fderiv ℝ θ_loc x₀).comp p2ToComplex.symm.toContinuousLinearMap)))
            (p2ToComplex x₀) := by
          have hθ' : HasFDerivAt θ_loc (fderiv ℝ θ_loc x₀) (p2ToComplex.symm (p2ToComplex x₀)) := by
            rw [p2ToComplex.symm_apply_apply]
            exact hθ_fd0.differentiableAt.hasFDerivAt
          have hcomp := (ContinuousLinearMap.mulLeftRight ℝ ℂ 1 Complex.I).hasFDerivAt.comp (p2ToComplex x₀)
            (Complex.ofRealCLM.hasFDerivAt.comp (p2ToComplex x₀)
              (hθ'.comp (p2ToComplex x₀) p2ToComplex.symm.hasFDerivAt))
          exact hcomp.congr_fderiv (by ext w; simp)
        have hw_eq : w_loc = (fun z : ℂ ↦ Complex.ofRealCLM (-v (p2ToComplex.symm z))) +
            (fun z : ℂ ↦ (ContinuousLinearMap.mulLeftRight ℝ ℂ 1 Complex.I) (Complex.ofRealCLM (θ_loc (p2ToComplex.symm z)))) := by
          ext z; simp [w_loc]
        rw [hw_eq, (h1.add h2).fderiv]
        simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply,
          ContinuousLinearMap.mulLeftRight_apply, one_mul, Complex.ofRealCLM_apply,
          Complex.ofReal_neg, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
          LinearMap.coe_toContinuousLinearMap']
      have hsymm_1 : p2ToComplex.symm 1 = p2E0 := by apply p2ToComplex.injective; simp
      have hsymm_I : p2ToComplex.symm Complex.I = p2E1 := by apply p2ToComplex.injective; simp
      have hm := LinearMap.toMatrix_apply b b (fderiv ℝ w_loc (p2ToComplex x₀)).toLinearMap
      have h00 : LinearMap.toMatrix b b (fderiv ℝ w_loc (p2ToComplex x₀)).toLinearMap 0 0 =
          -(∇ v x₀) 0 := by
        rw [hm, show (b.repr ((fderiv ℝ w_loc (p2ToComplex x₀)).toLinearMap (b 0))) 0 =
            (fderiv ℝ w_loc (p2ToComplex x₀) 1).re by simp [b, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]]
        rw [hw_app, hsymm_1]; simp [p2_gradient_apply_0']
      have h10 : LinearMap.toMatrix b b (fderiv ℝ w_loc (p2ToComplex x₀)).toLinearMap 1 0 =
          (a x₀ *ᵥ (∇ v x₀).ofLp) 1 := by
        rw [hm, show (b.repr ((fderiv ℝ w_loc (p2ToComplex x₀)).toLinearMap (b 0))) 1 =
            (fderiv ℝ w_loc (p2ToComplex x₀) 1).im by simp [b, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]]
        rw [hw_app, hsymm_1, hθ_fd0.fderiv]; simp [ω₀]
      have h01 : LinearMap.toMatrix b b (fderiv ℝ w_loc (p2ToComplex x₀)).toLinearMap 0 1 =
          -(∇ v x₀) 1 := by
        rw [hm, show (b.repr ((fderiv ℝ w_loc (p2ToComplex x₀)).toLinearMap (b 1))) 0 =
            (fderiv ℝ w_loc (p2ToComplex x₀) Complex.I).re by simp [b, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]]
        rw [hw_app, hsymm_I]; simp [p2_gradient_apply_1']
      have h11 : LinearMap.toMatrix b b (fderiv ℝ w_loc (p2ToComplex x₀)).toLinearMap 1 1 =
          -(a x₀ *ᵥ (∇ v x₀).ofLp) 0 := by
        rw [hm, show (b.repr ((fderiv ℝ w_loc (p2ToComplex x₀)).toLinearMap (b 1))) 1 =
            (fderiv ℝ w_loc (p2ToComplex x₀) Complex.I).im by simp [b, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]]
        rw [hw_app, hsymm_I, hθ_fd0.fderiv]; simp [ω₁]
      rw [h00, h10, h01, h11, matrixBilinearForm_apply]
      simp [dotProduct, Fin.sum_univ_two]
    have hdet_nn : 0 ≤ matrixBilinearForm (a x₀) (∇ v x₀) (∇ v x₀) := by
      by_cases h0 : ∇ v x₀ = 0
      · rw [h0]; simp
      · rw [matrixBilinearForm_apply]
        exact (hodgeMatrix_quad_pos (hf_imm x₀ (hsub hx₀)) h0).le
    have hdet_Φ : |(fderiv ℝ Φ (p2ToComplex x₀)).det| =
        Real.exp (-2 * v x₀) * matrixBilinearForm (a x₀) (∇ v x₀) (∇ v x₀) := by
      change |LinearMap.det (fderiv ℝ Φ (p2ToComplex x₀)).toLinearMap| = _
      rw [hfd_Φ, show ((ContinuousLinearMap.mulLeftRight ℝ ℂ (Φ (p2ToComplex x₀)) 1).comp
          (fderiv ℝ w_loc (p2ToComplex x₀))).toLinearMap =
          (ContinuousLinearMap.mulLeftRight ℝ ℂ (Φ (p2ToComplex x₀)) 1).toLinearMap.comp
          (fderiv ℝ w_loc (p2ToComplex x₀)).toLinearMap from rfl,
        LinearMap.det_comp, det_mulLeft_complex, hdet_w, norm_harmonicConjExp,
        p2ToComplex.symm_apply_apply,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) hdet_nn)]
      rw [← Real.exp_nat_mul]; congr 2; ring
    have hbij_iff : Bijective (fderiv ℝ Φ (p2ToComplex x₀)) ↔ ∇ v x₀ ≠ 0 := by
      constructor
      · intro hbij h0
        have hdet0 : LinearMap.det (fderiv ℝ Φ (p2ToComplex x₀)).toLinearMap = 0 := by
          have := hdet_Φ
          rw [h0, matrixBilinearForm_apply] at this
          simpa [ContinuousLinearMap.det] using this
        have hne_bot : LinearMap.ker (fderiv ℝ Φ (p2ToComplex x₀)).toLinearMap ≠ ⊥ :=
          LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet0
        exact hne_bot (LinearMap.ker_eq_bot.mpr hbij.1)
      · intro hne
        have hqpos : 0 < matrixBilinearForm (a x₀) (∇ v x₀) (∇ v x₀) := by
          have hq := hodgeMatrix_quad_pos (hf_imm x₀ (hsub hx₀)) hne
          simpa [matrixBilinearForm_apply] using hq
        have hdet_ne : LinearMap.det (fderiv ℝ Φ (p2ToComplex x₀)).toLinearMap ≠ 0 := by
          intro h0
          have := hdet_Φ
          rw [show (fderiv ℝ Φ (p2ToComplex x₀)).det = LinearMap.det (fderiv ℝ Φ (p2ToComplex x₀)).toLinearMap from rfl,
            h0, abs_zero] at this
          linarith [mul_pos (Real.exp_pos (-2 * v x₀)) hqpos]
        have hinj : Injective (fderiv ℝ Φ (p2ToComplex x₀)) := by
          intro u₁ u₂ heq
          by_contra hne_u
          have : LinearMap.ker (fderiv ℝ Φ (p2ToComplex x₀)).toLinearMap ≠ ⊥ := by
            intro hbot
            have hmem : u₁ - u₂ ∈ LinearMap.ker (fderiv ℝ Φ (p2ToComplex x₀)).toLinearMap := by
              rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact heq
            rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmem; exact hne_u hmem
          exact hdet_ne (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr this)
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hinv_x₀ : p2ToComplex.symm (p2ToComplex x₀) = x₀ := p2ToComplex.symm_apply_apply x₀
    refine ⟨hΦ_c1, ?_, ?_, ?_⟩
    · rwa [hinv_x₀]
    · rw [hinv_x₀, hdet_Φ, matrixBilinearForm_apply, dotProduct, Fin.sum_univ_two]
    · rwa [hinv_x₀]
  refine ⟨fun z hz ↦ (hpoint z hz).1.contDiffWithinAt,
    fun z hz ↦ (hpoint z hz).2.1,
    fun z hz ↦ (hpoint z hz).2.2.1,
    fun z hz ↦ (hpoint z hz).2.2.2⟩

/-- **Section 5c main theorem**: `Φ = harmonicConjExp (hodgeMatrix f) v r_mid` is `C^∞` on
`p2ToComplex '' annulusOpen ε r₀`, `J_g`-holomorphic, has exact Jacobian
`|det DΦ z| = exp(-2 v x) ⟨∇v x, a x ∇v x⟩`, is holomorphic in every smooth isothermal chart,
and is a local diffeomorphism precisely where `∇ v x ≠ 0`. -/
public theorem exists_harmonic_conjugate_exp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : P2 → E} {U : Set P2} (hU : IsOpen U)
    (hf_smooth : ContDiffOn ℝ ∞ f U)
    (hf_imm : ∀ x ∈ U, Injective (fderiv ℝ f x))
    {ε r₀ r_mid : ℝ} (hε : 0 ≤ ε) (hr_mid : r_mid ∈ Ioo ε r₀)
    (hsub : (annulusOpen ε r₀ : Set P2) ⊆ U)
    {v : P2 → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (annulusOpen ε r₀ : Set P2))
    (hdiv : ∀ x ∈ (annulusOpen ε r₀ : Set P2), varDivGrad (hodgeMatrix f) v x = 0)
    (hflux : ∀ ρ ∈ Ioo ε r₀, fluxAt (hodgeMatrix f) v ρ = 2 * Real.pi) :
    let a := hodgeMatrix f
    let Φ := harmonicConjExp a v r_mid
    let ΩC : Set ℂ := p2ToComplex '' (annulusOpen ε r₀ : Set P2)
    ContDiffOn ℝ ∞ Φ ΩC ∧
    (∀ z ∈ ΩC, ∀ u : ℂ,
      fderiv ℝ Φ z (hodgeACS f (p2ToComplex.symm z) u) = Complex.I * fderiv ℝ Φ z u) ∧
    (∀ z ∈ ΩC,
      |(fderiv ℝ Φ z).det| =
        Real.exp (-2 * v (p2ToComplex.symm z)) *
          matrixBilinearForm (a (p2ToComplex.symm z))
            (∇ v (p2ToComplex.symm z)) (∇ v (p2ToComplex.symm z))) ∧
    (∀ z ∈ ΩC, Bijective (fderiv ℝ Φ z) ↔ ∇ v (p2ToComplex.symm z) ≠ 0) ∧
    (∀ z ∈ ΩC, ‖Φ z‖ = Real.exp (-v (p2ToComplex.symm z)) ∧ Φ z ≠ 0) := by
  intro a Φ ΩC
  have ⟨hΦ_c1, hΦ_J, hΦ_det, hΦ_bij⟩ :=
    harmonicConjExp_local_props hU hf_smooth hf_imm hε hr_mid hsub hv_cd hdiv hflux
  have hΩC_open : IsOpen ΩC := p2ToComplex.toHomeomorph.isOpenMap _ (annulusOpen ε r₀).isOpen
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ ΩC := by
    intro z₀ hz₀
    obtain ⟨x₀, hx₀, rfl⟩ := hz₀
    obtain ⟨e, hx₀_e, he_sub, _, he_sm, he_inv_sm, _, he_inv_clin⟩ :=
      exists_smooth_isothermal_chart_at (annulusOpen ε r₀).isOpen
        (hf_smooth.mono hsub) (fun x hx ↦ hf_imm x (hsub hx)) hx₀
    have hcomp_diff : DifferentiableOn ℂ (Φ ∘ ⇑e.symm) e.target := by
      intro w hw
      have hz : e.symm w ∈ ΩC := he_sub (e.map_target hw)
      have hfd_Φ := (hΦ_c1.contDiffAt (hΩC_open.mem_nhds hz)).differentiableAt (by simp)
      have hfd_e := (he_inv_sm.contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      have hcomp_fd := hfd_Φ.hasFDerivAt.comp w hfd_e.hasFDerivAt
      have hclin : ∀ u : ℂ,
          ((fderiv ℝ Φ (e.symm w)).comp (fderiv ℝ (⇑e.symm) w)) (Complex.I * u) =
            Complex.I * ((fderiv ℝ Φ (e.symm w)).comp (fderiv ℝ (⇑e.symm) w)) u := fun u ↦ by
        rw [ContinuousLinearMap.comp_apply, he_inv_clin w hw u, hΦ_J (e.symm w) hz]
        rfl
      let L : ℂ →L[ℂ] ℂ :=
        { toLinearMap :=
            { toFun := ((fderiv ℝ Φ (e.symm w)).comp (fderiv ℝ (⇑e.symm) w))
              map_add' := map_add _
              map_smul' := fun c u ↦ by
                have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
                change ((fderiv ℝ Φ (e.symm w)).comp (fderiv ℝ (⇑e.symm) w)) (c * u) =
                  c * ((fderiv ℝ Φ (e.symm w)).comp (fderiv ℝ (⇑e.symm) w)) u
                conv_lhs => rw [hc, add_mul, mul_assoc]
                conv_rhs => rw [hc, add_mul, mul_assoc]
                rw [map_add]
                have hre : ((c.re : ℂ) * u) = c.re • u := (Complex.real_smul).symm
                have him : ((c.im : ℂ) * (Complex.I * u)) = c.im • (Complex.I * u) :=
                  (Complex.real_smul).symm
                rw [hre, him, map_smul, map_smul, Complex.real_smul, Complex.real_smul, hclin] }
          cont := ((fderiv ℝ Φ (e.symm w)).comp (fderiv ℝ (⇑e.symm) w)).continuous }
      have hfd_C : HasFDerivAt (Φ ∘ ⇑e.symm) L w := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        have h := hasFDerivAt_iff_isLittleO_nhds_zero.mp hcomp_fd
        exact h
      exact hfd_C.differentiableAt.differentiableWithinAt
    have hcomp_sm : ContDiffOn ℝ ∞ (Φ ∘ ⇑e.symm) e.target :=
      ((hcomp_diff.analyticOnNhd e.open_target).contDiffOn e.open_target.uniqueDiffOn).restrict_scalars ℝ
    have hΦ_at : ContDiffAt ℝ ∞ Φ (p2ToComplex x₀) := by
      have hmem : e (p2ToComplex x₀) ∈ e.target := e.map_source hx₀_e
      have h1 := (hcomp_sm.contDiffAt (e.open_target.mem_nhds hmem)).comp
        (p2ToComplex x₀) (he_sm.contDiffAt (e.open_source.mem_nhds hx₀_e))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hx₀_e] with z hz
      simp [e.left_inv hz]
    exact hΦ_at.contDiffWithinAt
  exact ⟨hΦ_smooth, hΦ_J, hΦ_det, hΦ_bij,
    fun z _ ↦ ⟨norm_harmonicConjExp a v r_mid z, harmonicConjExp_ne_zero a v r_mid z⟩⟩

/-- Uniform convergence of `harmonicConjExp a v_n r_mid → harmonicConjExp a v r_mid` on a compact
sub-annulus `p2ToComplex '' K` containing the radial segment from `r_mid` to every `‖x‖`. -/
public lemma tendstoUniformlyOn_harmonicConjExp
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ}
    {v_seq : ℕ → P2 → ℝ} {v : P2 → ℝ}
    {r_mid s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hr_mid : r_mid ∈ Icc s₁ s₂)
    (ha_cont : ∀ i j, ContinuousOn (fun x ↦ a x i j) (closedBall (0 : P2) s₂ \ ball (0 : P2) s₁))
    (hv_unif : TendstoUniformlyOn v_seq v atTop (closedBall (0 : P2) s₂ \ ball (0 : P2) s₁))
    (hgrad_unif : TendstoUniformlyOn (fun n x ↦ ∇ (v_seq n) x) (∇ v) atTop
      (closedBall (0 : P2) s₂ \ ball (0 : P2) s₁))
    (hv_cont : ContinuousOn v (closedBall (0 : P2) s₂ \ ball (0 : P2) s₁))
    (hgrad_cont : ContinuousOn (∇ v) (closedBall (0 : P2) s₂ \ ball (0 : P2) s₁))
    (hgrad_seq_cont : ∀ n, ContinuousOn (∇ (v_seq n)) (closedBall (0 : P2) s₂ \ ball (0 : P2) s₁)) :
    let K : Set P2 := closedBall (0 : P2) s₂ \ ball (0 : P2) s₁
    TendstoUniformlyOn (fun n z ↦ harmonicConjExp a (v_seq n) r_mid z)
      (harmonicConjExp a v r_mid) atTop (p2ToComplex '' K) := by
  intro K
  have hK_cpt : IsCompact K := (isCompact_closedBall (0 : P2) s₂).diff isOpen_ball
  have hmem_rad : ∀ s ∈ Icc s₁ s₂, s • p2E0 ∈ K := fun s hs ↦ by
    have hnorm : ‖s • p2E0‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (hs₁.trans_le hs.1).le,
        show ‖p2E0‖ = 1 by have : ‖p2E0‖ ^ 2 = 1 := by rw [p2_norm_sq_eq']; simp
                           nlinarith [norm_nonneg p2E0], mul_one]
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hs.2,
      by rw [Metric.mem_ball, dist_zero_right, hnorm, not_lt]; exact hs.1⟩
  have hmem_cir : ∀ r ∈ Icc s₁ s₂, ∀ τ : ℝ, r • polarDir τ ∈ K := fun r hr τ ↦ by
    have hnorm : ‖r • polarDir τ‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (hs₁.trans_le hr.1).le, polarDir_norm, mul_one]
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hr.2,
      by rw [Metric.mem_ball, dist_zero_right, hnorm, not_lt]; exact hr.1⟩
  -- Bound ‖a x‖ on compact K
  have ha_bd_ex : ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ x ∈ K, ∀ i j : Fin 2, |a x i j| ≤ Ca := by
    have hb (i j : Fin 2) := hK_cpt.exists_bound_of_continuousOn (ha_cont i j)
    choose C hC using hb
    refine ⟨max (max (max (C 0 0) (C 0 1)) (max (C 1 0) (C 1 1))) 0, le_max_right _ _, fun x hx i j ↦ ?_⟩
    have h1 := hC i j x hx
    rw [Real.norm_eq_abs] at h1
    fin_cases i <;> fin_cases j <;>
      exact h1.trans (by simp [le_max_iff])
  obtain ⟨Ca, hCa_nn, hCa⟩ := ha_bd_ex
  have hcont_mat (g : P2 → P2) (hg : ContinuousOn g K) (k : Fin 2) :
      ContinuousOn (fun y ↦ (a y *ᵥ (g y).ofLp) k) K := by
    have heq : (fun y ↦ (a y *ᵥ (g y).ofLp) k) =
        fun y ↦ a y k 0 * (g y) 0 + a y k 1 * (g y) 1 := by
      ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    exact ((ha_cont k 0).mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hg)).add
      ((ha_cont k 1).mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hg))
  -- Show θ_n → θ uniformly on K
  have hθ_unif : TendstoUniformlyOn (fun n x ↦ polarHarmonicConj a (v_seq n) r_mid x)
      (polarHarmonicConj a v r_mid) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    let C1 : ℝ := 2 * Ca * (s₂ - s₁) + 4 * Ca * s₂ * (2 * Real.pi) + 1
    have hs₁₂ : s₁ ≤ s₂ := hr_mid.1.trans hr_mid.2
    have hs₂_nn : 0 ≤ s₂ := (hs₁.trans_le hs₁₂).le
    have hC1_pos : 0 < C1 := by
      dsimp only [C1]
      have h1 : 0 ≤ 2 * Ca * (s₂ - s₁) := mul_nonneg (mul_nonneg (by norm_num) hCa_nn) (sub_nonneg.mpr hs₁₂)
      have h2 : 0 ≤ 4 * Ca * s₂ * (2 * Real.pi) := by positivity
      linarith
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hgrad_unif (η / C1) (div_pos hη hC1_pos)]
      with n hn x hx
    have hx_r : ‖x‖ ∈ Icc s₁ s₂ := by
      have hle : ‖x‖ ≤ s₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
      have hge : s₁ ≤ ‖x‖ := by
        have := hx.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; exact this
      exact ⟨hge, hle⟩
    have hgrad_bd : ∀ y ∈ K, ∀ j : Fin 2, |(∇ v y - ∇ (v_seq n) y) j| ≤ η / C1 := fun y hy j ↦ by
      have h1 : ‖∇ v y - ∇ (v_seq n) y‖ < η / C1 := by
        simpa [dist_eq_norm] using hn y hy
      have h2 : ‖(∇ v y - ∇ (v_seq n) y) j‖ ≤ ‖∇ v y - ∇ (v_seq n) y‖ :=
        PiLp.norm_apply_le (∇ v y - ∇ (v_seq n) y) j
      rw [Real.norm_eq_abs] at h2
      exact h2.trans h1.le
    have hdiff_mat : ∀ y ∈ K, ∀ k : Fin 2,
        |(a y *ᵥ (∇ v y).ofLp) k - (a y *ᵥ (∇ (v_seq n) y).ofLp) k| ≤ 2 * Ca * (η / C1) := by
      intro y hy k
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [show (a y k 0 * (∇ v y) 0 + a y k 1 * (∇ v y) 1) -
          (a y k 0 * (∇ (v_seq n) y) 0 + a y k 1 * (∇ (v_seq n) y) 1) =
        a y k 0 * (∇ v y - ∇ (v_seq n) y) 0 + a y k 1 * (∇ v y - ∇ (v_seq n) y) 1 by
          change _ = a y k 0 * ((∇ v y) 0 - (∇ (v_seq n) y) 0) + a y k 1 * ((∇ v y) 1 - (∇ (v_seq n) y) 1)
          ring]
      calc |a y k 0 * (∇ v y - ∇ (v_seq n) y) 0 + a y k 1 * (∇ v y - ∇ (v_seq n) y) 1|
          ≤ |a y k 0 * (∇ v y - ∇ (v_seq n) y) 0| + |a y k 1 * (∇ v y - ∇ (v_seq n) y) 1| := abs_add_le _ _
        _ = |a y k 0| * |(∇ v y - ∇ (v_seq n) y) 0| + |a y k 1| * |(∇ v y - ∇ (v_seq n) y) 1| := by
            simp [abs_mul]
        _ ≤ Ca * (η / C1) + Ca * (η / C1) := add_le_add
            (mul_le_mul (hCa y hy k 0) (hgrad_bd y hy 0) (abs_nonneg _) hCa_nn)
            (mul_le_mul (hCa y hy k 1) (hgrad_bd y hy 1) (abs_nonneg _) hCa_nn)
        _ = 2 * Ca * (η / C1) := by ring
    have hrad_est : |∫ s in r_mid..‖x‖,
        ((a (s • p2E0) *ᵥ (∇ v (s • p2E0)).ofLp) 1 -
         (a (s • p2E0) *ᵥ (∇ (v_seq n) (s • p2E0)).ofLp) 1)| ≤
        (2 * Ca * (η / C1)) * |‖x‖ - r_mid| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * Ca * (η / C1))
        (f := fun s ↦ (a (s • p2E0) *ᵥ (∇ v (s • p2E0)).ofLp) 1 -
          (a (s • p2E0) *ᵥ (∇ (v_seq n) (s • p2E0)).ofLp) 1)
        (a := r_mid) (b := ‖x‖) fun s hs ↦ by
          have hs' := uIcc_subset_Icc hr_mid hx_r (uIoc_subset_uIcc hs)
          rw [Real.norm_eq_abs]; exact hdiff_mat (s • p2E0) (hmem_rad s hs') 1
      rwa [Real.norm_eq_abs] at h
    have hcir_est : |∫ τ in (0 : ℝ)..(Complex.arg (p2ToComplex x)),
        ((-‖x‖ * dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp)) -
         (-‖x‖ * dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (∇ (v_seq n) (‖x‖ • polarDir τ)).ofLp)))| ≤
        (4 * Ca * s₂ * (η / C1)) * |Complex.arg (p2ToComplex x) - 0| := by
      have h_int := intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * Ca * s₂ * (η / C1))
        (a := (0 : ℝ)) (b := Complex.arg (p2ToComplex x))
        (f := fun τ ↦
          (-‖x‖ * dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp)) -
          (-‖x‖ * dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (∇ (v_seq n) (‖x‖ • polarDir τ)).ofLp)))
        fun τ _ ↦ by
        rw [Real.norm_eq_abs]
        have hy := hmem_cir ‖x‖ hx_r τ
        have hdot : |(polarDir τ) 0| ≤ 1 ∧ |(polarDir τ) 1| ≤ 1 :=
          ⟨by rw [polarDir_apply_0]; exact Real.abs_cos_le_one τ,
           by rw [polarDir_apply_1]; exact Real.abs_sin_le_one τ⟩
        have hcs : |dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp) -
            dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (∇ (v_seq n) (‖x‖ • polarDir τ)).ofLp)| ≤
            4 * Ca * (η / C1) := by
          rw [dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two,
            show ((polarDir τ) 0 * (a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp) 0 +
                (polarDir τ) 1 * (a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp) 1) -
              ((polarDir τ) 0 * (a (‖x‖ • polarDir τ) *ᵥ (∇ (v_seq n) (‖x‖ • polarDir τ)).ofLp) 0 +
                (polarDir τ) 1 * (a (‖x‖ • polarDir τ) *ᵥ (∇ (v_seq n) (‖x‖ • polarDir τ)).ofLp) 1) =
              (polarDir τ) 0 * ((a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp) 0 -
                (a (‖x‖ • polarDir τ) *ᵥ (∇ (v_seq n) (‖x‖ • polarDir τ)).ofLp) 0) +
              (polarDir τ) 1 * ((a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp) 1 -
                (a (‖x‖ • polarDir τ) *ᵥ (∇ (v_seq n) (‖x‖ • polarDir τ)).ofLp) 1) by ring]
          calc _ ≤ |(polarDir τ) 0| * |(a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp) 0 -
                      (a (‖x‖ • polarDir τ) *ᵥ (∇ (v_seq n) (‖x‖ • polarDir τ)).ofLp) 0| +
                    |(polarDir τ) 1| * |(a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp) 1 -
                      (a (‖x‖ • polarDir τ) *ᵥ (∇ (v_seq n) (‖x‖ • polarDir τ)).ofLp) 1| := by
                    have hadd := abs_add_le
                      ((polarDir τ) 0 * ((a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp) 0 -
                        (a (‖x‖ • polarDir τ) *ᵥ (∇ (v_seq n) (‖x‖ • polarDir τ)).ofLp) 0))
                      ((polarDir τ) 1 * ((a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp) 1 -
                        (a (‖x‖ • polarDir τ) *ᵥ (∇ (v_seq n) (‖x‖ • polarDir τ)).ofLp) 1))
                    rwa [abs_mul, abs_mul] at hadd
              _ ≤ 1 * (2 * Ca * (η / C1)) + 1 * (2 * Ca * (η / C1)) := add_le_add
                    (mul_le_mul hdot.1 (hdiff_mat _ hy 0) (abs_nonneg _) zero_le_one)
                    (mul_le_mul hdot.2 (hdiff_mat _ hy 1) (abs_nonneg _) zero_le_one)
              _ = 4 * Ca * (η / C1) := by ring
        rw [show (-‖x‖ * dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp)) -
            (-‖x‖ * dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (∇ (v_seq n) (‖x‖ • polarDir τ)).ofLp)) =
          -‖x‖ * (dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp) -
            dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (∇ (v_seq n) (‖x‖ • polarDir τ)).ofLp)) by ring,
          abs_mul, abs_neg, abs_of_nonneg (norm_nonneg x)]
        calc ‖x‖ * _ ≤ s₂ * (4 * Ca * (η / C1)) :=
              mul_le_mul hx_r.2 hcs (abs_nonneg _) (hs₁.le.trans (hx_r.1.trans hx_r.2))
          _ = 4 * Ca * s₂ * (η / C1) := by ring
      rwa [Real.norm_eq_abs] at h_int
    have harg_le : |Complex.arg (p2ToComplex x) - 0| ≤ 2 * Real.pi := by
      rw [sub_zero]
      exact (Complex.abs_arg_le_pi _).trans (by linarith [Real.pi_pos])
    have hlen_le : |‖x‖ - r_mid| ≤ s₂ - s₁ := by
      rw [abs_le]; constructor <;> linarith [hx_r.1, hx_r.2, hr_mid.1, hr_mid.2]
    have hsum_bd : |∫ s in r_mid..‖x‖,
        ((a (s • p2E0) *ᵥ (∇ v (s • p2E0)).ofLp) 1 -
         (a (s • p2E0) *ᵥ (∇ (v_seq n) (s • p2E0)).ofLp) 1)| +
        |∫ τ in (0 : ℝ)..(Complex.arg (p2ToComplex x)),
        ((-‖x‖ * dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (∇ v (‖x‖ • polarDir τ)).ofLp)) -
         (-‖x‖ * dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (∇ (v_seq n) (‖x‖ • polarDir τ)).ofLp)))| < η := by
      have h1 : (2 * Ca * (η / C1)) * |‖x‖ - r_mid| ≤ (2 * Ca * (s₂ - s₁)) * (η / C1) := by
        nlinarith [show 0 ≤ 2 * Ca * (η / C1) by positivity]
      have h2 : (4 * Ca * s₂ * (η / C1)) * |Complex.arg (p2ToComplex x) - 0| ≤
          (4 * Ca * s₂ * (2 * Real.pi)) * (η / C1) := by
        nlinarith [show 0 ≤ 4 * Ca * s₂ * (η / C1) by positivity]
      have hfrac : (2 * Ca * (s₂ - s₁) + 4 * Ca * s₂ * (2 * Real.pi)) * (η / C1) < η := by
        have hlt : 2 * Ca * (s₂ - s₁) + 4 * Ca * s₂ * (2 * Real.pi) < C1 := by dsimp [C1]; linarith
        calc _ < C1 * (η / C1) := mul_lt_mul_of_pos_right hlt (div_pos hη hC1_pos)
          _ = η := by field_simp [hC1_pos.ne']
      linarith
    have hrad_int (g : P2 → P2) (hg : ContinuousOn g K) :
        IntervalIntegrable (fun s : ℝ ↦ (a (s • p2E0) *ᵥ (g (s • p2E0)).ofLp) 1) volume r_mid ‖x‖ :=
      ((hcont_mat g hg 1).comp (continuous_id.smul continuous_const).continuousOn
        fun s hs ↦ hmem_rad s (uIcc_subset_Icc hr_mid hx_r hs)).intervalIntegrable
    have hcir_int (g : P2 → P2) (hg : ContinuousOn g K) :
        IntervalIntegrable (fun τ : ℝ ↦
          -‖x‖ * dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (g (‖x‖ • polarDir τ)).ofLp))
          volume 0 (Complex.arg (p2ToComplex x)) := by
      have hc : Continuous (fun τ : ℝ ↦
          -‖x‖ * dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (g (‖x‖ • polarDir τ)).ofLp)) := by
        have heq : (fun τ : ℝ ↦ -‖x‖ * dotProduct (polarDir τ).ofLp (a (‖x‖ • polarDir τ) *ᵥ (g (‖x‖ • polarDir τ)).ofLp)) =
            fun τ ↦ -‖x‖ * ((polarDir τ) 0 * (a (‖x‖ • polarDir τ) *ᵥ (g (‖x‖ • polarDir τ)).ofLp) 0 +
              (polarDir τ) 1 * (a (‖x‖ • polarDir τ) *ᵥ (g (‖x‖ • polarDir τ)).ofLp) 1) := by
          ext τ; simp [dotProduct, Fin.sum_univ_two]
        rw [heq]
        have hpos : Continuous (fun τ : ℝ ↦ ‖x‖ • polarDir τ) :=
          (continuous_const (y := ‖x‖)).smul contDiff_polarDir.continuous
        have hm (k : Fin 2) : Continuous (fun τ : ℝ ↦ (a (‖x‖ • polarDir τ) *ᵥ (g (‖x‖ • polarDir τ)).ofLp) k) :=
          (continuousOn_univ.mp ((hcont_mat g hg k).comp hpos.continuousOn fun τ _ ↦ hmem_cir ‖x‖ hx_r τ))
        exact continuous_const.mul
          ((((EuclideanSpace.proj (0 : Fin 2)).continuous.comp contDiff_polarDir.continuous).mul (hm 0)).add
           (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp contDiff_polarDir.continuous).mul (hm 1)))
      exact hc.intervalIntegrable 0 (Complex.arg (p2ToComplex x))
    have hrad_sub := (intervalIntegral.integral_sub (hrad_int _ hgrad_cont) (hrad_int _ (hgrad_seq_cont n))).symm
    have hcir_sub := (intervalIntegral.integral_sub (hcir_int _ hgrad_cont) (hcir_int _ (hgrad_seq_cont n))).symm
    rw [Real.dist_eq, polarHarmonicConj, polarHarmonicConj]
    have hrearr : ∀ A B C D : ℝ, (A + B) - (C + D) = (A - C) + (B - D) := fun _ _ _ _ ↦ by ring
    rw [hrearr, hrad_sub, hcir_sub]
    exact (abs_add_le _ _).trans_lt hsum_bd
  -- Combine uniform convergence of v_seq and polarHarmonicConj via uniform continuity of exp
  obtain ⟨Mv, hMv⟩ := hK_cpt.exists_bound_of_continuousOn hv_cont
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  let L : ℝ := Real.exp (max Mv 0 + 1)
  have hL_pos : 0 < L := Real.exp_pos _
  let δ : ℝ := min 1 (η / (2 * L))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hη (by linarith))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv_unif (δ / 2) (half_pos hδ_pos),
    Metric.tendstoUniformlyOn_iff.mp hθ_unif (δ / 2) (half_pos hδ_pos)] with n hv_n hθ_n z hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hv_d : |v x - v_seq n x| < δ / 2 := by simpa [Real.dist_eq] using hv_n x hx
  have hθ_d : |polarHarmonicConj a v r_mid x - polarHarmonicConj a (v_seq n) r_mid x| < δ / 2 := by
    simpa [Real.dist_eq] using hθ_n x hx
  let w₁ : ℂ := (-v x : ℂ) + (polarHarmonicConj a v r_mid x : ℂ) * Complex.I
  let w₂ : ℂ := (-v_seq n x : ℂ) + (polarHarmonicConj a (v_seq n) r_mid x : ℂ) * Complex.I
  have hwd : ‖w₁ - w₂‖ < δ := by
    have hre : |(w₁ - w₂).re| < δ / 2 := by
      have : (w₁ - w₂).re = -(v x - v_seq n x) := by simp [w₁, w₂]; ring
      rwa [this, abs_neg]
    have him : |(w₁ - w₂).im| < δ / 2 := by simpa [w₁, w₂] using hθ_d
    exact (Complex.norm_le_abs_re_add_abs_im (w₁ - w₂)).trans_lt (by linarith)
  have hexp_lip : ∀ t ∈ Icc (0 : ℝ) 1, ‖Complex.exp (w₁ + (t : ℂ) * (w₂ - w₁))‖ ≤ L := by
    intro t ht
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre_w1 : |w₁.re| ≤ max Mv 0 := by
      have h1 : |v x| ≤ Mv := by simpa [Real.norm_eq_abs] using hMv x hx
      simpa [w₁] using h1.trans (le_max_left Mv 0)
    have hre_d : |(w₂ - w₁).re| < 1 := by
      have : |(w₂ - w₁).re| ≤ ‖w₂ - w₁‖ := Complex.abs_re_le_norm _
      rw [norm_sub_rev] at this
      exact this.trans_lt (hwd.trans_le (min_le_left _ _))
    have ht_le : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    have hre_eq : (w₁ + (t : ℂ) * (w₂ - w₁)).re = w₁.re + t * (w₂ - w₁).re := by simp
    rw [hre_eq]
    calc w₁.re + t * (w₂ - w₁).re ≤ |w₁.re| + |t * (w₂ - w₁).re| :=
          add_le_add (le_abs_self _) (le_abs_self _)
      _ = |w₁.re| + |t| * |(w₂ - w₁).re| := by rw [abs_mul]
      _ ≤ max Mv 0 + 1 * 1 := add_le_add hre_w1 (mul_le_mul ht_le hre_d.le (abs_nonneg _) zero_le_one)
      _ = max Mv 0 + 1 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ Complex.exp (w₁ + (t : ℂ) * (w₂ - w₁)))
    (f' := fun t : ℝ ↦ Complex.exp (w₁ + (t : ℂ) * (w₂ - w₁)) * (w₂ - w₁))
    (s := Icc (0 : ℝ) 1) (C := L * ‖w₂ - w₁‖)
    (fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ w₁ + (s : ℂ) * (w₂ - w₁)) (w₂ - w₁) t := by
        simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const (w₂ - w₁)).const_add w₁
      exact ((Complex.hasDerivAt_exp _).comp t hlin).hasDerivWithinAt)
    (fun t ht ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hexp_lip t ht) (norm_nonneg _))
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero,
    sub_zero, norm_one, mul_one] at hmvt
  rw [Complex.dist_eq, harmonicConjExp, harmonicConjExp, p2ToComplex.symm_apply_apply]
  calc ‖Complex.exp w₁ - Complex.exp w₂‖
      = ‖Complex.exp w₂ - Complex.exp w₁‖ := norm_sub_rev _ _
    _ ≤ L * ‖w₂ - w₁‖ := hmvt
    _ = L * ‖w₁ - w₂‖ := by rw [norm_sub_rev]
    _ < L * δ := mul_lt_mul_of_pos_left hwd hL_pos
    _ ≤ L * (η / (2 * L)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
    _ = η / 2 := by field_simp [hL_pos.ne']
    _ < η := half_lt_self hη

end HarmonicConjugate

/-! ## Section 5d: Finite-annulus bijectivity, capacity inner bound, and limit uniformization -/

section Uniformization

/-- Smooth radial bump `ρ ≥ 0` supported in `[s₁, s₃] ⊆ (a_r, b_r)` with `∫_{a_r}^{b_r} ρ(r) r dr = 1`,
together with its cumulative weight `ψ(t) = ∫₀^t ρ(e^{-s}) e^{-2s} ds`. -/
private lemma exists_annular_bump_weight {M : ℝ} (hM : 0 < M) :
    let a_r := Real.exp (-M)
    let s₁ := (3 * a_r + 1) / 4
    let s₃ := (a_r + 3) / 4
    ∃ (ρ ψ : ℝ → ℝ),
      ContDiff ℝ ∞ ρ ∧
      (∀ r, 0 ≤ ρ r) ∧
      (∀ r, r ≤ s₁ ∨ s₃ ≤ r → ρ r = 0) ∧
      (∫ r in a_r..1, ρ r * r = 1) ∧
      ContDiff ℝ ∞ ψ ∧
      (∀ t, HasDerivAt ψ (ρ (Real.exp (-t)) * Real.exp (-2 * t)) t) ∧
      (∀ t, t ≤ -Real.log s₃ → ψ t = 0) ∧
      (∀ t, -Real.log s₁ ≤ t → ψ t = 1) := by
  intro a_r s₁ s₃
  have ha_pos : 0 < a_r := Real.exp_pos _
  have ha_lt1 : a_r < 1 := by simpa [a_r] using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hM)
  let s₂ := (a_r + 1) / 2
  have hs₁_gt : a_r < s₁ := by dsimp [s₁]; linarith
  have hs₁₂ : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
  have hs₂₃ : s₂ < s₃ := by dsimp [s₂, s₃]; linarith
  have hs₃_lt : s₃ < 1 := by dsimp [s₃]; linarith
  let ρ₀ : ℝ → ℝ := fun r ↦
    Real.smoothTransition ((r - s₁) / (s₂ - s₁)) *
      Real.smoothTransition ((s₃ - r) / (s₃ - s₂))
  have hρ₀_cd : ContDiff ℝ ∞ ρ₀ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hρ₀_nn : ∀ r, 0 ≤ ρ₀ r := fun r ↦
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hρ₀_zero : ∀ r, r ≤ s₁ ∨ s₃ ≤ r → ρ₀ r = 0 := fun r hr ↦ by
    rcases hr with hle | hge
    · have : (r - s₁) / (s₂ - s₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      simp [ρ₀, Real.smoothTransition.zero_of_nonpos this]
    · have : (s₃ - r) / (s₃ - s₂) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      simp [ρ₀, Real.smoothTransition.zero_of_nonpos this]
  have hρ₀_mid : ρ₀ s₂ = 1 := by
    have h1 : (s₂ - s₁) / (s₂ - s₁) = 1 := div_self (by linarith)
    have h2 : (s₃ - s₂) / (s₃ - s₂) = 1 := div_self (by linarith)
    simp [ρ₀, h1, h2, Real.smoothTransition.one_of_one_le le_rfl]
  let I : ℝ := ∫ r in a_r..1, ρ₀ r * r
  have hI_pos : 0 < I := by
    dsimp only [I]
    refine intervalIntegral.integral_pos ha_lt1
      ((hρ₀_cd.continuous.mul continuous_id).continuousOn) ?_ ?_
    · intro r hr
      exact mul_nonneg (hρ₀_nn r) (by linarith [hr.1])
    · refine ⟨s₂, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hρ₀_mid, one_mul]; linarith
  let ρ : ℝ → ℝ := fun r ↦ I⁻¹ * ρ₀ r
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_const.mul hρ₀_cd
  have hρ_nn : ∀ r, 0 ≤ ρ r := fun r ↦ mul_nonneg (inv_nonneg.mpr hI_pos.le) (hρ₀_nn r)
  have hρ_zero : ∀ r, r ≤ s₁ ∨ s₃ ≤ r → ρ r = 0 := fun r hr ↦ by simp [ρ, hρ₀_zero r hr]
  have hρ_int : ∫ r in a_r..1, ρ r * r = 1 := by
    have heq : (fun r ↦ ρ r * r) = fun r ↦ I⁻¹ * (ρ₀ r * r) := by ext r; dsimp [ρ]; ring
    rw [heq, intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ hI_pos.ne'
  let g : ℝ → ℝ := fun s ↦ ρ (Real.exp (-s)) * Real.exp (-2 * s)
  have hg_cd : ContDiff ℝ ∞ g :=
    (hρ_cd.comp (Real.contDiff_exp.comp contDiff_neg)).mul
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  let ψ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hψ_d : ∀ t, HasDerivAt ψ (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      (hg_cd.continuous.intervalIntegrable 0 t)
      (hg_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
      hg_cd.continuous.continuousAt
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    have hfd : deriv ψ = g := funext fun s ↦ (hψ_d s).deriv
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun s ↦ (hψ_d s).differentiableAt, by rw [hfd]; exact hg_cd⟩
  have hψ_zero : ∀ t, t ≤ -Real.log s₃ → ψ t = 0 := by
    intro t ht
    have h0_le : 0 ≤ -Real.log s₃ := by
      have : Real.log s₃ < 0 := Real.log_neg (by linarith) hs₃_lt; linarith
    dsimp only [ψ]
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (Filter.Eventually.of_forall fun s hs ↦ ?_),
      intervalIntegral.integral_zero]
    have hs_le : s ≤ -Real.log s₃ := by
      rcases le_total 0 t with h | h
      · rw [uIoc_of_le h] at hs; exact hs.2.trans ht
      · rw [uIoc_of_ge h] at hs; exact hs.2.trans h0_le
    have hexp_ge : s₃ ≤ Real.exp (-s) := by
      calc s₃ = Real.exp (Real.log s₃) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
    simp [g, hρ_zero _ (Or.inr hexp_ge)]
  have hψ_M : ψ M = 1 := by
    dsimp only [ψ, g]
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (f := fun s : ℝ ↦ Real.exp (-s))
      (f' := fun s : ℝ ↦ -Real.exp (-s))
      (g := fun r : ℝ ↦ ρ r * r)
      (a := 0) (b := M)
      (fun s _ ↦ by
        have h := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        simpa [Function.comp_def] using h)
      ((Real.continuous_exp.comp continuous_neg).neg.continuousOn)
      (hρ_cd.continuous.mul continuous_id)
    have hsimp : (fun s : ℝ ↦ ((fun r : ℝ ↦ ρ r * r) ∘ fun s : ℝ ↦ Real.exp (-s)) s * -Real.exp (-s)) =
        fun s ↦ -(ρ (Real.exp (-s)) * Real.exp (-2 * s)) := by
      ext s
      simp only [Function.comp_apply]
      have he : Real.exp (-s) * Real.exp (-s) = Real.exp (-2 * s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_neg, mul_assoc, he]
    have hsub' : ∫ s in (0 : ℝ)..M, -(ρ (Real.exp (-s)) * Real.exp (-2 * s)) =
        ∫ r in (1 : ℝ)..a_r, ρ r * r := by
      rw [← hsimp]
      simpa [a_r, neg_zero, Real.exp_zero] using hsub
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm a_r 1] at hsub'
    linarith [hρ_int]
  have hψ_one : ∀ t, -Real.log s₁ ≤ t → ψ t = 1 := by
    intro t ht
    have hM_ge : -Real.log s₁ ≤ M := by
      have : -M ≤ Real.log s₁ := by
        rw [← Real.exp_le_exp, Real.exp_log (by linarith)]; exact hs₁_gt.le
      linarith
    rw [show ψ t = ψ M + ∫ s in M..t, g s by
      dsimp only [ψ]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg_cd.continuous.intervalIntegrable 0 M)
        (hg_cd.continuous.intervalIntegrable M t)).symm, hψ_M]
    have hz : ∫ s in M..t, g s = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (Filter.Eventually.of_forall fun s hs ↦ ?_),
        intervalIntegral.integral_zero]
      have hs_ge : -Real.log s₁ ≤ s := by
        rcases le_total M t with h | h
        · rw [uIoc_of_le h] at hs; exact hM_ge.trans hs.1.le
        · rw [uIoc_of_ge h] at hs; exact ht.trans hs.1.le
      have hexp_le : Real.exp (-s) ≤ s₁ := by
        calc Real.exp (-s) ≤ Real.exp (Real.log s₁) := Real.exp_le_exp.mpr (by linarith)
          _ = s₁ := Real.exp_log (by linarith)
      simp [g, hρ_zero _ (Or.inl hexp_le)]
    rw [hz, add_zero]
  exact ⟨ρ, ψ, hρ_cd, hρ_nn, hρ_zero, hρ_int, hψ_cd, hψ_d, hψ_zero, hψ_one⟩

/-- Integration by parts for a `C¹` function `φ` supported in a compact subset of `annulusOpen ε r₀`
against a classical `a`-harmonic function `v`: `∫_{A(ε, r₀)} ⟨∇φ, a ∇v⟩ = 0`. -/
private lemma setIntegral_bilin_eq_zero_of_compact_support
    {ε r₀ r₁ r₂ : ℝ} (hε : 0 ≤ ε) (hr₁ : ε < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < r₀)
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {v φ : P2 → ℝ}
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) (annulusOpen ε r₀ : Set P2))
    (hv_cd : ContDiffOn ℝ 2 v (annulusOpen ε r₀ : Set P2))
    (hdiv : ∀ x ∈ (annulusOpen ε r₀ : Set P2), varDivGrad a v x = 0)
    (hφ_cd : ContDiffOn ℝ 1 φ (annulusOpen ε r₀ : Set P2))
    (hφ_zero : ∀ x ∈ (annulusOpen ε r₀ : Set P2), ‖x‖ ≤ r₁ ∨ r₂ ≤ ‖x‖ → φ x = 0) :
    ∫ x in (annulusOpen ε r₀ : Set P2), matrixBilinearForm (a x) (∇ φ x) (∇ v x) = 0 := by
  classical
  let Ω : Set P2 := annulusOpen ε r₀
  -- Extend F_k = φ * (a ∇v)_k by 0 outside Ω; it is C¹ everywhere on P2 and vanishes outside ball 0 r₂.
  let F : Fin 2 → P2 → ℝ := fun k x ↦
    if x ∈ Ω then φ x * (a x *ᵥ (∇ v x).ofLp) k else 0
  have hF_supp : ∀ k x, r₂ ≤ ‖x‖ → F k x = 0 := fun k x hx ↦ by
    dsimp [F]; split_ifs with h
    · rw [hφ_zero x h (Or.inr hx), zero_mul]
    · rfl
  have hF_supp_in : ∀ k x, ‖x‖ ≤ r₁ → F k x = 0 := fun k x hx ↦ by
    dsimp [F]; split_ifs with h
    · rw [hφ_zero x h (Or.inl hx), zero_mul]
    · rfl
  have hF_cd : ∀ k, ContDiff ℝ 1 (F k) := by
    intro k
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxΩ : x ∈ Ω
    · have h1 : ContDiffOn ℝ 1 (fun y ↦ φ y * (a y *ᵥ (∇ v y).ofLp) k) Ω := by
        have heq : (fun y ↦ φ y * (a y *ᵥ (∇ v y).ofLp) k) =
            fun y ↦ φ y * (a y k 0 * fderiv ℝ v y p2E0 + a y k 1 * fderiv ℝ v y p2E1) := by
          ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            p2_gradient_apply_0', p2_gradient_apply_1']
        rw [heq]
        have hfd := hv_cd.fderiv_of_isOpen (annulusOpen ε r₀).isOpen (m := (1 : ℕ∞ω)) (by norm_num)
        exact hφ_cd.mul
          (((ha_cd k 0).mul ((ContinuousLinearMap.apply ℝ ℝ p2E0).contDiff.comp_contDiffOn hfd)).add
           ((ha_cd k 1).mul ((ContinuousLinearMap.apply ℝ ℝ p2E1).contDiff.comp_contDiffOn hfd)))
      exact (h1.contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds hxΩ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((annulusOpen ε r₀).isOpen.mem_nhds hxΩ) fun y hy ↦ by
          change (if y ∈ Ω then φ y * (a y *ᵥ (∇ v y).ofLp) k else 0) = _
          rw [ite_eq_left hy])
    · have hmem : ‖x‖ ≤ ε ∨ r₀ ≤ ‖x‖ := by
        by_contra h; push Not at h; exact hxΩ (p2_mem_annulusOpen.mpr h)
      have hev : ∀ᶠ y in 𝓝 x, F k y = 0 := by
        rcases hmem with hle | hge
        · filter_upwards [isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith : x ∈ ball (0 : P2) r₁)]
            with y hy
          exact hF_supp_in k y (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le)
        · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (by
            simp [Metric.mem_closedBall, dist_zero_right]; linarith : x ∉ closedBall (0 : P2) r₂)]
            with y hy
          simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
          exact hF_supp k y hy.le
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hdiv_F : ∀ x : P2,
      fderiv ℝ (F 0) x p2E0 + fderiv ℝ (F 1) x p2E1 =
        Ω.indicator (fun y ↦ matrixBilinearForm (a y) (∇ φ y) (∇ v y)) x := by
    intro x
    by_cases hxΩ : x ∈ Ω
    · rw [indicator_of_mem hxΩ]
      have hcomp (k : Fin 2) :
          fderiv ℝ (F k) x (EuclideanSpace.single k 1) =
            fderiv ℝ φ x (EuclideanSpace.single k 1) * (a x *ᵥ (∇ v x).ofLp) k +
            φ x * fderiv ℝ (fun y ↦ (a y *ᵥ (∇ v y).ofLp) k) x (EuclideanSpace.single k 1) := by
        have heq : F k =ᶠ[𝓝 x] fun y ↦ φ y * (a y *ᵥ (∇ v y).ofLp) k :=
          Filter.eventually_of_mem ((annulusOpen ε r₀).isOpen.mem_nhds hxΩ) fun y hy ↦ by
            change (if y ∈ Ω then φ y * (a y *ᵥ (∇ v y).ofLp) k else 0) = _
            rw [ite_eq_left hy]
        rw [heq.fderiv_eq]
        have hφd := (hφ_cd.contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds hxΩ)).differentiableAt (by norm_num)
        have hmd : DifferentiableAt ℝ (fun y ↦ (a y *ᵥ (∇ v y).ofLp) k) x := by
          have h1 : (fun y ↦ (a y *ᵥ (∇ v y).ofLp) k) =
              fun y ↦ a y k 0 * fderiv ℝ v y p2E0 + a y k 1 * fderiv ℝ v y p2E1 := by
            ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              p2_gradient_apply_0', p2_gradient_apply_1']
          rw [h1]
          have hfd := ((hv_cd.contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds hxΩ)).fderiv_right
            (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt (by norm_num)
          exact ((((ha_cd k 0).contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds hxΩ)).differentiableAt (by norm_num)).mul
            ((ContinuousLinearMap.apply ℝ ℝ p2E0).differentiableAt.comp x hfd)).add
            ((((ha_cd k 1).contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds hxΩ)).differentiableAt (by norm_num)).mul
            ((ContinuousLinearMap.apply ℝ ℝ p2E1).differentiableAt.comp x hfd))
        rw [fderiv_fun_mul hφd hmd]
        simp [smul_eq_mul]; ring
      change fderiv ℝ (F 0) x (EuclideanSpace.single 0 1) + fderiv ℝ (F 1) x (EuclideanSpace.single 1 1) = _
      rw [hcomp 0, hcomp 1]
      have hdv : φ x * (fderiv ℝ (fun y ↦ (a y *ᵥ (∇ v y).ofLp) 0) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun y ↦ (a y *ᵥ (∇ v y).ofLp) 1) x (EuclideanSpace.single 1 1)) = 0 := by
        change φ x * varDivGrad a v x = 0
        rw [hdiv x hxΩ, mul_zero]
      rw [matrixBilinearForm_apply, dotProduct, Fin.sum_univ_two,
        p2_gradient_apply_0' φ x, p2_gradient_apply_1' φ x]
      change _ = fderiv ℝ φ x (EuclideanSpace.single 0 1) * (a x *ᵥ (∇ v x).ofLp) 0 +
        fderiv ℝ φ x (EuclideanSpace.single 1 1) * (a x *ᵥ (∇ v x).ofLp) 1
      linarith
    · rw [indicator_of_notMem hxΩ]
      have hmem : ‖x‖ ≤ ε ∨ r₀ ≤ ‖x‖ := by
        by_contra h; push Not at h; exact hxΩ (p2_mem_annulusOpen.mpr h)
      have h0 (k : Fin 2) : fderiv ℝ (F k) x = 0 := by
        have hev : F k =ᶠ[𝓝 x] fun _ ↦ 0 := by
          rcases hmem with hle | hge
          · filter_upwards [isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith : x ∈ ball (0 : P2) r₁)]
              with y hy
            exact hF_supp_in k y (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le)
          · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (by
              simp [Metric.mem_closedBall, dist_zero_right]; linarith : x ∉ closedBall (0 : P2) r₂)]
              with y hy
            simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
            exact hF_supp k y hy.le
        rw [hev.fderiv_eq, fderiv_const_apply]
      rw [h0 0, h0 1]; simp
  -- Integrate ∂₀ F₀ + ∂₁ F₁ over [-r₀, r₀]² via Fubini + 1D FTC
  let R : ℝ := r₀
  have hR_pos : 0 < R := by linarith [hε, hr₁, hr₁₂, hr₂]
  let Q : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  let e : ℝ × ℝ ≃ᵐ P2 :=
    (Complex.measurableEquivRealProd.symm).trans p2ToComplex.symm.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    p2ToComplex.symm.measurePreserving.comp Complex.volume_preserving_equiv_real_prod.symm
  have he_apply : ∀ p : ℝ × ℝ, e p = p.1 • p2E0 + p.2 • p2E1 := fun ⟨x, y⟩ ↦ by
    apply p2ToComplex.injective
    apply Complex.ext <;> simp [e, Complex.measurableEquivRealProd]
  have hstep : ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (∇ v x) =
      ∫ p in Q, (fderiv ℝ (F 0) (e p) p2E0 + fderiv ℝ (F 1) (e p) p2E1) := by
    let divF : P2 → ℝ := fun x ↦ fderiv ℝ (F 0) x p2E0 + fderiv ℝ (F 1) x p2E1
    rw [← integral_indicator (annulusOpen ε r₀).isOpen.measurableSet]
    have hind_eq : Ω.indicator (fun y ↦ matrixBilinearForm (a y) (∇ φ y) (∇ v y)) = divF :=
      funext fun x ↦ (hdiv_F x).symm
    rw [hind_eq, ← hmp.integral_comp e.measurableEmbedding divF]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ⟨x, y⟩ hp ↦ ?_
    have h0 (k : Fin 2) : fderiv ℝ (F k) (e (x, y)) = 0 := by
      have hev : F k =ᶠ[𝓝 (e (x, y))] fun _ ↦ 0 := by
        have hr_gt : r₂ < ‖e (x, y)‖ := by
          have hsq : ‖e (x, y)‖ ^ 2 = x ^ 2 + y ^ 2 := by rw [p2_norm_sq_eq', he_apply]; simp
          have hgt : R < |x| ∨ R < |y| := by
            by_contra h; push Not at h; exact hp ⟨abs_le.mp h.1, abs_le.mp h.2⟩
          rcases hgt with hx | hy
          · nlinarith [sq_abs x, sq_nonneg y, norm_nonneg (e (x, y))]
          · nlinarith [sq_abs y, sq_nonneg x, norm_nonneg (e (x, y))]
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
          (by simp [hr_gt] : e (x, y) ∉ closedBall (0 : P2) r₂)] with z hz
        simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
        exact hF_supp k z hz.le
      rw [hev.fderiv_eq, fderiv_const_apply]
    show fderiv ℝ (F 0) (e (x, y)) p2E0 + fderiv ℝ (F 1) (e (x, y)) p2E1 = 0
    rw [h0 0, h0 1]; simp
  rw [hstep]
  have hd_cont (k : Fin 2) : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (F k) (e p) (EuclideanSpace.single k 1)) := by
    have he_c : Continuous (⇑e) := by
      have : (⇑e) = fun p : ℝ × ℝ ↦ p.1 • p2E0 + p.2 • p2E1 := funext he_apply
      rw [this]; exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp
      (((hF_cd k).continuous_fderiv (by norm_num)).comp he_c)
  have hd_int (k : Fin 2) : IntegrableOn (fun p : ℝ × ℝ ↦ fderiv ℝ (F k) (e p) (EuclideanSpace.single k 1)) Q (volume.prod volume) :=
    (hd_cont k).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint0 : ∫ p in Q, fderiv ℝ (F 0) (e p) p2E0 = 0 := by
    have hmeas_prod : (volume : Measure (ℝ × ℝ)).restrict Q =
        (volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-R) R)) := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
      exact (Measure.prod_restrict (Icc (-R) R) (Icc (-R) R)).symm
    have hi0 : Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ (F 0) (e p) p2E0)
        ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-R) R))) := by
      have h := hd_int 0
      change Integrable _ ((volume.prod volume).restrict Q) at h
      rwa [← Measure.prod_restrict] at h
    rw [hmeas_prod, MeasureTheory.integral_prod_symm _ hi0]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hder : ∀ x ∈ uIcc (-R) R, HasDerivAt (fun s : ℝ ↦ F 0 (e (s, y))) (fderiv ℝ (F 0) (e (x, y)) p2E0) x := by
      intro x _
      have hline : HasDerivAt (fun s : ℝ ↦ e (s, y)) p2E0 x := by
        simpa [he_apply] using ((hasDerivAt_id x).smul_const p2E0).add_const (y • p2E1)
      exact ((hF_cd 0).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x hline
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (((hd_cont 0).comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-R) R)]
    have hb1 : r₂ ≤ ‖e (R, y)‖ := by
      have : ‖e (R, y)‖ ^ 2 = R ^ 2 + y ^ 2 := by rw [p2_norm_sq_eq', he_apply]; simp
      nlinarith [sq_nonneg y, norm_nonneg (e (R, y))]
    have hb2 : r₂ ≤ ‖e (-R, y)‖ := by
      have : ‖e (-R, y)‖ ^ 2 = (-R) ^ 2 + y ^ 2 := by rw [p2_norm_sq_eq', he_apply]; simp
      nlinarith [sq_nonneg y, norm_nonneg (e (-R, y))]
    rw [hF_supp 0 _ hb1, hF_supp 0 _ hb2, sub_self]
  have hint1 : ∫ p in Q, fderiv ℝ (F 1) (e p) p2E1 = 0 := by
    have hmeas_prod : (volume : Measure (ℝ × ℝ)).restrict Q =
        (volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-R) R)) := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
      exact (Measure.prod_restrict (Icc (-R) R) (Icc (-R) R)).symm
    have hi1 : Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ (F 1) (e p) p2E1)
        ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-R) R))) := by
      have h := hd_int 1
      change Integrable _ ((volume.prod volume).restrict Q) at h
      rwa [← Measure.prod_restrict] at h
    rw [hmeas_prod, MeasureTheory.integral_prod _ hi1]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hder : ∀ y ∈ uIcc (-R) R, HasDerivAt (fun s : ℝ ↦ F 1 (e (x, s))) (fderiv ℝ (F 1) (e (x, y)) p2E1) y := by
      intro y _
      have hline : HasDerivAt (fun s : ℝ ↦ e (x, s)) p2E1 y := by
        simpa [he_apply] using ((hasDerivAt_id y).smul_const p2E1).const_add (x • p2E0)
      exact ((hF_cd 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y hline
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (((hd_cont 1).comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-R) R)]
    have hb1 : r₂ ≤ ‖e (x, R)‖ := by
      have : ‖e (x, R)‖ ^ 2 = x ^ 2 + R ^ 2 := by rw [p2_norm_sq_eq', he_apply]; simp
      nlinarith [sq_nonneg x, norm_nonneg (e (x, R))]
    have hb2 : r₂ ≤ ‖e (x, -R)‖ := by
      have : ‖e (x, -R)‖ ^ 2 = x ^ 2 + (-R) ^ 2 := by rw [p2_norm_sq_eq', he_apply]; simp
      nlinarith [sq_nonneg x, norm_nonneg (e (x, -R))]
    rw [hF_supp 1 _ hb1, hF_supp 1 _ hb2, sub_self]
  change ∫ p in Q, (fderiv ℝ (F 0) (e p) (EuclideanSpace.single 0 1) +
    fderiv ℝ (F 1) (e p) (EuclideanSpace.single 1 1)) ∂(volume.prod volume) = 0
  rw [integral_add (hd_int 0) (hd_int 1)]
  exact (congrArg₂ (· + ·) hint0 hint1).trans (add_zero 0)

/-- Elementary 1D Cauchy–Schwarz on `[a, b]`: `(∫_a^b h)² ≤ (b - a) * ∫_a^b h²`. -/
private lemma sq_intervalIntegral_le_mul_intervalIntegral_sq {a b : ℝ} (hab : a ≤ b)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc a b)) :
    (∫ x in a..b, h x) ^ 2 ≤ (b - a) * ∫ x in a..b, (h x) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hpos : 0 < b - a := sub_pos.mpr hlt
  let m : ℝ := (∫ x in a..b, h x) / (b - a)
  have hint1 : IntervalIntegrable h volume a b := (hh.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x ↦ (h x) ^ 2) volume a b :=
    ((hh.pow 2).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hnn : 0 ≤ ∫ x in a..b, (h x - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
  have hexp : ∫ x in a..b, (h x - m) ^ 2 =
      (∫ x in a..b, (h x) ^ 2) - 2 * m * (∫ x in a..b, h x) + m ^ 2 * (b - a) := by
    have h1 : (fun x ↦ (h x - m) ^ 2) = fun x ↦ (h x) ^ 2 - (2 * m) * h x + m ^ 2 := by
      ext x; ring
    rw [h1,
      intervalIntegral.integral_add (hint2.sub (hint1.const_mul (2 * m))) intervalIntegrable_const,
      intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * m)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hexp] at hnn
  have hm_eq : m * (b - a) = ∫ x in a..b, h x := div_mul_cancel₀ _ hpos.ne'
  nlinarith

/-- **Vertical-segment capacity bound**: if a compact connected set `S ⊆ ball 0 1` contains `0` and
`r_star ∈ (0, 1)`, `U ⊆ ball 0 1` is open and disjoint from `S` with `S ∪ U = ball 0 1`, and
`u ∈ C¹(U)` satisfies `u → 1` on `frontier U ∩ ball 0 1` and `u → 0` on `sphere 0 1`, then
`r_star ≤ 2 * ∫⁻_{U} ‖fderiv ℝ u w‖²`. -/
private lemma r_star_le_two_mul_dirichlet_energy
    {r_star : ℝ} (hr_pos : 0 < r_star) (hr_lt : r_star < 1)
    {S U : Set ℂ}
    (hS_cpt : IsCompact S) (hS_conn : IsConnected S) (hS_sub : S ⊆ ball (0 : ℂ) 1)
    (h0_S : (0 : ℂ) ∈ S) (hr_S : (r_star : ℂ) ∈ S)
    (hU_open : IsOpen U) (hdisj : Disjoint S U) (hcover : S ∪ U = ball (0 : ℂ) 1)
    {u : ℂ → ℝ} (hu_c1 : ContDiffOn ℝ 1 u U)
    (hu_in : ∀ w ∈ frontier U, w ∈ ball (0 : ℂ) 1 → Tendsto u (𝓝[U] w) (𝓝 1))
    (hu_out : ∀ w ∈ Metric.sphere (0 : ℂ) 1, Tendsto u (𝓝[U] w) (𝓝 0)) :
    ENNReal.ofReal r_star ≤ 2 * ∫⁻ w in U, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) := by
  let g : ℂ → ℝ≥0∞ := U.indicator fun w ↦ ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2)
  have hslice : ∀ t ∈ Ioo (0 : ℝ) r_star,
      (1 : ℝ≥0∞) ≤ 2 * ∫⁻ y : ℝ, g ((t : ℂ) + (y : ℂ) * Complex.I) := by
    intro t ht
    -- Connectedness of S guarantees the vertical line Re w = t meets S
    have hre_conn : IsPreconnected (Complex.re '' S) :=
      hS_conn.isPreconnected.image Complex.re Complex.continuous_re.continuousOn
    have h0_re : (0 : ℝ) ∈ Complex.re '' S := ⟨0, h0_S, by simp⟩
    have hr_re : r_star ∈ Complex.re '' S := ⟨(r_star : ℂ), hr_S, by simp⟩
    obtain ⟨w_ex, hw_ex_S, hw_ex_re⟩ := hre_conn.Icc_subset h0_re hr_re ⟨ht.1.le, ht.2.le⟩
    let Y : Set ℝ := {y : ℝ | (t : ℂ) + (y : ℂ) * Complex.I ∈ S}
    have hY_ne : Y.Nonempty := ⟨w_ex.im, by
      have : (t : ℂ) + (w_ex.im : ℂ) * Complex.I = w_ex := by
        apply Complex.ext <;> simp [hw_ex_re]
      rwa [Set.mem_ofPred_eq, this]⟩
    have hY_bdd : BddAbove Y := ⟨1, fun y hy ↦ by
      have h1 : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hS_sub hy
      have h2 := (Complex.abs_im_le_norm ((t : ℂ) + (y : ℂ) * Complex.I)).trans_lt h1
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at h2
      linarith [(abs_lt.mp h2).2]⟩
    have hY_closed : IsClosed Y := hS_cpt.isClosed.preimage (by fun_prop)
    let y_t : ℝ := sSup Y
    have hy_t_mem : y_t ∈ Y := hY_closed.csSup_mem hY_ne hY_bdd
    let w_t : ℂ := (t : ℂ) + (y_t : ℂ) * Complex.I
    have hw_t_S : w_t ∈ S := hy_t_mem
    have hw_t_ball : w_t ∈ ball (0 : ℂ) 1 := hS_sub hw_t_S
    have hnorm_sq_t : t ^ 2 + y_t ^ 2 < 1 := by
      have h1 : ‖w_t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw_t_ball
      have h2 : ‖w_t‖ ^ 2 = t ^ 2 + y_t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [w_t]; ring
      nlinarith [norm_nonneg w_t]
    let y_top : ℝ := Real.sqrt (1 - t ^ 2)
    have h1_sub_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hr_lt]
    have hy_lt : y_t < y_top := by
      have hsq : y_t ^ 2 < 1 - t ^ 2 := by linarith
      have h1 : |y_t| < y_top := by
        dsimp [y_top]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      exact (le_abs_self y_t).trans_lt h1
    have hseg_U : ∀ y ∈ Ioo y_t y_top, (t : ℂ) + (y : ℂ) * Complex.I ∈ U := by
      intro y hy
      have hnotS : (t : ℂ) + (y : ℂ) * Complex.I ∉ S := fun hS ↦ by
        have := le_csSup hY_bdd hS; linarith [hy.1]
      have hball : (t : ℂ) + (y : ℂ) * Complex.I ∈ ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = t ^ 2 + y ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
        have hy_gt_neg : -y_top < y := by
          have : -y_top ≤ y_t := by
            have hsq' : y_t ^ 2 < 1 - t ^ 2 := by linarith
            have h1 : |y_t| < y_top := by
              dsimp [y_top]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq'
            linarith [(abs_lt.mp h1).1]
          linarith [hy.1]
        have hy_sq : y ^ 2 < 1 - t ^ 2 := by
          have habs : |y| < y_top := abs_lt.mpr ⟨hy_gt_neg, hy.2⟩
          have htop_sq : y_top ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1_sub_pos.le
          have hsq' : |y| ^ 2 < y_top ^ 2 := by nlinarith [abs_nonneg y]
          rwa [sq_abs, htop_sq] at hsq'
        have hlt1 : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 < 1 := by linarith
        nlinarith [norm_nonneg ((t : ℂ) + (y : ℂ) * Complex.I)]
      rw [← hcover] at hball
      exact hball.resolve_left hnotS
    have hw_t_fr : w_t ∈ frontier U := by
      refine ⟨?_, ?_⟩
      · rw [mem_closure_iff_seq_limit]
        refine ⟨fun n ↦ (t : ℂ) + ((y_t + (y_top - y_t) / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I,
          fun n ↦ hseg_U _ ⟨by linarith [div_pos (sub_pos.mpr hy_lt) (by positivity : (0 : ℝ) < (n : ℝ) + 2)],
            by have : (y_top - y_t) / ((n : ℝ) + 2) < y_top - y_t := by
                 rw [div_lt_iff₀ (by positivity)]; nlinarith
               linarith⟩, ?_⟩
        have h0 : Tendsto (fun n : ℕ ↦ (y_top - y_t) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          have h1' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            h1.congr fun n ↦ by dsimp [Function.comp_def]; push_cast; ring_nf
          simpa [div_eq_mul_inv] using h1'.const_mul (y_top - y_t)
        have ht_y : Tendsto (fun n : ℕ ↦ y_t + (y_top - y_t) / ((n : ℝ) + 2)) atTop (𝓝 y_t) := by
          simpa using h0.const_add y_t
        exact tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto y_t).comp ht_y |>.mul tendsto_const_nhds)
      · rw [hU_open.interior_eq]; exact Set.disjoint_left.mp hdisj hw_t_S
    let w_top : ℂ := (t : ℂ) + (y_top : ℂ) * Complex.I
    have hw_top_sph : w_top ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖w_top‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [w_top, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
          mul_one, zero_add]
        have : y_top ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1_sub_pos.le
        nlinarith
      nlinarith [norm_nonneg w_top]
    -- Apply 1D FTC + Cauchy-Schwarz on [y_t + δ, y_top - δ] and let δ → 0⁺
    have hbd_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
        ENNReal.ofReal ((1 - ε) ^ 2) ≤ 2 * ∫⁻ y : ℝ, g ((t : ℂ) + (y : ℂ) * Complex.I) := by
      intro ε hε hε1
      have h1_in := hu_in w_t hw_t_fr hw_t_ball
      have h0_out := hu_out w_top hw_top_sph
      obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp h1_in (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp h0_out (ε / 2) (half_pos hε)
      let δ : ℝ := min (min δ₁ δ₂ / 2) ((y_top - y_t) / 4)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
      have hδ_lt1 : δ < δ₁ := (min_le_left _ _).trans_lt (by linarith [min_le_left δ₁ δ₂])
      have hδ_lt2 : δ < δ₂ := (min_le_left _ _).trans_lt (by linarith [min_le_right δ₁ δ₂])
      have hδ_len : y_t + δ < y_top - δ := by
        have := min_le_right (min δ₁ δ₂ / 2) ((y_top - y_t) / 4); linarith
      let a' := y_t + δ
      let b' := y_top - δ
      have hmem_a' : (t : ℂ) + (a' : ℂ) * Complex.I ∈ U := hseg_U a' ⟨by linarith, by linarith⟩
      have hmem_b' : (t : ℂ) + (b' : ℂ) * Complex.I ∈ U := hseg_U b' ⟨by linarith, by linarith⟩
      have hua : |u ((t : ℂ) + (a' : ℂ) * Complex.I) - 1| < ε / 2 := by
        have hd : dist ((t : ℂ) + (a' : ℂ) * Complex.I) w_t < δ₁ := by
          rw [Complex.dist_eq, show (t : ℂ) + (a' : ℂ) * Complex.I - w_t = (δ : ℂ) * Complex.I by
            simp [w_t, a']; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hδ_pos.le]; exact hδ_lt1
        simpa [Real.dist_eq] using hd₁ hmem_a' hd
      have hub : |u ((t : ℂ) + (b' : ℂ) * Complex.I)| < ε / 2 := by
        have hd : dist ((t : ℂ) + (b' : ℂ) * Complex.I) w_top < δ₂ := by
          rw [Complex.dist_eq, show (t : ℂ) + (b' : ℂ) * Complex.I - w_top = -(δ : ℂ) * Complex.I by
            simp [w_top, b']; ring, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg hδ_pos.le]; exact hδ_lt2
        simpa [Real.dist_eq] using hd₂ hmem_b' hd
      have hdiff_ge : 1 - ε ≤ |u ((t : ℂ) + (b' : ℂ) * Complex.I) - u ((t : ℂ) + (a' : ℂ) * Complex.I)| := by
        have h1 : 1 - ε / 2 < u ((t : ℂ) + (a' : ℂ) * Complex.I) := by linarith [(abs_lt.mp hua).1]
        have h2 : u ((t : ℂ) + (b' : ℂ) * Complex.I) < ε / 2 := (abs_lt.mp hub).2
        have h3 : 1 - ε < u ((t : ℂ) + (a' : ℂ) * Complex.I) - u ((t : ℂ) + (b' : ℂ) * Complex.I) := by linarith
        calc 1 - ε ≤ u ((t : ℂ) + (a' : ℂ) * Complex.I) - u ((t : ℂ) + (b' : ℂ) * Complex.I) := h3.le
          _ ≤ |u ((t : ℂ) + (a' : ℂ) * Complex.I) - u ((t : ℂ) + (b' : ℂ) * Complex.I)| := le_abs_self _
          _ = |u ((t : ℂ) + (b' : ℂ) * Complex.I) - u ((t : ℂ) + (a' : ℂ) * Complex.I)| := abs_sub_comm _ _
      let du : ℝ → ℝ := fun y ↦ fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I) Complex.I
      have hdu_c : ContinuousOn du (Icc a' b') := by
        have hfd := (hu_c1.fderiv_of_isOpen (m := (0 : WithTop ℕ∞)) hU_open (by norm_num)).continuousOn
        have hline : Continuous (fun y : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
        exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn
          (hfd.comp hline.continuousOn fun y hy ↦ hseg_U y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have hder : ∀ y ∈ uIcc a' b',
          HasDerivAt (fun s : ℝ ↦ u ((t : ℂ) + (s : ℂ) * Complex.I)) (du y) y := by
        intro y hy
        rw [uIcc_of_le hδ_len.le] at hy
        have hmem := hseg_U y ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hline : HasDerivAt (fun s : ℝ ↦ (t : ℂ) + (s : ℂ) * Complex.I) Complex.I y := by
          simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).mul_const Complex.I).const_add (t : ℂ)
        exact ((hu_c1.contDiffAt (hU_open.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y hline
      have hftc : u ((t : ℂ) + (b' : ℂ) * Complex.I) - u ((t : ℂ) + (a' : ℂ) * Complex.I) =
          ∫ y in a'..b', du y :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          (hdu_c.mono (by rw [uIcc_of_le hδ_len.le])).intervalIntegrable).symm
      have hcs := sq_intervalIntegral_le_mul_intervalIntegral_sq hδ_len.le hdu_c
      rw [← hftc] at hcs
      have hreal_le : (1 - ε) ^ 2 ≤ 2 * ∫ y in a'..b', ‖fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by
        have hdu_le_norm : ∀ y ∈ Icc a' b', (du y) ^ 2 ≤ ‖fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := fun y _ ↦ by
          have h1 : |du y| ≤ ‖fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)‖ := by
            have := ContinuousLinearMap.le_opNorm (fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)) Complex.I
            simpa [du, Real.norm_eq_abs, Complex.norm_I] using this
          nlinarith [sq_abs (du y), abs_nonneg (du y), norm_nonneg (fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I))]
        have hnorm_c : ContinuousOn (fun y : ℝ ↦ ‖fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) (Icc a' b') := by
          have hfd := (hu_c1.fderiv_of_isOpen (m := (0 : WithTop ℕ∞)) hU_open (by norm_num)).continuousOn
          have hline : Continuous (fun y : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
          exact ((hfd.comp hline.continuousOn fun y hy ↦ hseg_U y ⟨by linarith [hy.1], by linarith [hy.2]⟩).norm).pow 2
        have hint_le : ∫ y in a'..b', (du y) ^ 2 ≤
            ∫ y in a'..b', ‖fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 :=
          intervalIntegral.integral_mono_on hδ_len.le
            ((hdu_c.pow 2).mono (by rw [uIcc_of_le hδ_len.le])).intervalIntegrable
            (hnorm_c.mono (by rw [uIcc_of_le hδ_len.le])).intervalIntegrable hdu_le_norm
        have hba_le : b' - a' ≤ 2 := by
          have hy1 : y_top ≤ 1 := by
            dsimp [y_top]; exact (Real.sqrt_le_sqrt (by nlinarith : 1 - t ^ 2 ≤ 1)).trans_eq Real.sqrt_one
          have hy2 : -1 ≤ y_t := by
            have : y_t ^ 2 < 1 := by nlinarith [sq_nonneg t]
            nlinarith
          dsimp [a', b']; linarith
        have hsq_ge : (1 - ε) ^ 2 ≤ |u ((t : ℂ) + (b' : ℂ) * Complex.I) - u ((t : ℂ) + (a' : ℂ) * Complex.I)| ^ 2 :=
          pow_le_pow_left₀ (by linarith) hdiff_ge 2
        rw [sq_abs] at hsq_ge
        calc (1 - ε) ^ 2 ≤ (b' - a') * ∫ y in a'..b', (du y) ^ 2 := hsq_ge.trans hcs
          _ ≤ 2 * ∫ y in a'..b', ‖fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 :=
              mul_le_mul hba_le hint_le
                (intervalIntegral.integral_nonneg hδ_len.le fun _ _ ↦ sq_nonneg _)
                (by norm_num)
      have hnorm_c : ContinuousOn (fun y : ℝ ↦ ‖fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) (Icc a' b') := by
        have hfd := (hu_c1.fderiv_of_isOpen (m := (0 : WithTop ℕ∞)) hU_open (by norm_num)).continuousOn
        have hline : Continuous (fun y : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
        exact ((hfd.comp hline.continuousOn fun y hy ↦ hseg_U y ⟨by linarith [hy.1], by linarith [hy.2]⟩).norm).pow 2
      have hofReal_int : ENNReal.ofReal (∫ y in a'..b', ‖fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) =
          ∫⁻ y in Ioc a' b', ENNReal.ofReal (‖fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) := by
        rw [intervalIntegral.integral_of_le hδ_len.le,
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            ((hnorm_c.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      have hlint_le : ∫⁻ y in Ioc a' b', ENNReal.ofReal (‖fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) ≤
          ∫⁻ y : ℝ, g ((t : ℂ) + (y : ℂ) * Complex.I) := by
        calc ∫⁻ y in Ioc a' b', ENNReal.ofReal (‖fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)
            = ∫⁻ y in Ioc a' b', g ((t : ℂ) + (y : ℂ) * Complex.I) :=
              setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
                have hmem := hseg_U y ⟨by linarith [hy.1], by linarith [hy.2]⟩
                simp [g, hmem]
          _ ≤ ∫⁻ y : ℝ, g ((t : ℂ) + (y : ℂ) * Complex.I) := setLIntegral_le_lintegral _ _
      calc ENNReal.ofReal ((1 - ε) ^ 2)
          ≤ ENNReal.ofReal (2 * ∫ y in a'..b', ‖fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) :=
            ENNReal.ofReal_le_ofReal hreal_le
        _ = 2 * ENNReal.ofReal (∫ y in a'..b', ‖fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ = 2 * ∫⁻ y in Ioc a' b', ENNReal.ofReal (‖fderiv ℝ u ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) := by
            rw [hofReal_int]
        _ ≤ 2 * ∫⁻ y : ℝ, g ((t : ℂ) + (y : ℂ) * Complex.I) := by gcongr
    -- Let ε → 0⁺
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) ^ 2)) atTop (𝓝 1) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h1' : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        h1.congr fun n ↦ by dsimp [Function.comp_def]; push_cast; ring_nf
      have h2 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) ^ 2) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1').pow 2
      have h3 : Tendsto (ENNReal.ofReal ∘ fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) ^ 2) atTop
          (𝓝 (ENNReal.ofReal 1)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
      simpa [Function.comp_def] using h3
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
      hbd_eps (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith))
  -- Integrate over t ∈ Ioo 0 r_star and apply Tonelli on ℂ ≃ ℝ × ℝ
  have hg_meas : Measurable g := by
    have hfd_cont : ContinuousOn (fun w : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2)) U :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (((hu_c1.fderiv_of_isOpen (m := (0 : WithTop ℕ∞)) hU_open (by norm_num)).continuousOn.norm).pow 2)
    refine measurable_of_isOpen fun s hs ↦ ?_
    have hopen_inter : IsOpen (U ∩ (fun w : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2)) ⁻¹' s) :=
      hfd_cont.isOpen_inter_preimage hU_open hs
    by_cases h0 : (0 : ℝ≥0∞) ∈ s
    · have heq : g ⁻¹' s = (U ∩ (fun w : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2)) ⁻¹' s) ∪ Uᶜ := by
        ext w; by_cases hw : w ∈ U <;> simp [g, hw, h0]
      rw [heq]; exact hopen_inter.measurableSet.union hU_open.measurableSet.compl
    · have heq : g ⁻¹' s = U ∩ (fun w : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2)) ⁻¹' s := by
        ext w; by_cases hw : w ∈ U <;> simp [g, hw, h0]
      rw [heq]; exact hopen_inter.measurableSet
  have hprod_eq : ∫⁻ w in U, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) =
      ∫⁻ t : ℝ, ∫⁻ y : ℝ, g ((t : ℂ) + (y : ℂ) * Complex.I) := by
    rw [← lintegral_indicator hU_open.measurableSet]
    change ∫⁻ w : ℂ, g w = _
    rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    have heq_fn : (fun p : ℝ × ℝ ↦ g (Complex.measurableEquivRealProd.symm p)) =
        (fun p : ℝ × ℝ ↦ g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by
      funext p; congr 1; apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
    rw [heq_fn, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
    exact MeasureTheory.lintegral_prod _ (hg_meas.comp (by fun_prop)).aemeasurable
  calc ENNReal.ofReal r_star
      = ∫⁻ _ in Ioo (0 : ℝ) r_star, (1 : ℝ≥0∞) := by
        simp [Real.volume_Ioo]
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) r_star, 2 * ∫⁻ y : ℝ, g ((t : ℂ) + (y : ℂ) * Complex.I) :=
        setLIntegral_mono' measurableSet_Ioo hslice
    _ = 2 * ∫⁻ t in Ioo (0 : ℝ) r_star, ∫⁻ y : ℝ, g ((t : ℂ) + (y : ℂ) * Complex.I) := by
        rw [lintegral_const_mul' 2 _ (by norm_num)]
    _ ≤ 2 * ∫⁻ t : ℝ, ∫⁻ y : ℝ, g ((t : ℂ) + (y : ℂ) * Complex.I) :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
    _ = 2 * ∫⁻ w in U, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) := by rw [hprod_eq]

/-- For a real-linear map `L : ℂ →L[ℝ] ℝ`, `‖L‖ ^ 2 = (L 1) ^ 2 + (L I) ^ 2`. -/
private lemma clm_real_opNorm_sq_eq (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
  have hle : ‖L‖ ^ 2 ≤ (L 1) ^ 2 + (L Complex.I) ^ 2 := by
    have h1 : ‖L‖ ≤ Real.sqrt ((L 1) ^ 2 + (L Complex.I) ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) fun z ↦ ?_
      have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
      have hLz : L z = z.re * L 1 + z.im * L Complex.I := by
        conv_lhs => rw [hz]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [Real.norm_eq_abs, hLz]
      have hsq : (z.re * L 1 + z.im * L Complex.I) ^ 2 ≤
          (z.re ^ 2 + z.im ^ 2) * ((L 1) ^ 2 + (L Complex.I) ^ 2) := by
        nlinarith [sq_nonneg (z.re * L Complex.I - z.im * L 1)]
      have hzn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [← hzn] at hsq
      have hrhs_nn : 0 ≤ Real.sqrt ((L 1) ^ 2 + (L Complex.I) ^ 2) * ‖z‖ := by positivity
      have hrhs_sq : (Real.sqrt ((L 1) ^ 2 + (L Complex.I) ^ 2) * ‖z‖) ^ 2 =
          ‖z‖ ^ 2 * ((L 1) ^ 2 + (L Complex.I) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      nlinarith [sq_abs (z.re * L 1 + z.im * L Complex.I), abs_nonneg (z.re * L 1 + z.im * L Complex.I)]
    calc ‖L‖ ^ 2 ≤ (Real.sqrt ((L 1) ^ 2 + (L Complex.I) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (L 1) ^ 2 + (L Complex.I) ^ 2 := Real.sq_sqrt (by positivity)
  have hge : (L 1) ^ 2 + (L Complex.I) ^ 2 ≤ ‖L‖ ^ 2 := by
    let z : ℂ := (L 1 : ℂ) + (L Complex.I : ℂ) * Complex.I
    have hLz : L z = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
      have hz : z = (L 1) • (1 : ℂ) + (L Complex.I) • Complex.I := by apply Complex.ext <;> simp [z]
      rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    have hzn : ‖z‖ ^ 2 = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z]; ring
    have hbd := L.le_opNorm z
    rw [Real.norm_eq_abs, hLz, abs_of_nonneg (by positivity)] at hbd
    by_cases h0 : (L 1) ^ 2 + (L Complex.I) ^ 2 = 0
    · rw [h0]; positivity
    · have hpos : 0 < (L 1) ^ 2 + (L Complex.I) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hsq : ((L 1) ^ 2 + (L Complex.I) ^ 2) ^ 2 ≤ ‖L‖ ^ 2 * ((L 1) ^ 2 + (L Complex.I) ^ 2) := by
        calc _ ≤ (‖L‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ hpos.le hbd 2
          _ = ‖L‖ ^ 2 * ‖z‖ ^ 2 := by ring
          _ = ‖L‖ ^ 2 * ((L 1) ^ 2 + (L Complex.I) ^ 2) := by rw [hzn]
      nlinarith
  exact le_antisymm hle hge

/-- **Exact algebraic conformal invariance of Dirichlet energy density**:
If `D : ℂ →L[ℝ] ℂ` intertwines `hodgeACS f x` with `I`, then `0 ≤ D.det` and for every
`L : ℂ →L[ℝ] ℝ`, `‖L‖ ^ 2 * |D.det| = ⟨∇_L, hodgeMatrix f x ∇_L⟩`. -/
private lemma conformal_dirichlet_energy_density_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : P2 → E} {x : P2} (hinj : Injective (fderiv ℝ f x))
    {D : ℂ →L[ℝ] ℂ} (hJ : ∀ u : ℂ, D (hodgeACS f x u) = Complex.I * D u)
    (L : ℂ →L[ℝ] ℝ) :
    0 ≤ D.det ∧
    ‖L‖ ^ 2 * |D.det| =
      matrixBilinearForm (hodgeMatrix f x)
        (WithLp.toLp 2 ![L (D 1), L (D Complex.I)])
        (WithLp.toLp 2 ![L (D 1), L (D Complex.I)]) := by
  have hs_pos : 0 < pbAreaDensity f x := pbAreaDensity_pos hinj
  have hg11_pos : 0 < pbG11 f x := by
    change 0 < ‖fderiv ℝ f x p2E0‖ ^ 2
    have hne : fderiv ℝ f x p2E0 ≠ 0 := fun h ↦ by
      have h0 : p2E0 = 0 := hinj (by simpa using h)
      have := congrArg (fun v : P2 ↦ v 0) h0; simp at this
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  let c₁ : ℝ := pbG12 f x / pbG11 f x
  let c₂ : ℝ := pbAreaDensity f x / pbG11 f x
  have hc₂_pos : 0 < c₂ := div_pos hs_pos hg11_pos
  have hDI : D Complex.I = ((c₁ : ℂ) + (c₂ : ℂ) * Complex.I) * D 1 := by
    have hI_eq : Complex.I = c₂ • hodgeACS f x 1 + c₁ • (1 : ℂ) := by
      rw [hodgeACS_apply_one]
      apply Complex.ext
      · simp [c₁, c₂, Complex.real_smul]; field_simp [hs_pos.ne', hg11_pos.ne']; ring
      · simp [c₁, c₂, Complex.real_smul]; field_simp [hs_pos.ne', hg11_pos.ne']
    conv_lhs => rw [hI_eq]
    rw [map_add, map_smul, map_smul, hJ 1, Complex.real_smul, Complex.real_smul]
    ring
  have hdet_eq : D.det = c₂ * ‖D 1‖ ^ 2 := by
    change LinearMap.det D.toLinearMap = _
    let b := Complex.basisOneI
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have hm := LinearMap.toMatrix_apply b b D.toLinearMap
    have hb0 : b 0 = 1 := by simp [b, Complex.basisOneI]
    have hb1 : b 1 = Complex.I := by simp [b, Complex.basisOneI]
    have hr0 (z : ℂ) : b.repr z 0 = z.re := by simp [b, Complex.basisOneI]
    have hr1 (z : ℂ) : b.repr z 1 = z.im := by simp [b, Complex.basisOneI]
    have h00 : LinearMap.toMatrix b b D.toLinearMap 0 0 = (D 1).re := by
      rw [hm, hb0, hr0]; rfl
    have h10 : LinearMap.toMatrix b b D.toLinearMap 1 0 = (D 1).im := by
      rw [hm, hb0, hr1]; rfl
    have h01 : LinearMap.toMatrix b b D.toLinearMap 0 1 = c₁ * (D 1).re - c₂ * (D 1).im := by
      rw [hm, hb1, hr0]; change (D Complex.I).re = _; rw [hDI]; simp [Complex.mul_re]
    have h11 : LinearMap.toMatrix b b D.toLinearMap 1 1 = c₁ * (D 1).im + c₂ * (D 1).re := by
      rw [hm, hb1, hr1]; change (D Complex.I).im = _; rw [hDI]; simp [Complex.mul_im]
    rw [h00, h10, h01, h11, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hdet_nn : 0 ≤ D.det := by rw [hdet_eq]; positivity
  refine ⟨hdet_nn, ?_⟩
  rw [abs_of_nonneg hdet_nn, hdet_eq, clm_real_opNorm_sq_eq L]
  have hLD1 : L (D 1) = (D 1).re * L 1 + (D 1).im * L Complex.I := by
    have : D 1 = (D 1).re • (1 : ℂ) + (D 1).im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hLDI : L (D Complex.I) = c₁ * L (D 1) + c₂ * (-(D 1).im * L 1 + (D 1).re * L Complex.I) := by
    have : D Complex.I = (c₁ * (D 1).re - c₂ * (D 1).im) • (1 : ℂ) +
        (c₁ * (D 1).im + c₂ * (D 1).re) • Complex.I := by
      rw [hDI]; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hLD1]; ring
  have hs_sq : pbAreaDensity f x ^ 2 = pbG11 f x * pbG22 f x - pbG12 f x ^ 2 := by
    have hdet_pos : 0 < pbDet f x := by
      by_contra hle; push Not at hle
      have : pbAreaDensity f x = 0 := Real.sqrt_eq_zero_of_nonpos hle
      linarith
    exact Real.sq_sqrt hdet_pos.le
  have hnorm_sq : ‖D 1‖ ^ 2 = (D 1).re ^ 2 + (D 1).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hlagrange : ((L 1) ^ 2 + (L Complex.I) ^ 2) * ((D 1).re ^ 2 + (D 1).im ^ 2) =
      (L (D 1)) ^ 2 + (-(D 1).im * L 1 + (D 1).re * L Complex.I) ^ 2 := by
    rw [hLD1]; ring
  have hrot_eq : -(D 1).im * L 1 + (D 1).re * L Complex.I = (L (D Complex.I) - c₁ * L (D 1)) / c₂ := by
    field_simp [hc₂_pos.ne']; linarith
  rw [hnorm_sq, mul_comm c₂, ← mul_assoc, hlagrange, hrot_eq, matrixBilinearForm_apply]
  simp only [hodgeMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two, c₁, c₂]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hs_pos.ne', hg11_pos.ne']
  nlinarith [hs_sq]

/-- For a conformal linear map `L : ℂ →L[ℝ] E` (`‖L 1‖ = ‖L I‖`, `⟪L 1, L I⟫_ℝ = 0`),
`‖L‖ ^ 2 = ‖L 1‖ ^ 2 = pbAreaDensity`. -/
private lemma conformal_opNorm_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℂ →L[ℝ] E} (hnorm : ‖L 1‖ = ‖L Complex.I‖) (horth : ⟪L 1, L Complex.I⟫_ℝ = 0) :
    ‖L‖ ^ 2 = ‖L 1‖ ^ 2 := by
  have hle : ‖L‖ ≤ ‖L 1‖ := by
    refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg _) fun z ↦ ?_
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    have hLz : L z = z.re • L 1 + z.im • L Complex.I := by
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul]
    have hsq : ‖L z‖ ^ 2 = (‖L 1‖ * ‖z‖) ^ 2 := by
      rw [hLz, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        real_inner_smul_left, real_inner_smul_right, horth, ← hnorm,
        mul_pow, mul_pow, sq_abs, sq_abs, mul_pow,
        show ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
      ring
    nlinarith [norm_nonneg (L z), mul_nonneg (norm_nonneg (L 1)) (norm_nonneg z)]
  have hge : ‖L 1‖ ≤ ‖L‖ := by simpa using L.le_opNorm 1
  rw [le_antisymm hle hge]

/-- `annulusOpen r₁ r₂` is preconnected for any `0 ≤ r₁ < r₂`. -/
private lemma isPreconnected_annulusOpen {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    IsPreconnected (annulusOpen r₁ r₂ : Set P2) := by
  have heq : (annulusOpen r₁ r₂ : Set P2) =
      (fun p : ℝ × ℝ ↦ p.1 • polarDir p.2) '' (Ioo r₁ r₂ ×ˢ (univ : Set ℝ)) := by
    ext x; constructor
    · intro hx
      have hx' := p2_mem_annulusOpen.mp hx
      have hx_ne : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx'; linarith
      exact ⟨(‖x‖, Complex.arg (p2ToComplex x)), ⟨hx', mem_univ _⟩, polarDir_arg_eq hx_ne⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
      refine p2_mem_annulusOpen.mpr ?_
      rw [norm_smul, Real.norm_of_nonneg (lt_of_le_of_lt hr₁ hr.1).le, polarDir_norm, mul_one]
      exact hr
  rw [heq]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (continuous_fst.smul (contDiff_polarDir.continuous.comp continuous_snd)).continuousOn

/-- Chart-independence of `analyticOrderNatAt` under composition with a local biholomorphism. -/
private lemma analyticOrderNatAt_comp_bihol {h τ : ℂ → ℂ} {ζ₀ w : ℂ}
    (hh : AnalyticAt ℂ h (τ ζ₀)) (hτ : AnalyticAt ℂ τ ζ₀) (hτ' : deriv τ ζ₀ ≠ 0) :
    analyticOrderNatAt (fun ζ ↦ h (τ ζ) - w) ζ₀ =
      analyticOrderNatAt (fun ξ ↦ h ξ - w) (τ ζ₀) := by
  let g : ℂ → ℂ := fun ξ ↦ h ξ - w
  have hg : AnalyticAt ℂ g (τ ζ₀) := hh.sub analyticAt_const
  by_cases htop : analyticOrderAt g (τ ζ₀) = ⊤
  · have hgev : ∀ᶠ ξ in 𝓝 (τ ζ₀), g ξ = 0 := analyticOrderAt_eq_top.mp htop
    have hcomp_ev : ∀ᶠ ζ in 𝓝 ζ₀, g (τ ζ) = 0 := hτ.continuousAt.tendsto.eventually hgev
    have htop' : analyticOrderAt (fun ζ ↦ g (τ ζ)) ζ₀ = ⊤ := analyticOrderAt_eq_top.mpr hcomp_ev
    simp [analyticOrderNatAt, g, htop, htop']
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
    have hk_eq : analyticOrderAt g (τ ζ₀) = (k : ℕ∞) := hk.symm
    obtain ⟨q, hq_an, hq_ne, hq_eq⟩ := (hg.analyticOrderAt_eq_natCast.mp hk_eq)
    have hτ_sub : AnalyticAt ℂ (fun ζ ↦ τ ζ - τ ζ₀) ζ₀ := hτ.sub analyticAt_const
    have hτ_ord1 : analyticOrderAt (fun ζ ↦ τ ζ - τ ζ₀) ζ₀ = (1 : ℕ∞) := by
      refine hτ_sub.analyticOrderAt_eq_natCast.mpr ?_
      have hslope : AnalyticAt ℂ (dslope τ ζ₀) ζ₀ := hτ.dslope ζ₀
      refine ⟨dslope τ ζ₀, hslope, by simpa [dslope_same] using hτ', ?_⟩
      filter_upwards with ζ
      simp only [pow_one, smul_eq_mul]
      by_cases hζ : ζ = ζ₀
      · subst hζ; simp
      · rw [dslope_of_ne τ hζ, slope_def_field, mul_div_cancel₀ _ (sub_ne_zero.mpr hζ)]
    obtain ⟨u, hu_an, hu_ne, hu_eq⟩ := hτ_sub.analyticOrderAt_eq_natCast.mp hτ_ord1
    have hcomp_ord : analyticOrderAt (fun ζ ↦ g (τ ζ)) ζ₀ = (k : ℕ∞) := by
      have hcomp_an : AnalyticAt ℂ (fun ζ ↦ g (τ ζ)) ζ₀ := hg.comp hτ
      refine hcomp_an.analyticOrderAt_eq_natCast.mpr ?_
      refine ⟨fun ζ ↦ u ζ ^ k * q (τ ζ), (hu_an.pow k).mul (hq_an.comp hτ),
        mul_ne_zero (pow_ne_zero k hu_ne) (by simpa using hq_ne), ?_⟩
      filter_upwards [hτ.continuousAt.tendsto.eventually hq_eq, hu_eq] with ζ hqζ huζ
      change g (τ ζ) = (ζ - ζ₀) ^ k • (u ζ ^ k * q (τ ζ))
      rw [hqζ, smul_eq_mul, smul_eq_mul] at *
      have huζ' : τ ζ - τ ζ₀ = (ζ - ζ₀) * u ζ := by simpa [smul_eq_mul] using huζ
      rw [huζ', mul_pow, mul_assoc]
    simp [analyticOrderNatAt, g, hk_eq, hcomp_ord]

/-- Helper: an `ℝ`-differentiable map `g : ℂ → ℂ` whose real derivative commutes with `I * ·`
is `ℂ`-differentiable at `w`. -/
private lemma differentiableAt_complex_of_intertwines_I {g : ℂ → ℂ} {w : ℂ}
    (hg : DifferentiableAt ℝ g w)
    (hclin : ∀ u : ℂ, fderiv ℝ g w (Complex.I * u) = Complex.I * fderiv ℝ g w u) :
    DifferentiableAt ℂ g w := by
  let L : ℂ →L[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fderiv ℝ g w
          map_add' := map_add _
          map_smul' := fun c u ↦ by
            have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
            change fderiv ℝ g w (c * u) = c * fderiv ℝ g w u
            conv_lhs => rw [hc, add_mul, mul_assoc]
            conv_rhs => rw [hc, add_mul, mul_assoc]
            rw [map_add]
            have hre : ((c.re : ℂ) * u) = c.re • u := (Complex.real_smul).symm
            have him : ((c.im : ℂ) * (Complex.I * u)) = c.im • (Complex.I * u) :=
              (Complex.real_smul).symm
            rw [hre, him, map_smul, map_smul, Complex.real_smul, Complex.real_smul, hclin] }
      cont := (fderiv ℝ g w).continuous }
  have hfd_C : HasFDerivAt g L w := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    exact (hasFDerivAt_iff_isLittleO_nhds_zero (f' := fderiv ℝ g w)).mp hg.hasFDerivAt
  exact hfd_C.differentiableAt

/-- Every `J_g`-holomorphic map `Φ` on `ΩC` is holomorphic in any smooth isothermal chart `e`. -/
private lemma analyticOnNhd_comp_isothermal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : P2 → E} {U : Set P2} (hU : IsOpen U)
    (hf_smooth : ContDiffOn ℝ ∞ f U) (hf_imm : ∀ x ∈ U, Injective (fderiv ℝ f x))
    {Φ : ℂ → ℂ} {ΩC : Set ℂ} (hΩC : IsOpen ΩC) (hΩC_sub : ΩC ⊆ p2ToComplex '' U)
    (hΦ_c1 : ContDiffOn ℝ 1 Φ ΩC)
    (hΦ_J : ∀ z ∈ ΩC, ∀ u : ℂ,
      fderiv ℝ Φ z (hodgeACS f (p2ToComplex.symm z) u) = Complex.I * fderiv ℝ Φ z u)
    {e : OpenPartialHomeomorph ℂ ℂ}
    (he_sub : e.source ⊆ ΩC)
    (he_inv_sm : ContDiffOn ℝ ∞ (⇑e.symm) e.target)
    (he_inv_clin : ∀ w ∈ e.target, ∀ u : ℂ,
      fderiv ℝ (⇑e.symm) w (Complex.I * u) =
        hodgeACS f (p2ToComplex.symm (e.symm w)) (fderiv ℝ (⇑e.symm) w u)) :
    AnalyticOnNhd ℂ (Φ ∘ ⇑e.symm) e.target := by
  have _ := hU; have _ := hf_smooth; have _ := hf_imm; have _ := hΩC_sub
  refine DifferentiableOn.analyticOnNhd ?_ e.open_target
  intro w hw
  have hz : e.symm w ∈ ΩC := he_sub (e.map_target hw)
  have hfd_Φ := (hΦ_c1.contDiffAt (hΩC.mem_nhds hz)).differentiableAt (by norm_num)
  have hfd_e := (he_inv_sm.contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
  have hcomp_fd := (hfd_Φ.hasFDerivAt.comp w hfd_e.hasFDerivAt).fderiv
  refine (differentiableAt_complex_of_intertwines_I (hfd_Φ.comp w hfd_e) fun u ↦ ?_).differentiableWithinAt
  rw [hcomp_fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    he_inv_clin w hw u, hΦ_J (e.symm w) hz]

/-- Transition map `e₁ ∘ e₂.symm` between two smooth isothermal charts for the same metric is
holomorphic on its domain. -/
private lemma analyticOnNhd_isothermal_transition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : P2 → E}
    {e₁ e₂ : OpenPartialHomeomorph ℂ ℂ}
    (he₁_sm : ContDiffOn ℝ ∞ (⇑e₁) e₁.source)
    (he₁_clin : ∀ z ∈ e₁.source, ∀ u : ℂ,
      fderiv ℝ (⇑e₁) z (hodgeACS f (p2ToComplex.symm z) u) = Complex.I * fderiv ℝ (⇑e₁) z u)
    (he₂_inv_sm : ContDiffOn ℝ ∞ (⇑e₂.symm) e₂.target)
    (he₂_inv_clin : ∀ w ∈ e₂.target, ∀ u : ℂ,
      fderiv ℝ (⇑e₂.symm) w (Complex.I * u) =
        hodgeACS f (p2ToComplex.symm (e₂.symm w)) (fderiv ℝ (⇑e₂.symm) w u)) :
    AnalyticOnNhd ℂ (⇑e₁ ∘ ⇑e₂.symm) (e₂.target ∩ e₂.symm ⁻¹' e₁.source) := by
  have hS_open : IsOpen (e₂.target ∩ e₂.symm ⁻¹' e₁.source) :=
    e₂.continuousOn_invFun.isOpen_inter_preimage e₂.open_target e₁.open_source
  refine DifferentiableOn.analyticOnNhd ?_ hS_open
  intro w hw
  have hfd_1 := (he₁_sm.contDiffAt (e₁.open_source.mem_nhds hw.2)).differentiableAt (by simp)
  have hfd_2 := (he₂_inv_sm.contDiffAt (e₂.open_target.mem_nhds hw.1)).differentiableAt (by simp)
  have hcomp_fd := (hfd_1.hasFDerivAt.comp w hfd_2.hasFDerivAt).fderiv
  refine (differentiableAt_complex_of_intertwines_I (hfd_1.comp w hfd_2) fun u ↦ ?_).differentiableWithinAt
  rw [hcomp_fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    he₂_inv_clin w hw.1 u, he₁_clin (e₂.symm w) hw.2]

set_option maxHeartbeats 400000 in
/-- **Finite-annulus bijectivity theorem**: for a Dirichlet potential `v = (2π / F) * g` on
`annulusOpen ε r₀` with boundary values `M = 2π / F` on `|x| = ε` and `0` on `|x| = r₀`,
the exponential conformal map `Φ = harmonicConjExp (hodgeMatrix f) v r_mid` maps
`ΩC = p2ToComplex '' annulusOpen ε r₀` bijectively and diffeomorphically onto the open complex
annulus `A = {w : ℂ | exp(-M) < ‖w‖ < 1}`. -/
private theorem bijective_of_annulus_potential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : P2 → E} {U : Set P2} (hU : IsOpen U)
    (hf_smooth : ContDiffOn ℝ ∞ f U) (hf_imm : ∀ x ∈ U, Injective (fderiv ℝ f x))
    {ε r₀ r_mid M : ℝ} (hε : 0 < ε) (hr_mid : r_mid ∈ Ioo ε r₀) (hM : 0 < M)
    (hsub : (annulusOpen ε r₀ : Set P2) ⊆ U)
    {v : P2 → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (annulusOpen ε r₀ : Set P2))
    (hdiv : ∀ x ∈ (annulusOpen ε r₀ : Set P2), varDivGrad (hodgeMatrix f) v x = 0)
    (hbd : ∀ x ∈ (annulusOpen ε r₀ : Set P2), 0 ≤ v x ∧ v x ≤ M)
    (hv_in : ∀ x ∈ Metric.sphere (0 : P2) ε, Tendsto v (𝓝[(annulusOpen ε r₀ : Set P2)] x) (𝓝 M))
    (hv_out : ∀ x ∈ Metric.sphere (0 : P2) r₀, Tendsto v (𝓝[(annulusOpen ε r₀ : Set P2)] x) (𝓝 0))
    (hflux : ∀ ρ ∈ Ioo ε r₀, fluxAt (hodgeMatrix f) v ρ = 2 * Real.pi) :
    let a := hodgeMatrix f
    let Φ := harmonicConjExp a v r_mid
    let ΩC : Set ℂ := p2ToComplex '' (annulusOpen ε r₀ : Set P2)
    let A : Set ℂ := {w : ℂ | Real.exp (-M) < ‖w‖ ∧ ‖w‖ < 1}
    BijOn Φ ΩC A ∧
    (∀ z ∈ ΩC, Bijective (fderiv ℝ Φ z)) ∧
    (∀ z ∈ ΩC, 0 < v (p2ToComplex.symm z) ∧ v (p2ToComplex.symm z) < M) := by
  intro a Φ ΩC A
  have hεr : ε < r₀ := hr_mid.1.trans hr_mid.2
  have hΩC_open : IsOpen ΩC := p2ToComplex.toHomeomorph.isOpenMap _ (annulusOpen ε r₀).isOpen
  have hΩC_conn : IsPreconnected ΩC :=
    (isPreconnected_annulusOpen hε.le).image p2ToComplex p2ToComplex.continuous.continuousOn
  have hΩC_sub : ΩC ⊆ p2ToComplex '' U := Set.image_mono hsub
  have ⟨hΦ_sm, hΦ_J, hΦ_det, hΦ_bij_iff, hΦ_norm_ne⟩ :=
    exists_harmonic_conjugate_exp hU hf_smooth hf_imm hε.le hr_mid hsub hv_cd hdiv hflux
  have hΦ_c1 : ContDiffOn ℝ 1 Φ ΩC := hΦ_sm.of_le (by simp)
  -- Local isothermal chart picker on ΩC
  have hchart_ex : ∀ z ∈ ΩC, ∃ e : OpenPartialHomeomorph ℂ ℂ,
      z ∈ e.source ∧ e.source ⊆ ΩC ∧ e z = 0 ∧
      ContDiffOn ℝ ∞ (⇑e) e.source ∧ ContDiffOn ℝ ∞ (⇑e.symm) e.target ∧
      (∀ ζ ∈ e.source, ∀ u : ℂ,
        fderiv ℝ (⇑e) ζ (hodgeACS f (p2ToComplex.symm ζ) u) = Complex.I * fderiv ℝ (⇑e) ζ u) ∧
      (∀ w ∈ e.target, ∀ u : ℂ,
        fderiv ℝ (⇑e.symm) w (Complex.I * u) =
          hodgeACS f (p2ToComplex.symm (e.symm w)) (fderiv ℝ (⇑e.symm) w u)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨e, hx_e, he_sub, he_0, he_sm, he_inv_sm, he_c, he_inv_c⟩ :=
      exists_smooth_isothermal_chart_at (annulusOpen ε r₀).isOpen
        (hf_smooth.mono hsub) (fun y hy ↦ hf_imm y (hsub hy)) hx
    exact ⟨e, hx_e, he_sub, he_0, he_sm, he_inv_sm, he_c, he_inv_c⟩
  -- Step 1: Φ is nonconstant on every nonempty open subset of ΩC (else fluxAt = 0).
  have hnot_loc_const : ∀ z₀ ∈ ΩC, ¬ ∀ᶠ z in 𝓝 z₀, Φ z = Φ z₀ := by
    let S : Set ℂ := {z ∈ ΩC | ∀ᶠ w in 𝓝 z, Φ w = Φ z}
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro z ⟨hzΩ, hev⟩
      filter_upwards [hΩC_open.mem_nhds hzΩ, eventually_eventually_nhds.mpr hev] with w hwΩ hw
      exact ⟨hwΩ, hw.mono fun u hu ↦ hu.trans hw.self_of_nhds.symm⟩
    have hS_cl : IsOpen (ΩC \ S) := by
      rw [isOpen_iff_mem_nhds]
      intro z ⟨hzΩ, hznot⟩
      obtain ⟨e, hz_e, he_sub, he_0, he_sm, he_inv_sm, _, he_inv_c⟩ := hchart_ex z hzΩ
      have hh_an : AnalyticOnNhd ℂ (Φ ∘ ⇑e.symm) e.target :=
        analyticOnNhd_comp_isothermal hU hf_smooth hf_imm hΩC_open hΩC_sub hΦ_c1 hΦ_J
          he_sub he_inv_sm he_inv_c
      -- Find a connected ball B ⊆ e.target around e z = 0
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp e.open_target 0 (he_0 ▸ e.map_source hz_e)
      have hnot_const_B : ¬ ∀ w ∈ ball (0 : ℂ) δ, (Φ ∘ ⇑e.symm) w = Φ z := by
        intro hc
        apply hznot
        refine ⟨hzΩ, ?_⟩
        filter_upwards [e.open_source.mem_nhds hz_e,
          (he_sm.continuousOn.continuousAt (e.open_source.mem_nhds hz_e)).tendsto.eventually
            (by rw [he_0]; exact Metric.ball_mem_nhds 0 hδ)] with u hu hball
        have := hc (e u) hball
        simpa [e.left_inv hu] using this
      -- If some w ∈ ball 0 δ had e.symm w ∈ S, identity theorem would make Φ ∘ e.symm constant on ball 0 δ!
      filter_upwards [e.open_source.mem_nhds hz_e,
        (he_sm.continuousOn.continuousAt (e.open_source.mem_nhds hz_e)).tendsto.eventually
          (by rw [he_0]; exact Metric.ball_mem_nhds 0 hδ)] with u hu hball
      refine ⟨he_sub hu, fun ⟨_, hu_ev⟩ ↦ hnot_const_B fun w hw ↦ ?_⟩
      have hfreq : ∃ᶠ ξ in 𝓝[≠] (e u), (Φ ∘ ⇑e.symm) ξ = Φ u := by
        have hcomp_ev : ∀ᶠ ξ in 𝓝 (e u), (Φ ∘ ⇑e.symm) ξ = Φ u :=
          ((he_inv_sm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hu))).tendsto.eventually
            (by simpa [e.left_inv hu] using hu_ev))
        exact (eventually_nhdsWithin_of_eventually_nhds hcomp_ev).frequently
      have heq_on := (hh_an.mono hδ_sub).eqOn_of_preconnected_of_frequently_eq
        analyticOnNhd_const (convex_ball (0 : ℂ) δ).isPreconnected hball hfreq
      have h0_eq : Φ z = Φ u := by
        have := heq_on (mem_ball_self hδ)
        simpa [← he_0, e.left_inv hz_e] using this
      rw [h0_eq]; exact heq_on hw
    intro z₀ hz₀ hloc
    have hS_ne : (ΩC ∩ S).Nonempty := ⟨z₀, hz₀, hz₀, hloc⟩
    have hnot_diff : ∀ z ∈ ΩC, z ∈ S := by
      by_contra h; push Not at h
      obtain ⟨z₁, hz₁Ω, hz₁not⟩ := h
      have hcov : ΩC ⊆ S ∪ (ΩC \ S) := fun z hz ↦ by
        by_cases hzs : z ∈ S
        · exact Or.inl hzs
        · exact Or.inr ⟨hz, hzs⟩
      obtain ⟨w, hwΩ, hwS, hwNS⟩ := hΩC_conn S (ΩC \ S) hS_open hS_cl hcov
        ⟨z₀, hz₀, hz₀, hloc⟩ ⟨z₁, hz₁Ω, hz₁Ω, hz₁not⟩
      exact hwNS.2 hwS
    -- Then v is locally constant on annulusOpen ε r₀, so ∇v = 0, contradicting fluxAt = 2π!
    have hgrad0 : ∀ x ∈ (annulusOpen ε r₀ : Set P2), ∇ v x = 0 := by
      intro x hx
      have hloc_x := (hnot_diff (p2ToComplex x) ⟨x, hx, rfl⟩).2
      have hv_loc : v =ᶠ[𝓝 x] fun _ ↦ v x := by
        filter_upwards [p2ToComplex.continuous.continuousAt.tendsto.eventually hloc_x] with y hy
        have hn : -Real.log ‖Φ (p2ToComplex y)‖ = -Real.log ‖Φ (p2ToComplex x)‖ :=
          congrArg (fun w : ℂ ↦ -Real.log ‖w‖) hy
        simp only [Φ, norm_harmonicConjExp, p2ToComplex.symm_apply_apply, Real.log_exp, neg_neg] at hn
        exact hn
      have hfd0 : fderiv ℝ v x = 0 := by
        rw [hv_loc.fderiv_eq, fderiv_const_apply]
      ext i; fin_cases i
      · change (∇ v x).ofLp 0 = 0; rw [p2_gradient_apply_0', hfd0]; simp
      · change (∇ v x).ofLp 1 = 0; rw [p2_gradient_apply_1', hfd0]; simp
    have hfl := hflux r_mid hr_mid
    have hfl0 : fluxAt a v r_mid = 0 := by
      dsimp only [fluxAt]
      have : ∀ θ : ℝ,
          r_mid * dotProduct (polarDir θ).ofLp (a (r_mid • polarDir θ) *ᵥ (∇ v (r_mid • polarDir θ)).ofLp) = 0 := by
        intro θ
        have hmem : r_mid • polarDir θ ∈ (annulusOpen ε r₀ : Set P2) := p2_mem_annulusOpen.mpr <| by
          rw [norm_smul, Real.norm_of_nonneg (hε.trans hr_mid.1).le, polarDir_norm, mul_one]; exact hr_mid
        rw [hgrad0 _ hmem]; simp
      simp_rw [this]; rw [intervalIntegral.integral_zero, neg_zero]
    linarith [Real.pi_pos]
  -- Step 2: Open mapping theorem for Φ on ΩC (via Rouché), hence Φ(ΩC) ⊆ A and 0 < v < M.
  have hΦ_open : IsOpenMap (fun z : ↥ΩC ↦ Φ z.val) := by
    rw [isOpenMap_iff_nhds_le]
    intro ⟨z₀, hz₀⟩ s hs
    obtain ⟨e, hz_e, he_sub, he_0, he_sm, he_inv_sm, _, he_inv_c⟩ := hchart_ex z₀ hz₀
    have hh_an : AnalyticOnNhd ℂ (Φ ∘ ⇑e.symm) e.target :=
      analyticOnNhd_comp_isothermal hU hf_smooth hf_imm hΩC_open hΩC_sub hΦ_c1 hΦ_J
        he_sub he_inv_sm he_inv_c
    have hnc : ¬ ∀ᶠ ζ in 𝓝 (0 : ℂ), (Φ ∘ ⇑e.symm) ζ = Φ z₀ := by
      intro hc; apply hnot_loc_const z₀ hz₀
      filter_upwards [e.open_source.mem_nhds hz_e,
        (he_sm.continuousOn.continuousAt (e.open_source.mem_nhds hz_e)).tendsto.eventually
          (by rwa [he_0])] with z hz hze
      simpa [e.left_inv hz] using hze
    have hfreq_ne : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), (Φ ∘ ⇑e.symm) ζ ≠ Φ z₀ := by
      by_contra hnot
      have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), (Φ ∘ ⇑e.symm) ζ = Φ z₀ := by
        rw [Filter.Frequently]; intro hev; exact hnot (hev.mono fun _ h ↦ h)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp e.open_target 0 (he_0 ▸ e.map_source hz_e)
      have heq := (hh_an.mono hδ_sub).eqOn_of_preconnected_of_frequently_eq
        analyticOnNhd_const (convex_ball (0 : ℂ) δ).isPreconnected (mem_ball_self hδ) hfreq
      exact hnc (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) heq)
    -- Shrink δ so closedBall 0 δ ⊆ e.target, e.symm(closedBall 0 δ) ⊆ f⁻¹' s, and h ≠ Φ z₀ on sphere 0 δ
    obtain ⟨U_s, hUs_sub, hUs_open, hz_Us⟩ := _root_.mem_nhds_iff.mp hs
    have hUs_to_s : ∀ x : ↥ΩC, x ∈ U_s → Φ x.val ∈ s := fun x hx ↦ hUs_sub hx
    have hopen_s : ∃ δ > 0, closedBall (0 : ℂ) δ ⊆ e.target ∧
        (∀ ζ ∈ closedBall (0 : ℂ) δ, ∃ hζ : ζ ∈ e.target, Φ (e.symm ζ) ∈ s) ∧
        (∀ ζ ∈ sphere (0 : ℂ) δ, (Φ ∘ ⇑e.symm) ζ ≠ Φ z₀) := by
      have h1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ e.target := e.open_target.mem_nhds (he_0 ▸ e.map_source hz_e)
      have h2 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ∀ hζ : ζ ∈ e.target, Φ (e.symm ζ) ∈ s := by
        have hcont : ContinuousAt (⇑e.symm) 0 :=
          he_inv_sm.continuousOn.continuousAt (e.open_target.mem_nhds (he_0 ▸ e.map_source hz_e))
        obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hUs_open
        have hz_W : z₀ ∈ W := by
          have : (⟨z₀, hz₀⟩ : ↥ΩC) ∈ Subtype.val ⁻¹' W := by rwa [hW_eq]
          exact this
        have hev_W : ∀ᶠ ζ in 𝓝 (0 : ℂ), e.symm ζ ∈ W :=
          hcont.tendsto.eventually (by rw [show e.symm 0 = z₀ by rw [← he_0, e.left_inv hz_e]]; exact hW_open.mem_nhds hz_W)
        refine hev_W.mono fun ζ hζ hζt ↦ ?_
        have hmem_Us : (⟨e.symm ζ, he_sub (e.map_target hζt)⟩ : ↥ΩC) ∈ U_s := by
          rw [← hW_eq]; exact hζ
        exact hUs_to_s ⟨e.symm ζ, he_sub (e.map_target hζt)⟩ hmem_Us
      have h3 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ≠ 0 → (Φ ∘ ⇑e.symm) ζ ≠ Φ z₀ :=
        eventually_nhdsWithin_iff.mp hfreq_ne
      obtain ⟨δ, hδ, hδ_p⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))
      refine ⟨δ / 2, half_pos hδ, ?_, ?_, ?_⟩
      · intro ζ hζ; exact (hδ_p (by rw [mem_closedBall, dist_zero_right] at hζ; rw [dist_zero_right]; linarith)).1
      · intro ζ hζ
        have h := hδ_p (by rw [mem_closedBall, dist_zero_right] at hζ; rw [dist_zero_right]; linarith)
        exact ⟨h.1, h.2.1 h.1⟩
      · intro ζ hζ
        have hne : ζ ≠ 0 := by intro h0; rw [h0, mem_sphere, dist_zero_right, norm_zero] at hζ; linarith
        exact (hδ_p (by rw [mem_sphere, dist_zero_right] at hζ; rw [dist_zero_right]; linarith)).2.2 hne
    obtain ⟨δ, hδ, hcb_t, hcb_s, hsph_ne⟩ := hopen_s
    obtain ⟨m, hm_pos, hm_le⟩ := (isCompact_sphere (0 : ℂ) δ).exists_isMinOn
      ⟨(δ : ℂ), by simp [Complex.norm_real, Real.norm_of_nonneg hδ.le]⟩
      (((hh_an.continuousOn.mono (sphere_subset_closedBall.trans hcb_t)).sub continuousOn_const).norm)
    have hη_pos : 0 < ‖(Φ ∘ ⇑e.symm) m - Φ z₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hsph_ne m hm_pos))
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (Φ z₀) hη_pos) ?_
    intro w hw
    have hr := TauCeti.rouche_exists_eq_zero_iff
      (f := fun ζ ↦ (Φ ∘ ⇑e.symm) ζ - Φ z₀)
      (g := fun ζ ↦ (Φ ∘ ⇑e.symm) ζ - w)
      ((hh_an.mono hcb_t).sub analyticOnNhd_const)
      ((hh_an.mono hcb_t).sub analyticOnNhd_const)
      (fun ζ hζ ↦ by
        rw [show ((Φ ∘ ⇑e.symm) ζ - Φ z₀) - ((Φ ∘ ⇑e.symm) ζ - w) = w - Φ z₀ by ring]
        exact (by simpa [Complex.dist_eq] using hw : ‖w - Φ z₀‖ < _).trans_le (hm_le hζ))
    obtain ⟨ζ, hζ_ball, hζ_eq⟩ := hr.mp ⟨0, mem_ball_self hδ, by simp [← he_0, e.left_inv hz_e]⟩
    obtain ⟨_, hζs⟩ := hcb_s ζ (ball_subset_closedBall hζ_ball)
    exact (sub_eq_zero.mp hζ_eq) ▸ hζs
  have hΦ_img_open : IsOpen (Φ '' ΩC) := by
    have heq : Φ '' ΩC = (fun z : ↥ΩC ↦ Φ z.val) '' univ := by ext w; simp
    rw [heq]; exact hΦ_open univ isOpen_univ
  have hΦ_maps : MapsTo Φ ΩC A := by
    intro z hz
    have hv_z := hbd (p2ToComplex.symm z) (by obtain ⟨x, hx, rfl⟩ := hz; rwa [p2ToComplex.symm_apply_apply])
    have hnorm_eq : ‖Φ z‖ = Real.exp (-v (p2ToComplex.symm z)) := (hΦ_norm_ne z hz).1
    obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.isOpen_iff.mp hΦ_img_open (Φ z) ⟨z, hz, rfl⟩
    let δ := min δ₀ (Real.exp (-M))
    have hδ : 0 < δ := lt_min hδ₀ (Real.exp_pos _)
    have hδ_sub : ball (Φ z) δ ⊆ Φ '' ΩC := (ball_subset_ball (min_le_left _ _)).trans hδ₀_sub
    have h1 : Real.exp (-M) < ‖Φ z‖ := by
      by_contra hle; push Not at hle
      have heq_norm : ‖Φ z‖ = Real.exp (-M) := le_antisymm hle (by rw [hnorm_eq]; exact Real.exp_le_exp.mpr (by linarith [hv_z.2]))
      let u_in : ℂ := ((Real.exp (-M) - δ / 2 : ℝ) / Real.exp (-M) : ℝ) • Φ z
      have hdist : dist u_in (Φ z) < δ := by
        have hsub : u_in - Φ z = (-(δ / 2) / Real.exp (-M) : ℝ) • Φ z := by
          simp only [u_in, Complex.real_smul]; push_cast; field_simp [(Real.exp_pos (-M)).ne']; ring
        rw [Complex.dist_eq, hsub, norm_smul, Real.norm_eq_abs, heq_norm, abs_div, abs_neg,
          abs_of_pos (half_pos hδ), abs_of_pos (Real.exp_pos (-M)),
          div_mul_cancel₀ _ (Real.exp_pos (-M)).ne']
        linarith
      obtain ⟨z', hz', hz'_eq⟩ := hδ_sub hdist
      have hnorm_z' : ‖u_in‖ = Real.exp (-M) - δ / 2 := by
        simp only [u_in, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, heq_norm,
          abs_div, abs_of_pos (Real.exp_pos (-M)), div_mul_cancel₀ _ (Real.exp_pos (-M)).ne']
        have hlt_exp : δ / 2 < Real.exp (-M) := by linarith [min_le_right δ₀ (Real.exp (-M))]
        exact abs_of_pos (by linarith)
      have hv_z' := hbd (p2ToComplex.symm z') (by obtain ⟨x, hx, rfl⟩ := hz'; rwa [p2ToComplex.symm_apply_apply])
      have hge : Real.exp (-M) ≤ ‖u_in‖ := by
        rw [← hz'_eq, (hΦ_norm_ne z' hz').1]; exact Real.exp_le_exp.mpr (by linarith [hv_z'.2])
      linarith
    have h2 : ‖Φ z‖ < 1 := by
      by_contra hge; push Not at hge
      have heq_norm : ‖Φ z‖ = 1 := le_antisymm (by rw [hnorm_eq]; exact Real.exp_le_one_iff.mpr (by linarith [hv_z.1])) hge
      let u_out : ℂ := (1 + δ / 2 : ℝ) • Φ z
      have hdist : dist u_out (Φ z) < δ := by
        have hsub : u_out - Φ z = (δ / 2 : ℝ) • Φ z := by
          simp only [u_out, Complex.real_smul]; push_cast; ring
        rw [Complex.dist_eq, hsub, norm_smul, Real.norm_of_nonneg (half_pos hδ).le, heq_norm, mul_one]; linarith
      obtain ⟨z', hz', hz'_eq⟩ := hδ_sub hdist
      have hnorm_z' : ‖u_out‖ = 1 + δ / 2 := by
        simp only [u_out, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + δ / 2), heq_norm, mul_one]
      have hv_z' := hbd (p2ToComplex.symm z') (by obtain ⟨x, hx, rfl⟩ := hz'; rwa [p2ToComplex.symm_apply_apply])
      have hle : ‖u_out‖ ≤ 1 := by
        rw [← hz'_eq, (hΦ_norm_ne z' hz').1]; exact Real.exp_le_one_iff.mpr (by linarith [hv_z'.1])
      linarith
    exact ⟨h1, h2⟩
  have hv_strict : ∀ z ∈ ΩC, 0 < v (p2ToComplex.symm z) ∧ v (p2ToComplex.symm z) < M := fun z hz ↦ by
    have ⟨h1, h2⟩ := hΦ_maps hz
    rw [(hΦ_norm_ne z hz).1] at h1 h2
    exact ⟨by linarith [Real.exp_lt_one_iff.mp h2], by linarith [Real.exp_lt_exp.mp h1]⟩
  -- Step 3: Properness of Φ : ΩC → A from boundary limits of v.
  have hproper : ∀ L : Set ℂ, IsCompact L → L ⊆ A → IsCompact (ΩC ∩ Φ ⁻¹' L) := by
    intro L hL hLA
    rcases L.eq_empty_or_nonempty with rfl | hL_ne
    · simp
    obtain ⟨w_min, hw_min_L, hw_min⟩ := hL.exists_isMinOn hL_ne continuous_norm.continuousOn
    obtain ⟨w_max, hw_max_L, hw_max⟩ := hL.exists_isMaxOn hL_ne continuous_norm.continuousOn
    have hmin_gt : Real.exp (-M) < ‖w_min‖ := (hLA hw_min_L).1
    have hmax_lt : ‖w_max‖ < 1 := (hLA hw_max_L).2
    have hcl_cpt : IsCompact (p2ToComplex '' closure (annulusOpen ε r₀ : Set P2)) :=
      ((isCompact_closedBall (0 : P2) r₀).of_isClosed_subset isClosed_closure
        (p2_closure_annulusOpen_subset.trans sdiff_subset)).image p2ToComplex.continuous
    refine hcl_cpt.of_isClosed_subset ?_ (fun z hz ↦ ⟨p2ToComplex.symm z, subset_closure (by
      obtain ⟨x, hx, hxz⟩ := hz.1; rw [← hxz, p2ToComplex.symm_apply_apply]; exact hx),
      p2ToComplex.apply_symm_apply z⟩)
    rw [← closure_subset_iff_isClosed]
    intro z hz
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hz
    have hseq_cl : ∀ n, seq n ∈ p2ToComplex '' closure (annulusOpen ε r₀ : Set P2) := fun n ↦
      ⟨p2ToComplex.symm (seq n), subset_closure (by
        obtain ⟨x, hx, hxz⟩ := (hseq_mem n).1; rw [← hxz, p2ToComplex.symm_apply_apply]; exact hx),
        p2ToComplex.apply_symm_apply _⟩
    have hz_cl : z ∈ p2ToComplex '' closure (annulusOpen ε r₀ : Set P2) :=
      hcl_cpt.isClosed.mem_of_tendsto hseq_lim (Filter.Eventually.of_forall hseq_cl)
    by_cases hzΩ : z ∈ ΩC
    · refine ⟨hzΩ, hL.isClosed.mem_of_tendsto
        ((hΦ_c1.continuousOn.continuousAt (hΩC_open.mem_nhds hzΩ)).tendsto.comp hseq_lim)
        (Filter.Eventually.of_forall fun n ↦ (hseq_mem n).2)⟩
    · exfalso
      have hx_fr : p2ToComplex.symm z ∈ frontier (annulusOpen ε r₀ : Set P2) := by
        refine ⟨by obtain ⟨x, hx, hxz⟩ := hz_cl; rw [← hxz, p2ToComplex.symm_apply_apply]; exact hx, ?_⟩
        rw [(annulusOpen ε r₀).isOpen.interior_eq]
        intro hx; exact hzΩ ⟨p2ToComplex.symm z, hx, p2ToComplex.apply_symm_apply z⟩
      have hx_seq_lim : Tendsto (fun n ↦ p2ToComplex.symm (seq n)) atTop (𝓝[(annulusOpen ε r₀ : Set P2)] (p2ToComplex.symm z)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (p2ToComplex.symm.continuous.continuousAt.tendsto.comp hseq_lim)
          (Filter.Eventually.of_forall fun n ↦ by
            obtain ⟨x, hx, hxz⟩ := (hseq_mem n).1; rw [← hxz, p2ToComplex.symm_apply_apply]; exact hx)
      have hbd_v := p2_frontier_annulusOpen_subset hx_fr
      rcases hbd_v with hin | hout
      · have hlim_n : Tendsto (fun n ↦ ‖Φ (seq n)‖) atTop (𝓝 (Real.exp (-M))) :=
          ((Real.continuous_exp.continuousAt.tendsto.comp ((hv_in _ hin).comp hx_seq_lim).neg)).congr
            fun n ↦ (hΦ_norm_ne (seq n) (hseq_mem n).1).1.symm
        have hge : ‖w_min‖ ≤ Real.exp (-M) :=
          ge_of_tendsto hlim_n (Filter.Eventually.of_forall fun n ↦ hw_min (hseq_mem n).2)
        linarith
      · have hlim_n : Tendsto (fun n ↦ ‖Φ (seq n)‖) atTop (𝓝 1) :=
          ((Real.continuous_exp.continuousAt.tendsto.comp ((hv_out _ hout).comp hx_seq_lim).neg)).congr'
            (Filter.Eventually.of_forall fun n ↦ (hΦ_norm_ne (seq n) (hseq_mem n).1).1.symm)
          |>.trans (by rw [neg_zero, Real.exp_zero])
        have hle : (1 : ℝ) ≤ ‖w_max‖ :=
          le_of_tendsto hlim_n (Filter.Eventually.of_forall fun n ↦ hw_max (hseq_mem n).2)
        linarith
  -- Step 4: Chart-independent local multiplicity `mult z`, total fiber multiplicity `N w`.
  classical
  let mult : ℂ → ℕ := fun z ↦
    if hz : z ∈ ΩC then
      analyticOrderNatAt (fun ζ ↦ Φ ((hchart_ex z hz).choose.symm ζ) - Φ z) 0
    else 0
  have hmult_eq : ∀ {z : ℂ} (hz : z ∈ ΩC) {e : OpenPartialHomeomorph ℂ ℂ}
      (hz_e : z ∈ e.source) (he_sub : e.source ⊆ ΩC)
      (he_sm : ContDiffOn ℝ ∞ (⇑e) e.source) (he_inv_sm : ContDiffOn ℝ ∞ (⇑e.symm) e.target)
      (he_c : ∀ ζ ∈ e.source, ∀ u : ℂ,
        fderiv ℝ (⇑e) ζ (hodgeACS f (p2ToComplex.symm ζ) u) = Complex.I * fderiv ℝ (⇑e) ζ u)
      (he_inv_c : ∀ w ∈ e.target, ∀ u : ℂ,
        fderiv ℝ (⇑e.symm) w (Complex.I * u) =
          hodgeACS f (p2ToComplex.symm (e.symm w)) (fderiv ℝ (⇑e.symm) w u)),
      ∀ {z' : ℂ} (hz' : z' ∈ e.source),
        mult z' = analyticOrderNatAt (fun ζ ↦ Φ (e.symm ζ) - Φ z') (e z') := by
    intro z hz e _ he_sub he_sm he_inv_sm he_c he_inv_c z' hz'
    have hz'_Ω : z' ∈ ΩC := he_sub hz'
    simp only [mult, dite_eq_left hz'_Ω]
    let e₀ := (hchart_ex z' hz'_Ω).choose
    have ⟨hz'_e0, he0_sub, he0_0, he0_sm, he0_inv_sm, he0_c, he0_inv_c⟩ := (hchart_ex z' hz'_Ω).choose_spec
    have hh_an : AnalyticOnNhd ℂ (Φ ∘ ⇑e.symm) e.target :=
      analyticOnNhd_comp_isothermal hU hf_smooth hf_imm hΩC_open hΩC_sub hΦ_c1 hΦ_J
        he_sub he_inv_sm he_inv_c
    have hτ_an := analyticOnNhd_isothermal_transition he_sm he_c he0_inv_sm he0_inv_c
    have h0_mem : (0 : ℂ) ∈ e₀.target ∩ e₀.symm ⁻¹' e.source :=
      ⟨he0_0 ▸ e₀.map_source hz'_e0, by
        change e₀.symm 0 ∈ e.source
        have he0_symm : e₀.symm 0 = z' := by rw [← he0_0, e₀.left_inv hz'_e0]
        rwa [he0_symm]⟩
    have hτ0 : (⇑e ∘ ⇑e₀.symm) 0 = e z' := by
      change e (e₀.symm 0) = e z'
      rw [← he0_0, e₀.left_inv hz'_e0]
    have hτ'_ne : deriv (⇑e ∘ ⇑e₀.symm) 0 ≠ 0 := by
      have hτ_inv_an := analyticOnNhd_isothermal_transition he0_sm he0_c he_inv_sm he_inv_c
      have hez'_mem : e z' ∈ e.target ∩ e.symm ⁻¹' e₀.source :=
        ⟨e.map_source hz', by change e.symm (e z') ∈ e₀.source; rwa [e.left_inv hz']⟩
      have hcomp_id : (⇑e₀ ∘ ⇑e.symm) ∘ (⇑e ∘ ⇑e₀.symm) =ᶠ[𝓝 (0 : ℂ)] id := by
        have hopen : IsOpen (e₀.target ∩ e₀.symm ⁻¹' e.source) :=
          e₀.continuousOn_invFun.isOpen_inter_preimage e₀.open_target e.open_source
        filter_upwards [hopen.mem_nhds h0_mem] with ζ hζ
        change e₀ (e.symm (e (e₀.symm ζ))) = ζ
        rw [e.left_inv hζ.2, e₀.right_inv hζ.1]
      have hd1 : HasDerivAt (⇑e ∘ ⇑e₀.symm) (deriv (⇑e ∘ ⇑e₀.symm) 0) 0 :=
        (hτ_an 0 h0_mem).differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (⇑e₀ ∘ ⇑e.symm) (deriv (⇑e₀ ∘ ⇑e.symm) (e z')) ((⇑e ∘ ⇑e₀.symm) 0) := by
        rw [hτ0]; exact (hτ_inv_an (e z') hez'_mem).differentiableAt.hasDerivAt
      have hmul : deriv (⇑e₀ ∘ ⇑e.symm) (e z') * deriv (⇑e ∘ ⇑e₀.symm) 0 = 1 :=
        ((hd2.comp 0 hd1).congr_of_eventuallyEq hcomp_id.symm).unique (hasDerivAt_id 0)
      exact right_ne_zero_of_mul_eq_one hmul
    have hcmp := analyticOrderNatAt_comp_bihol (w := Φ z') (ζ₀ := 0) (τ := ⇑e ∘ ⇑e₀.symm) (h := Φ ∘ ⇑e.symm)
      (hτ0 ▸ hh_an (e z') (e.map_source hz')) (hτ_an 0 h0_mem) hτ'_ne
    have hfn_eq : (fun ζ ↦ Φ (e₀.symm ζ) - Φ z') =ᶠ[𝓝 (0 : ℂ)]
        fun ζ ↦ (Φ ∘ ⇑e.symm) ((⇑e ∘ ⇑e₀.symm) ζ) - Φ z' := by
      have hopen : IsOpen (e₀.target ∩ e₀.symm ⁻¹' e.source) :=
        e₀.continuousOn_invFun.isOpen_inter_preimage e₀.open_target e.open_source
      filter_upwards [hopen.mem_nhds h0_mem] with ζ hζ
      change Φ (e₀.symm ζ) - Φ z' = Φ (e.symm (e (e₀.symm ζ))) - Φ z'
      rw [e.left_inv hζ.2]
    rw [show analyticOrderNatAt (fun ζ ↦ Φ (e₀.symm ζ) - Φ z') 0 =
        analyticOrderNatAt (fun ζ ↦ (Φ ∘ ⇑e.symm) ((⇑e ∘ ⇑e₀.symm) ζ) - Φ z') 0 by
          simp [analyticOrderNatAt, analyticOrderAt_congr hfn_eq],
      hcmp, hτ0]
    rfl
  have hmult_pos : ∀ z ∈ ΩC, 1 ≤ mult z := by
    intro z hz
    have ⟨hz_e, he_sub, he_0, he_sm, he_inv_sm, he_c, he_inv_c⟩ := (hchart_ex z hz).choose_spec
    let e := (hchart_ex z hz).choose
    rw [hmult_eq hz hz_e he_sub he_sm he_inv_sm he_c he_inv_c hz_e, he_0]
    have hh_an : AnalyticOnNhd ℂ (Φ ∘ ⇑e.symm) e.target :=
      analyticOnNhd_comp_isothermal hU hf_smooth hf_imm hΩC_open hΩC_sub hΦ_c1 hΦ_J
        he_sub he_inv_sm he_inv_c
    have hne_top : analyticOrderAt (fun ζ ↦ Φ (e.symm ζ) - Φ z) 0 ≠ ⊤ := by
      intro htop
      have hev := analyticOrderAt_eq_top.mp htop
      apply hnot_loc_const z hz
      filter_upwards [e.open_source.mem_nhds hz_e,
        (he_sm.continuousOn.continuousAt (e.open_source.mem_nhds hz_e)).tendsto.eventually
          (by rw [he_0]; exact hev)] with u hu h0u
      have h0u' : Φ (e.symm (e u)) - Φ z = 0 := h0u
      rwa [e.left_inv hu, sub_eq_zero] at h0u'
    have hne0 : analyticOrderAt (fun ζ ↦ Φ (e.symm ζ) - Φ z) 0 ≠ 0 := by
      have hg0 : AnalyticAt ℂ (fun ζ ↦ Φ (e.symm ζ) - Φ z) 0 :=
        (hh_an 0 (he_0 ▸ e.map_source hz_e)).sub (analyticAt_const (v := Φ z))
      exact hg0.analyticOrderAt_ne_zero.mpr (by
        change Φ (e.symm 0) - Φ z = 0
        conv_lhs => rw [← he_0]
        rw [e.left_inv hz_e, sub_self])
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_top
    have hnat : analyticOrderNatAt (fun ζ ↦ Φ (e.symm ζ) - Φ z) 0 = k := by
      change (analyticOrderAt (fun ζ ↦ Φ (e.symm ζ) - Φ z) 0).toNat = k
      rw [← hk]; rfl
    have hk_ne : k ≠ 0 := fun hk0 ↦ hne0 (by rw [← hk, hk0]; rfl)
    rw [hnat]; omega
  have hmult_one_iff : ∀ z ∈ ΩC, mult z = 1 ↔ Bijective (fderiv ℝ Φ z) := by
    intro z hz
    have ⟨hz_e, he_sub, he_0, he_sm, he_inv_sm, he_c, he_inv_c⟩ := (hchart_ex z hz).choose_spec
    let e := (hchart_ex z hz).choose
    rw [hmult_eq hz hz_e he_sub he_sm he_inv_sm he_c he_inv_c hz_e, he_0]
    have hh_an : AnalyticOnNhd ℂ (Φ ∘ ⇑e.symm) e.target :=
      analyticOnNhd_comp_isothermal hU hf_smooth hf_imm hΩC_open hΩC_sub hΦ_c1 hΦ_J
        he_sub he_inv_sm he_inv_c
    have h0_t : (0 : ℂ) ∈ e.target := he_0 ▸ e.map_source hz_e
    have hg_an : AnalyticAt ℂ (fun ζ ↦ Φ (e.symm ζ) - Φ z) 0 := (hh_an 0 h0_t).sub analyticAt_const
    have hord1_iff : analyticOrderNatAt (fun ζ ↦ Φ (e.symm ζ) - Φ z) 0 = 1 ↔
        deriv (Φ ∘ ⇑e.symm) 0 ≠ 0 := by
      have hne_top : analyticOrderAt (fun ζ ↦ Φ (e.symm ζ) - Φ z) 0 ≠ ⊤ := by
        intro htop
        apply hnot_loc_const z hz
        filter_upwards [e.open_source.mem_nhds hz_e,
          (he_sm.continuousOn.continuousAt (e.open_source.mem_nhds hz_e)).tendsto.eventually
            (by rw [he_0]; exact analyticOrderAt_eq_top.mp htop)] with u hu h0u
        have h0u' : Φ (e.symm (e u)) - Φ z = 0 := h0u
        rwa [e.left_inv hu, sub_eq_zero] at h0u'
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_top
      have hnat : analyticOrderNatAt (fun ζ ↦ Φ (e.symm ζ) - Φ z) 0 = k := by
        change (analyticOrderAt (fun ζ ↦ Φ (e.symm ζ) - Φ z) 0).toNat = k
        rw [← hk]; rfl
      rw [hnat]
      obtain ⟨q, hq_an, hq_ne, hq_eq⟩ := hg_an.analyticOrderAt_eq_natCast.mp hk.symm
      have hderiv_eq : deriv (Φ ∘ ⇑e.symm) 0 = deriv (fun ζ ↦ Φ (e.symm ζ) - Φ z) 0 := by
        simp [Function.comp_def, deriv_sub_const]
      rw [hderiv_eq]
      have hk_pos : 1 ≤ k := by
        have := hmult_pos z hz
        rw [hmult_eq hz hz_e he_sub he_sm he_inv_sm he_c he_inv_c hz_e, he_0, hnat] at this
        exact this
      constructor
      · intro hk1; subst hk1
        have hd : HasDerivAt (fun ζ ↦ ζ * q ζ) (q 0) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).fun_mul hq_an.differentiableAt.hasDerivAt
        have heq_f : (fun ζ ↦ Φ (e.symm ζ) - Φ z) =ᶠ[𝓝 (0 : ℂ)] fun ζ ↦ ζ * q ζ := by
          filter_upwards [hq_eq] with ζ hζ; simpa [smul_eq_mul] using hζ
        rwa [(hd.congr_of_eventuallyEq heq_f).deriv]
      · intro hdne
        by_contra hne1
        have hk2 : 2 ≤ k := by omega
        have hd : HasDerivAt (fun ζ ↦ ζ ^ k * q ζ) 0 0 := by
          have hp := hasDerivAt_pow k (0 : ℂ)
          rw [zero_pow (by omega : k - 1 ≠ 0), mul_zero] at hp
          have hmul := hp.fun_mul hq_an.differentiableAt.hasDerivAt
          simpa [zero_pow (by omega : k ≠ 0)] using hmul
        have heq_f : (fun ζ ↦ Φ (e.symm ζ) - Φ z) =ᶠ[𝓝 (0 : ℂ)] fun ζ ↦ ζ ^ k * q ζ := by
          filter_upwards [hq_eq] with ζ hζ; simpa [smul_eq_mul] using hζ
        exact hdne (hd.congr_of_eventuallyEq heq_f).deriv
    rw [hord1_iff]
    -- Bijective (fderiv ℝ Φ z) ↔ deriv (Φ ∘ e.symm) 0 ≠ 0 since e is a C^∞ diffeomorphism
    have he0z : e.symm 0 = z := by rw [← he_0, e.left_inv hz_e]
    have hcomp_fd : fderiv ℝ (Φ ∘ ⇑e.symm) 0 =
        (fderiv ℝ Φ z).comp (fderiv ℝ (⇑e.symm) 0) := by
      have h1 : HasFDerivAt Φ (fderiv ℝ Φ z) (e.symm 0) := by
        rw [he0z]; exact ((hΦ_c1.contDiffAt (hΩC_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have h2 := ((he_inv_sm.contDiffAt (e.open_target.mem_nhds h0_t)).differentiableAt (by simp)).hasFDerivAt
      exact (h1.comp 0 h2).fderiv
    have hbij_e : Bijective (fderiv ℝ (⇑e.symm) 0) := by
      have h1 : HasFDerivAt (⇑e) (fderiv ℝ (⇑e) z) (e.symm 0) := by
        rw [he0z]; exact ((he_sm.contDiffAt (e.open_source.mem_nhds hz_e)).differentiableAt (by simp)).hasFDerivAt
      have h2 := ((he_inv_sm.contDiffAt (e.open_target.mem_nhds h0_t)).differentiableAt (by simp)).hasFDerivAt
      have hcomp := (h1.comp 0 h2).congr_of_eventuallyEq
        (Filter.eventually_of_mem (e.open_target.mem_nhds h0_t) fun ζ hζ ↦ (e.right_inv hζ).symm)
      have hlin := hcomp.unique (hasFDerivAt_id 0)
      have hinj : Injective (fderiv ℝ (⇑e.symm) 0) := fun u₁ u₂ hu ↦ by
        calc u₁ = fderiv ℝ (⇑e) z (fderiv ℝ (⇑e.symm) 0 u₁) := (DFunLike.congr_fun hlin u₁).symm
          _ = fderiv ℝ (⇑e) z (fderiv ℝ (⇑e.symm) 0 u₂) := by rw [hu]
          _ = u₂ := DFunLike.congr_fun hlin u₂
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hval1 : fderiv ℝ (Φ ∘ ⇑e.symm) 0 1 = deriv (Φ ∘ ⇑e.symm) 0 := by
      have hd : HasFDerivAt (Φ ∘ ⇑e.symm)
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (Φ ∘ ⇑e.symm) 0)).restrictScalars ℝ) 0 :=
        ((hh_an 0 h0_t).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
      rw [hd.fderiv]; simp
    constructor
    · intro hne
      have hbij_h : Bijective (fderiv ℝ (Φ ∘ ⇑e.symm) 0) := by
        have hfr : HasFDerivAt (Φ ∘ ⇑e.symm)
            ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (Φ ∘ ⇑e.symm) 0)).restrictScalars ℝ) 0 :=
          ((hh_an 0 h0_t).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
        rw [hfr.fderiv]
        exact ⟨fun u₁ u₂ hu ↦ mul_right_cancel₀ hne (by simpa [mul_comm] using hu),
          fun w ↦ ⟨w / deriv (Φ ∘ ⇑e.symm) 0, by simp [div_mul_cancel₀ _ hne]⟩⟩
      exact ⟨fun u₁ u₂ hu ↦ by
        obtain ⟨v₁, rfl⟩ := hbij_e.2 u₁
        obtain ⟨v₂, rfl⟩ := hbij_e.2 u₂
        have hv : v₁ = v₂ := hbij_h.1 (by rw [hcomp_fd]; simpa using hu)
        rw [hv],
        fun w ↦ by
          obtain ⟨v, hv⟩ := hbij_h.2 w
          exact ⟨fderiv ℝ (⇑e.symm) 0 v, by rw [hcomp_fd] at hv; simpa using hv⟩⟩
    · intro hbij h0
      have h1 : fderiv ℝ (Φ ∘ ⇑e.symm) 0 1 = 0 := by rwa [hval1]
      rw [hcomp_fd, ContinuousLinearMap.comp_apply] at h1
      have h0e : fderiv ℝ (⇑e.symm) 0 1 = 0 := hbij.1 (by simpa using h1)
      have h10 : (1 : ℂ) = 0 := hbij_e.1 (by simpa using h0e)
      exact one_ne_zero h10
  -- Critical set is countable, hence both `crit` and `Φ '' crit` have measure zero.
  let crit : Set ℂ := {z ∈ ΩC | ¬ Bijective (fderiv ℝ Φ z)}
  have hcrit_disc : IsDiscrete crit := by
    rw [isDiscrete_iff_nhdsWithin]
    intro z₀ ⟨hz₀, hz₀_c⟩
    have ⟨hz₀_e, he_sub, he_0, he_sm, he_inv_sm, he_c, he_inv_c⟩ := (hchart_ex z₀ hz₀).choose_spec
    let e := (hchart_ex z₀ hz₀).choose
    have hh_an : AnalyticOnNhd ℂ (Φ ∘ ⇑e.symm) e.target :=
      analyticOnNhd_comp_isothermal hU hf_smooth hf_imm hΩC_open hΩC_sub hΦ_c1 hΦ_J
        he_sub he_inv_sm he_inv_c
    have h0_t : (0 : ℂ) ∈ e.target := he_0 ▸ e.map_source hz₀_e
    have hder_ne0 : ¬ ∀ᶠ ζ in 𝓝 (0 : ℂ), deriv (Φ ∘ ⇑e.symm) ζ = 0 := by
      intro hc
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp e.open_target 0 h0_t
      have hconst : ∀ ζ ∈ ball (0 : ℂ) δ, (Φ ∘ ⇑e.symm) ζ = Φ z₀ := by
        intro ζ hζ
        have hball_c : ∀ w ∈ ball (0 : ℂ) δ, deriv (Φ ∘ ⇑e.symm) w = 0 := by
          have h1 := ((hh_an.deriv.mono hδ_sub).eqOn_of_preconnected_of_frequently_eq
            analyticOnNhd_const (convex_ball (0 : ℂ) δ).isPreconnected (mem_ball_self hδ)
            (eventually_nhdsWithin_of_eventually_nhds hc).frequently)
          exact h1
        have h := (convex_ball (0 : ℂ) δ).is_const_of_fderivWithin_eq_zero
          (f := Φ ∘ ⇑e.symm) (𝕜 := ℂ)
          ((hh_an.mono hδ_sub).differentiableOn)
          (fun w hw ↦ by
            rw [fderivWithin_of_isOpen isOpen_ball hw]
            have hd := (hh_an w (hδ_sub hw)).differentiableAt.hasDerivAt.hasFDerivAt.fderiv
            rw [hd, hball_c w hw]; exact ContinuousLinearMap.toSpanSingleton_zero ℂ)
          hζ (mem_ball_self hδ)
        change Φ (e.symm ζ) = Φ (e.symm 0) at h
        rwa [← he_0, e.left_inv hz₀_e] at h
      apply hnot_loc_const z₀ hz₀
      filter_upwards [e.open_source.mem_nhds hz₀_e,
        (he_sm.continuousOn.continuousAt (e.open_source.mem_nhds hz₀_e)).tendsto.eventually
          (by rw [he_0]; exact Metric.ball_mem_nhds 0 hδ)] with u hu hbu
      simpa [e.left_inv hu] using hconst (e u) hbu
    have hne_ev : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), deriv (Φ ∘ ⇑e.symm) ζ ≠ 0 := by
      by_contra hnot
      have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), deriv (Φ ∘ ⇑e.symm) ζ = 0 := by
        rw [Filter.Frequently]; intro hev; exact hnot (hev.mono fun _ h ↦ h)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp e.open_target 0 h0_t
      have heq := (hh_an.deriv.mono hδ_sub).eqOn_of_preconnected_of_frequently_eq
        analyticOnNhd_const (convex_ball (0 : ℂ) δ).isPreconnected (mem_ball_self hδ) hfreq
      exact hder_ne0 (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) heq)
    refine le_antisymm ?_ (pure_le_nhdsWithin ⟨hz₀, hz₀_c⟩)
    rw [Filter.le_pure_iff]
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨e.source ∩ e ⁻¹' {ζ : ℂ | ζ ≠ 0 → deriv (Φ ∘ ⇑e.symm) ζ ≠ 0}, ?_, ?_⟩
    · have h1 := eventually_nhdsWithin_iff.mp hne_ev
      have he_c_at := he_sm.continuousOn.continuousAt (e.open_source.mem_nhds hz₀_e)
      exact Filter.inter_mem (e.open_source.mem_nhds hz₀_e)
        (he_c_at.tendsto.eventually (by rw [he_0]; exact h1))
    · intro z ⟨⟨hz_e, hz_d⟩, hzΩ, hnc_z⟩
      by_contra hne_z
      have hez_ne : e z ≠ 0 := fun h0 ↦ hne_z (by
        have := congrArg e.symm h0; rwa [e.left_inv hz_e, ← he_0, e.left_inv hz₀_e] at this)
      have hd_ne : deriv (Φ ∘ ⇑e.symm) (e z) ≠ 0 := hz_d hez_ne
      apply hnc_z
      have hcomp_fd : fderiv ℝ (Φ ∘ ⇑e.symm) (e z) =
          (fderiv ℝ Φ z).comp (fderiv ℝ (⇑e.symm) (e z)) := by
        have h1 : HasFDerivAt Φ (fderiv ℝ Φ z) (e.symm (e z)) := by
          rw [e.left_inv hz_e]; exact ((hΦ_c1.contDiffAt (hΩC_open.mem_nhds hzΩ)).differentiableAt (by simp)).hasFDerivAt
        have h2 := ((he_inv_sm.contDiffAt (e.open_target.mem_nhds (e.map_source hz_e))).differentiableAt (by simp)).hasFDerivAt
        exact (h1.comp (e z) h2).fderiv
      have hbij_e : Bijective (fderiv ℝ (⇑e.symm) (e z)) := by
        have h1 : HasFDerivAt (⇑e) (fderiv ℝ (⇑e) z) (e.symm (e z)) := by
          rw [e.left_inv hz_e]; exact ((he_sm.contDiffAt (e.open_source.mem_nhds hz_e)).differentiableAt (by simp)).hasFDerivAt
        have h2 := ((he_inv_sm.contDiffAt (e.open_target.mem_nhds (e.map_source hz_e))).differentiableAt (by simp)).hasFDerivAt
        have hcomp := (h1.comp (e z) h2).congr_of_eventuallyEq
          (Filter.eventually_of_mem (e.open_target.mem_nhds (e.map_source hz_e)) fun ζ hζ ↦ (e.right_inv hζ).symm)
        have hlin := hcomp.unique (hasFDerivAt_id (e z))
        have hinj : Injective (fderiv ℝ (⇑e.symm) (e z)) := fun u₁ u₂ hu ↦ by
          calc u₁ = fderiv ℝ (⇑e) z (fderiv ℝ (⇑e.symm) (e z) u₁) := (DFunLike.congr_fun hlin u₁).symm
            _ = fderiv ℝ (⇑e) z (fderiv ℝ (⇑e.symm) (e z) u₂) := by rw [hu]
            _ = u₂ := DFunLike.congr_fun hlin u₂
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      have hbij_h : Bijective (fderiv ℝ (Φ ∘ ⇑e.symm) (e z)) := by
        have hfr : HasFDerivAt (Φ ∘ ⇑e.symm)
            ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (Φ ∘ ⇑e.symm) (e z))).restrictScalars ℝ) (e z) :=
          ((hh_an (e z) (e.map_source hz_e)).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
        rw [hfr.fderiv]
        exact ⟨fun u₁ u₂ hu ↦ mul_right_cancel₀ hd_ne (by simpa [mul_comm] using hu),
          fun w ↦ ⟨w / deriv (Φ ∘ ⇑e.symm) (e z), by simp [div_mul_cancel₀ _ hd_ne]⟩⟩
      exact ⟨fun u₁ u₂ hu ↦ by
        obtain ⟨v₁, rfl⟩ := hbij_e.2 u₁
        obtain ⟨v₂, rfl⟩ := hbij_e.2 u₂
        have hv : v₁ = v₂ := hbij_h.1 (by rw [hcomp_fd]; simpa using hu)
        rw [hv],
        fun w ↦ by
          obtain ⟨v, hv⟩ := hbij_h.2 w
          exact ⟨fderiv ℝ (⇑e.symm) (e z) v, by rw [hcomp_fd] at hv; simpa using hv⟩⟩
  have hcrit_count : crit.Countable := by
    have hdisc : DiscreteTopology ↥crit := isDiscrete_iff_discreteTopology.mp hcrit_disc
    exact Set.countable_coe_iff.mp ((@TopologicalSpace.separableSpace_iff_countable _ _ hdisc).mp inferInstance)
  have hcrit_null : volume crit = 0 := hcrit_count.measure_zero volume
  have hcrit_img_null : volume (Φ '' crit) = 0 := (hcrit_count.image Φ).measure_zero volume
  -- Every fiber ΩC ∩ Φ⁻¹{w} (w ∈ A) is finite (compact + discrete).
  have hfib_fin : ∀ w ∈ A, (ΩC ∩ Φ ⁻¹' {w}).Finite := by
    intro w hw
    have hcpt := hproper {w} isCompact_singleton (singleton_subset_iff.mpr hw)
    have hdisc : IsDiscrete (ΩC ∩ Φ ⁻¹' {w}) := by
      rw [isDiscrete_iff_nhdsWithin]
      intro z ⟨hzΩ, hzw⟩
      have ⟨hz_e, he_sub, he_0, he_sm, he_inv_sm, _, he_inv_c⟩ := (hchart_ex z hzΩ).choose_spec
      let e := (hchart_ex z hzΩ).choose
      have hh_an : AnalyticOnNhd ℂ (Φ ∘ ⇑e.symm) e.target :=
        analyticOnNhd_comp_isothermal hU hf_smooth hf_imm hΩC_open hΩC_sub hΦ_c1 hΦ_J
          he_sub he_inv_sm he_inv_c
      have h0_t : (0 : ℂ) ∈ e.target := he_0 ▸ e.map_source hz_e
      have hne_ev : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), Φ (e.symm ζ) ≠ w := by
        by_contra hnot
        have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), Φ (e.symm ζ) = w := by
          rw [Filter.Frequently]; intro hev; exact hnot (hev.mono fun _ h ↦ h)
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp e.open_target 0 h0_t
        have heq := (hh_an.mono hδ_sub).eqOn_of_preconnected_of_frequently_eq
          analyticOnNhd_const (convex_ball (0 : ℂ) δ).isPreconnected (mem_ball_self hδ) hfreq
        apply hnot_loc_const z hzΩ
        filter_upwards [e.open_source.mem_nhds hz_e,
          (he_sm.continuousOn.continuousAt (e.open_source.mem_nhds hz_e)).tendsto.eventually
            (by rw [he_0]; exact Metric.ball_mem_nhds 0 hδ)] with u hu hbu
        have hzw' : Φ z = w := hzw
        rw [hzw']
        have h1 : Φ (e.symm (e u)) = w := heq hbu
        rwa [e.left_inv hu] at h1
      refine le_antisymm ?_ (pure_le_nhdsWithin ⟨hzΩ, hzw⟩)
      rw [Filter.le_pure_iff]
      have h1 := eventually_nhdsWithin_iff.mp hne_ev
      have he_c_at := he_sm.continuousOn.continuousAt (e.open_source.mem_nhds hz_e)
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨e.source ∩ e ⁻¹' {ζ : ℂ | ζ ≠ 0 → Φ (e.symm ζ) ≠ w},
          Filter.inter_mem (e.open_source.mem_nhds hz_e)
            (he_c_at.tendsto.eventually (by rw [he_0]; exact h1)), ?_⟩
      intro u ⟨⟨hu_e, hu_d⟩, _, huw⟩
      by_contra hne_u
      have heu_ne : e u ≠ 0 := fun h0 ↦ hne_u (by
        have := congrArg e.symm h0; rwa [e.left_inv hu_e, ← he_0, e.left_inv hz_e] at this)
      exact hu_d heu_ne (by simpa [e.left_inv hu_e] using huw)
    exact hcpt.finite hdisc
  -- Define N(w) = ∑ᶠ z ∈ ΩC ∩ Φ⁻¹{w}, mult z and prove it is locally constant on A.
  let N : ℂ → ℕ := fun w ↦ ∑ᶠ z ∈ ΩC ∩ Φ ⁻¹' {w}, mult z
  have hN_loc_const : IsLocallyConstant (fun w : ↥A ↦ N w.val) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ⟨w₀, hw₀⟩
    let F : Finset ℂ := (hfib_fin w₀ hw₀).toFinset
    have hF_sub : ∀ z ∈ F, z ∈ ΩC ∧ Φ z = w₀ := fun z hz ↦ (hfib_fin w₀ hw₀).mem_toFinset.mp hz
    -- For each z ∈ F, pick a small closed chart-ball around e z = 0 isolating z from other points of F and sphere ≠ w₀.
    have hball_ex : ∀ z : ↥F, ∃ (e : OpenPartialHomeomorph ℂ ℂ) (δ : ℝ),
        0 < δ ∧ z.val ∈ e.source ∧ e.source ⊆ ΩC ∧ e z.val = 0 ∧
        ContDiffOn ℝ ∞ (⇑e) e.source ∧ ContDiffOn ℝ ∞ (⇑e.symm) e.target ∧
        (∀ ζ ∈ e.source, ∀ u : ℂ,
          fderiv ℝ (⇑e) ζ (hodgeACS f (p2ToComplex.symm ζ) u) = Complex.I * fderiv ℝ (⇑e) ζ u) ∧
        (∀ w ∈ e.target, ∀ u : ℂ,
          fderiv ℝ (⇑e.symm) w (Complex.I * u) =
            hodgeACS f (p2ToComplex.symm (e.symm w)) (fderiv ℝ (⇑e.symm) w u)) ∧
        closedBall (0 : ℂ) δ ⊆ e.target ∧
        (∀ ζ ∈ sphere (0 : ℂ) δ, Φ (e.symm ζ) ≠ w₀) ∧
        (∀ ζ ∈ ball (0 : ℂ) δ, ∀ ζ' : ↥F, ζ' ≠ z → e.symm ζ ≠ ζ'.val) := by
      intro z
      have hzΩ := (hF_sub z.val z.property).1
      have ⟨hz_e, he_sub, he_0, he_sm, he_inv_sm, he_c, he_inv_c⟩ := (hchart_ex z.val hzΩ).choose_spec
      let e := (hchart_ex z.val hzΩ).choose
      have hh_an : AnalyticOnNhd ℂ (Φ ∘ ⇑e.symm) e.target :=
        analyticOnNhd_comp_isothermal hU hf_smooth hf_imm hΩC_open hΩC_sub hΦ_c1 hΦ_J
          he_sub he_inv_sm he_inv_c
      have h0_t : (0 : ℂ) ∈ e.target := he_0 ▸ e.map_source hz_e
      have hne_ev : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), Φ (e.symm ζ) ≠ w₀ := by
        by_contra hnot
        have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), Φ (e.symm ζ) = w₀ := by
          rw [Filter.Frequently]; intro hev; exact hnot (hev.mono fun _ h ↦ h)
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp e.open_target 0 h0_t
        have heq := (hh_an.mono hδ_sub).eqOn_of_preconnected_of_frequently_eq
          analyticOnNhd_const (convex_ball (0 : ℂ) δ).isPreconnected (mem_ball_self hδ) hfreq
        apply hnot_loc_const z.val hzΩ
        filter_upwards [e.open_source.mem_nhds hz_e,
          (he_sm.continuousOn.continuousAt (e.open_source.mem_nhds hz_e)).tendsto.eventually
            (by rw [he_0]; exact Metric.ball_mem_nhds 0 hδ)] with u hu hbu
        rw [(hF_sub z.val z.property).2]
        have h1 : Φ (e.symm (e u)) = w₀ := heq hbu
        rwa [e.left_inv hu] at h1
      have hsep_ev : ∀ᶠ ζ in 𝓝 (0 : ℂ), ∀ z' ∈ F, z' ≠ z.val → e.symm ζ ≠ z' := by
        have hcont : ContinuousAt (⇑e.symm) 0 := he_inv_sm.continuousOn.continuousAt (e.open_target.mem_nhds h0_t)
        have hopen_compl : IsOpen ((↑(F.erase z.val) : Set ℂ)ᶜ) := (F.erase z.val).finite_toSet.isClosed.isOpen_compl
        have hz_in : e.symm 0 ∈ (↑(F.erase z.val) : Set ℂ)ᶜ := by
          rw [← he_0, e.left_inv hz_e]; simp
        filter_upwards [hcont.tendsto.eventually (hopen_compl.mem_nhds hz_in)] with ζ hζ z' hz' hne
        intro heq; apply hζ; rw [heq]; exact Finset.mem_erase.mpr ⟨hne, hz'⟩
      obtain ⟨δ, hδ, hδ_p⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem (e.open_target.mem_nhds h0_t)
          (Filter.inter_mem (eventually_nhdsWithin_iff.mp hne_ev) hsep_ev))
      refine ⟨e, δ / 2, half_pos hδ, hz_e, he_sub, he_0, he_sm, he_inv_sm, he_c, he_inv_c,
        fun ζ hζ ↦ (hδ_p (by rw [mem_ball, dist_zero_right]; rw [mem_closedBall, dist_zero_right] at hζ; linarith)).1,
        fun ζ hζ ↦ (hδ_p (by rw [mem_ball, dist_zero_right]; rw [mem_sphere, dist_zero_right] at hζ; linarith)).2.1
          (by intro h0; rw [h0, mem_sphere, dist_zero_right, norm_zero] at hζ; linarith),
        fun ζ hζ z' hne ↦ (hδ_p (by rw [mem_ball, dist_zero_right] at hζ ⊢; linarith)).2.2
          z'.val z'.property (fun h ↦ hne (Subtype.ext h))⟩
    choose e_z δ_z hδ_pos hez_src hez_sub hez_0 hez_sm hez_ism hez_c hez_ic hcb_t hsph_ne hsep_F using hball_ex
    -- Pick pairwise disjoint open neighborhoods V_z = e_z.symm '' ball 0 r_z ⊆ e_z.symm '' ball 0 (δ_z z)
    have hV_disj : ∃ r_z : ↥F → ℝ, (∀ z, 0 < r_z z ∧ r_z z ≤ δ_z z) ∧
        ∀ z₁ z₂ : ↥F, z₁ ≠ z₂ → Disjoint ((e_z z₁).symm '' ball 0 (r_z z₁)) ((e_z z₂).symm '' ball 0 (r_z z₂)) := by
      let d_min : ℝ := if h : ∃ p : ↥F × ↥F, p.1 ≠ p.2 then
          (Finset.univ.filter (fun p : ↥F × ↥F ↦ p.1 ≠ p.2)).inf'
            (by obtain ⟨p, hp⟩ := h; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)
            (fun p ↦ dist p.1.val p.2.val)
        else 1
      have hd_pos : 0 < d_min := by
        dsimp only [d_min]; split_ifs with h
        · rw [Finset.lt_inf'_iff]; intro p hp
          exact dist_pos.mpr (fun heq ↦ (Finset.mem_filter.mp hp).2 (Subtype.ext heq))
        · exact one_pos
      have hd_le : ∀ z₁ z₂ : ↥F, z₁ ≠ z₂ → d_min ≤ dist z₁.val z₂.val := fun z₁ z₂ hne ↦ by
        dsimp only [d_min]
        rw [dite_eq_left ⟨(z₁, z₂), hne⟩]
        exact Finset.inf'_le (f := fun p : ↥F × ↥F ↦ dist p.1.val p.2.val)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (z₁, z₂), hne⟩)
      have hshrink : ∀ z : ↥F, ∃ r : ℝ, 0 < r ∧ r ≤ δ_z z ∧
          ∀ ζ ∈ ball (0 : ℂ) r, dist ((e_z z).symm ζ) z.val < d_min / 2 := by
        intro z
        have h0_t : (0 : ℂ) ∈ (e_z z).target := hez_0 z ▸ (e_z z).map_source (hez_src z)
        have hcont : ContinuousAt (⇑(e_z z).symm) 0 :=
          (hez_ism z).continuousOn.continuousAt ((e_z z).open_target.mem_nhds h0_t)
        have hev : ∀ᶠ ζ in 𝓝 (0 : ℂ), dist ((e_z z).symm ζ) z.val < d_min / 2 := by
          have := hcont.tendsto.eventually (Metric.ball_mem_nhds ((e_z z).symm 0) (half_pos hd_pos))
          simpa [← hez_0 z, (e_z z).left_inv (hez_src z)] using this
        obtain ⟨r, hr, hr_p⟩ := Metric.eventually_nhds_iff.mp hev
        refine ⟨min (δ_z z) r, lt_min (hδ_pos z) hr, min_le_left _ _, fun ζ hζ ↦
          hr_p ((ball_subset_ball (min_le_right _ _)) hζ)⟩
      choose r_z hrz_pos hrz_le hrz_dist using hshrink
      refine ⟨r_z, fun z ↦ ⟨hrz_pos z, hrz_le z⟩, fun z₁ z₂ hne ↦ ?_⟩
      refine Set.disjoint_left.mpr ?_
      rintro u ⟨ζ₁, hζ₁, rfl⟩ ⟨ζ₂, hζ₂, heq⟩
      have h1 := hrz_dist z₁ ζ₁ hζ₁
      have h2 := hrz_dist z₂ ζ₂ hζ₂
      rw [← heq] at h1
      have htri : dist z₁.val z₂.val ≤ dist ((e_z z₂).symm ζ₂) z₁.val + dist ((e_z z₂).symm ζ₂) z₂.val :=
        dist_triangle_left z₁.val z₂.val ((e_z z₂).symm ζ₂)
      linarith [hd_le z₁ z₂ hne]
    obtain ⟨r_z, hrz_bd, hrz_disj⟩ := hV_disj
    -- Notice: replace δ_z by r_z? Wait: hsph_ne holds on sphere 0 (δ_z z), and Φ ∘ e_z.symm ≠ w₀ on ball 0 (δ_z z) \ {0}!
    -- So simply use U_tot := ⋃ z, e_z.symm '' ball 0 (δ_z z) — wait, for counting, we need U_z pairwise disjoint AND hsph_ne on ∂U_z!
    -- Even better: Φ ∘ e_z.symm ≠ w₀ on closedBall 0 (δ_z z) \ {0}, so hsph_ne holds on sphere 0 (r_z z) too!
    -- Let's just use hV_disj's `d_min / 2` bound directly on `δ_z` by picking `U_z := e_z.symm '' ball 0 (r_z z)`
    -- and noting `ball 0 (r_z z)` contains ALL zeros of `Φ ∘ e_z.symm - w` inside `ball 0 (δ_z z)` for `w` close to `w₀`!
    let V_z : ↥F → Set ℂ := fun z ↦ (e_z z).symm '' ball 0 (r_z z)
    let U_tot : Set ℂ := ⋃ z : ↥F, V_z z
    have hV_open : ∀ z : ↥F, IsOpen (V_z z) := fun z ↦
      (e_z z).symm.isOpen_image_of_subset_source (isOpen_ball)
        ((ball_subset_ball (hrz_bd z).2).trans (ball_subset_closedBall.trans (hcb_t z)))
    have hU_open : IsOpen U_tot := isOpen_iUnion hV_open
    obtain ⟨η₀, hη₀, hη₀_A⟩ := Metric.isOpen_iff.mp
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)) w₀ hw₀
    have hK_diff_cpt : IsCompact ((ΩC ∩ Φ ⁻¹' closedBall w₀ (η₀ / 2)) \ U_tot) :=
      (hproper (closedBall w₀ (η₀ / 2)) (isCompact_closedBall _ _)
        ((closedBall_subset_ball (half_lt_self hη₀)).trans hη₀_A)).diff hU_open
    have hη_ex : ∃ η > 0, η ≤ η₀ / 2 ∧ ∀ z ∈ ΩC, Φ z ∈ ball w₀ η → z ∈ U_tot := by
      rcases ((ΩC ∩ Φ ⁻¹' closedBall w₀ (η₀ / 2)) \ U_tot).eq_empty_or_nonempty with hemp | hne
      · refine ⟨η₀ / 2, half_pos hη₀, le_rfl, fun z hz hzb ↦ ?_⟩
        by_contra hnot
        have : z ∈ (ΩC ∩ Φ ⁻¹' closedBall w₀ (η₀ / 2)) \ U_tot := ⟨⟨hz, ball_subset_closedBall hzb⟩, hnot⟩
        rw [hemp] at this; exact this
      · obtain ⟨z_m, hzm_mem, hzm_min⟩ := hK_diff_cpt.exists_isMinOn hne
          (((hΦ_c1.continuousOn.mono (show (ΩC ∩ Φ ⁻¹' closedBall w₀ (η₀ / 2)) \ U_tot ⊆ ΩC from
            fun z hz ↦ hz.1.1)).sub continuousOn_const).norm)
        have hmin_pos : 0 < ‖Φ z_m - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h0 ↦ by
          let zmF : ↥F := ⟨z_m, (hfib_fin w₀ hw₀).mem_toFinset.mpr ⟨hzm_mem.1.1, h0⟩⟩
          exact hzm_mem.2 (Set.mem_iUnion.mpr ⟨zmF,
            0, mem_ball_self (hrz_bd zmF).1, by rw [← hez_0 zmF, (e_z zmF).left_inv (hez_src zmF)]⟩))
        refine ⟨min (η₀ / 2) ‖Φ z_m - w₀‖, lt_min (half_pos hη₀) hmin_pos, min_le_left _ _, fun z hz hzb ↦ ?_⟩
        by_contra hnot
        have hcb : Φ z ∈ closedBall w₀ (η₀ / 2) :=
          ball_subset_closedBall ((ball_subset_ball (min_le_left _ _)) hzb)
        have hge : ‖Φ z_m - w₀‖ ≤ ‖Φ z - w₀‖ := hzm_min ⟨⟨hz, hcb⟩, hnot⟩
        have hlt : ‖Φ z - w₀‖ < ‖Φ z_m - w₀‖ :=
          (by simpa [Complex.dist_eq] using hzb : ‖Φ z - w₀‖ < min (η₀ / 2) ‖Φ z_m - w₀‖).trans_le (min_le_right _ _)
        linarith
    obtain ⟨η₁, hη₁, _, hη₁_sub⟩ := hη_ex
    -- Also shrink η so no zero of Φ ∘ e_z.symm - w lies in the closed annulus closedBall 0 (δ_z z) \ ball 0 (r_z z)
    have hcount_z : ∀ z : ↥F, ∃ η > 0, ∀ w ∈ ball w₀ η,
        (∑ᶠ ζ ∈ ball (0 : ℂ) (r_z z), analyticOrderNatAt (fun ξ ↦ Φ ((e_z z).symm ξ) - w) ζ) =
          mult z.val := by
      intro z
      have hh_an : AnalyticOnNhd ℂ (Φ ∘ ⇑(e_z z).symm) (e_z z).target :=
        analyticOnNhd_comp_isothermal hU hf_smooth hf_imm hΩC_open hΩC_sub hΦ_c1 hΦ_J
          (hez_sub z) (hez_ism z) (hez_ic z)
      -- Show Φ(e_z.symm ζ) ≠ w₀ for ALL ζ ∈ sphere 0 (r_z z) (in fact closedBall 0 (δ_z z) \ {0}!)
      have hsph_r : ∀ ζ ∈ sphere (0 : ℂ) (r_z z), Φ ((e_z z).symm ζ) ≠ w₀ := by
        intro ζ hζ heq_w
        have hcb_ζ : ζ ∈ closedBall (0 : ℂ) (δ_z z) :=
          closedBall_subset_closedBall (hrz_bd z).2 (sphere_subset_closedBall hζ)
        rcases eq_or_lt_of_le (hrz_bd z).2 with heq_r | hlt_r
        · exact hsph_ne z ζ (by rwa [← heq_r]) heq_w
        · have hb_ζ : ζ ∈ ball (0 : ℂ) (δ_z z) := by
            rw [mem_ball, dist_zero_right]; rw [mem_sphere, dist_zero_right] at hζ; linarith
          have hmem_F : (e_z z).symm ζ ∈ F := (hfib_fin w₀ hw₀).mem_toFinset.mpr
            ⟨hez_sub z ((e_z z).map_target (hcb_t z hcb_ζ)), heq_w⟩
          have heq_z : (e_z z).symm ζ = z.val := by
            by_contra hne_z
            exact hsep_F z ζ hb_ζ ⟨(e_z z).symm ζ, hmem_F⟩ (fun h ↦ hne_z (congrArg Subtype.val h)) rfl
          have hζ0 : ζ = 0 := by
            have := congrArg (e_z z) heq_z
            rwa [(e_z z).right_inv (hcb_t z hcb_ζ), hez_0 z] at this
          rw [hζ0, mem_sphere, dist_zero_right, norm_zero] at hζ; linarith [(hrz_bd z).1]
      have hcb_rt : closedBall (0 : ℂ) (r_z z) ⊆ (e_z z).target :=
        (closedBall_subset_closedBall (hrz_bd z).2).trans (hcb_t z)
      have hev := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
        (l := 𝓝 w₀) (F := fun w ζ ↦ Φ ((e_z z).symm ζ) - w)
        (g := fun ζ ↦ Φ ((e_z z).symm ζ) - w₀)
        ((hh_an.mono hcb_rt).sub analyticOnNhd_const)
        (Filter.Eventually.of_forall fun w ↦ (hh_an.mono hcb_rt).sub analyticOnNhd_const)
        (by
          rw [Metric.tendstoUniformlyOn_iff]
          intro ε hε
          filter_upwards [Metric.ball_mem_nhds w₀ hε] with w hw ζ _
          have hw' : ‖w - w₀‖ < ε := by simpa [Metric.mem_ball, Complex.dist_eq] using hw
          rw [Complex.dist_eq, show (Φ ((e_z z).symm ζ) - w₀) - (Φ ((e_z z).symm ζ) - w) = w - w₀ by ring]
          exact hw')
        (fun ζ hζ ↦ sub_ne_zero.mpr (hsph_r ζ hζ))
      obtain ⟨η, hη, hη_eq⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨η, hη, fun w hw ↦ ?_⟩
      rw [hη_eq hw]
      have hsingle : (∑ᶠ ζ ∈ ball (0 : ℂ) (r_z z), analyticOrderNatAt (fun ξ ↦ Φ ((e_z z).symm ξ) - w₀) ζ) =
          analyticOrderNatAt (fun ξ ↦ Φ ((e_z z).symm ξ) - w₀) 0 := by
        rw [finsum_mem_eq_sum_of_inter_support_eq (t := {0}) (s := ball (0 : ℂ) (r_z z))]
        · simp
        · ext ζ
          simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_inter_iff,
            Function.mem_support, ne_eq]
          constructor
          · rintro ⟨hζ, hne⟩
            by_contra hζ0
            have hz_eq : Φ ((e_z z).symm ζ) = w₀ := by
              by_contra hne_w
              have h0 : analyticOrderAt (fun ξ ↦ Φ ((e_z z).symm ξ) - w₀) ζ = 0 :=
                ((hh_an ζ (hcb_rt (ball_subset_closedBall hζ))).sub (analyticAt_const (v := w₀))).analyticOrderAt_eq_zero.mpr
                  (sub_ne_zero.mpr hne_w)
              exact hne (by simp [analyticOrderNatAt, h0])
            have hb_ζ : ζ ∈ ball (0 : ℂ) (δ_z z) := ball_subset_ball (hrz_bd z).2 hζ
            have hmem_F : (e_z z).symm ζ ∈ F := (hfib_fin w₀ hw₀).mem_toFinset.mpr
              ⟨hez_sub z ((e_z z).map_target (hcb_rt (ball_subset_closedBall hζ))), hz_eq⟩
            have heq_z : (e_z z).symm ζ = z.val := by
              by_contra hne_z
              exact hsep_F z ζ hb_ζ ⟨(e_z z).symm ζ, hmem_F⟩ (fun h ↦ hne_z (congrArg Subtype.val h)) rfl
            exact hζ0 ⟨by
              have := congrArg (e_z z) heq_z
              rwa [(e_z z).right_inv (hcb_rt (ball_subset_closedBall hζ)), hez_0 z] at this, hne⟩
          · rintro ⟨rfl, _⟩
            refine ⟨mem_ball_self (hrz_bd z).1, ?_⟩
            have h0_t : (0 : ℂ) ∈ (e_z z).target := hez_0 z ▸ (e_z z).map_source (hez_src z)
            have hne_top : analyticOrderAt (fun ξ ↦ Φ ((e_z z).symm ξ) - w₀) 0 ≠ ⊤ := by
              intro htop
              have hev' := analyticOrderAt_eq_top.mp htop
              apply hnot_loc_const z.val (hF_sub z.val z.property).1
              filter_upwards [(e_z z).open_source.mem_nhds (hez_src z),
                ((hez_sm z).continuousOn.continuousAt ((e_z z).open_source.mem_nhds (hez_src z))).tendsto.eventually
                  (by rw [hez_0 z]; exact hev')] with u hu h0u
              rw [(hF_sub z.val z.property).2]
              have : Φ ((e_z z).symm (e_z z u)) - w₀ = 0 := h0u
              rwa [(e_z z).left_inv hu, sub_eq_zero] at this
            have hne0 : analyticOrderAt (fun ξ ↦ Φ ((e_z z).symm ξ) - w₀) 0 ≠ 0 :=
              ((hh_an 0 h0_t).sub (analyticAt_const (v := w₀))).analyticOrderAt_ne_zero.mpr (by
                change Φ ((e_z z).symm 0) - w₀ = 0
                conv_lhs => rw [← hez_0 z]
                rw [(e_z z).left_inv (hez_src z), (hF_sub z.val z.property).2, sub_self])
            obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_top
            have hk_ne : k ≠ 0 := fun hk0 ↦ hne0 (by rw [← hk, hk0]; rfl)
            rw [analyticOrderNatAt, ← hk]
            exact hk_ne
      rw [hsingle, ← (hF_sub z.val z.property).2,
        hmult_eq (hF_sub z.val z.property).1 (hez_src z) (hez_sub z) (hez_sm z) (hez_ism z) (hez_c z) (hez_ic z) (hez_src z),
        hez_0 z]
    -- Combine across z ∈ F
    have hη_all : ∃ η > 0, η ≤ η₁ ∧ ∀ z : ↥F, ∀ w ∈ ball w₀ η,
        (∑ᶠ ζ ∈ ball (0 : ℂ) (r_z z), analyticOrderNatAt (fun ξ ↦ Φ ((e_z z).symm ξ) - w) ζ) =
          mult z.val := by
      choose η_z hηz_pos hηz_eq using hcount_z
      by_cases hF_ne : F.Nonempty
      · have : Nonempty ↥F := ⟨⟨hF_ne.choose, hF_ne.choose_spec⟩⟩
        refine ⟨min η₁ (Finset.univ.inf' Finset.univ_nonempty η_z),
          lt_min hη₁ ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun z _ ↦ hηz_pos z), min_le_left _ _,
          fun z w hw ↦ hηz_eq z w (ball_subset_ball ((min_le_right _ _).trans
            (Finset.inf'_le η_z (Finset.mem_univ z))) hw)⟩
      · exact ⟨η₁, hη₁, le_rfl, fun z ↦ absurd ⟨z.val, z.property⟩ hF_ne⟩
    obtain ⟨η, hη, hη_le, hη_cnt⟩ := hη_all
    filter_upwards [Metric.ball_mem_nhds (⟨w₀, hw₀⟩ : ↥A) hη] with ⟨w, hwA⟩ hw
    have hw_ball : w ∈ ball w₀ η := by simpa [Subtype.dist_eq] using hw
    have hw_fib := hfib_fin w hwA
    have hw0_fib := hfib_fin w₀ hw₀
    have hN0_eq : N w₀ = ∑ z : ↥F, mult z.val := by
      dsimp only [N]
      rw [finsum_mem_eq_finite_toFinset_sum mult hw0_fib, Finset.sum_coe_sort F mult]
    have hNw_eq : N w = ∑ z : ↥F, ∑ u ∈ (hw_fib.toFinset.filter (fun u ↦ u ∈ V_z z)), mult u := by
      dsimp only [N]
      rw [finsum_mem_eq_finite_toFinset_sum mult hw_fib]
      have hpart : ∀ u ∈ hw_fib.toFinset, ∃! z : ↥F, u ∈ V_z z := by
        intro u hu
        have hu_mem := hw_fib.mem_toFinset.mp hu
        have hu_U : u ∈ U_tot := hη₁_sub u hu_mem.1 (by
          rw [hu_mem.2]; exact ball_subset_ball hη_le hw_ball)
        obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hu_U
        exact ⟨z, hz, fun z' hz' ↦ by
          by_contra hne; exact Set.disjoint_left.mp (hrz_disj z' z hne) hz' hz⟩
      rw [← Finset.sum_biUnion (fun z₁ _ z₂ _ hne ↦ by
        exact Finset.disjoint_left.mpr fun u hu1 hu2 ↦
          Set.disjoint_left.mp (hrz_disj z₁ z₂ hne) (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2)]
      congr 1; ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hu ↦ by obtain ⟨z, hz, _⟩ := hpart u hu; exact ⟨z, hu, hz⟩,
        fun ⟨_, hu, _⟩ ↦ hu⟩
    rw [hNw_eq, hN0_eq]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← hη_cnt z w hw_ball]
    -- Reindex the finite sum over `u ∈ hw_fib.toFinset ∩ V_z z` via `e_z z` to `ball 0 (r_z z)`!
    let S_u := hw_fib.toFinset.filter (fun u ↦ u ∈ V_z z)
    have hsum_img : ∑ u ∈ S_u, mult u =
        ∑ ζ ∈ S_u.image (e_z z), analyticOrderNatAt (fun ξ ↦ Φ ((e_z z).symm ξ) - w) ζ := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        obtain ⟨_, ⟨ζ, hζ, rfl⟩⟩ := Finset.mem_filter.mp hu
        have hζ_t : ζ ∈ (e_z z).target := (hcb_t z) (ball_subset_closedBall (ball_subset_ball (hrz_bd z).2 hζ))
        have hsrc_u : (e_z z).symm ζ ∈ (e_z z).source := (e_z z).map_target hζ_t
        have hΦu : Φ ((e_z z).symm ζ) = w := (hw_fib.mem_toFinset.mp (Finset.mem_filter.mp hu).1).2
        rw [hmult_eq (hF_sub z.val z.property).1 (hez_src z) (hez_sub z) (hez_sm z) (hez_ism z) (hez_c z) (hez_ic z) hsrc_u,
          hΦu]
      · intro u₁ hu₁ u₂ hu₂ heq
        obtain ⟨_, ⟨ζ₁, hζ₁, rfl⟩⟩ := Finset.mem_filter.mp hu₁
        obtain ⟨_, ⟨ζ₂, hζ₂, rfl⟩⟩ := Finset.mem_filter.mp hu₂
        have ht1 := hcb_t z (ball_subset_closedBall (ball_subset_ball (hrz_bd z).2 hζ₁))
        have ht2 := hcb_t z (ball_subset_closedBall (ball_subset_ball (hrz_bd z).2 hζ₂))
        rw [(e_z z).right_inv ht1, (e_z z).right_inv ht2] at heq
        rw [heq]
    rw [hsum_img]
    have hfin_ζ : {ζ ∈ ball (0 : ℂ) (r_z z) | analyticOrderNatAt (fun ξ ↦ Φ ((e_z z).symm ξ) - w) ζ ≠ 0}.Finite := by
      refine (hw_fib.image (e_z z)).subset fun ζ ⟨hζ, hne⟩ ↦ ?_
      have hζ_t : ζ ∈ (e_z z).target := hcb_t z (ball_subset_closedBall (ball_subset_ball (hrz_bd z).2 hζ))
      have hh_an : AnalyticOnNhd ℂ (Φ ∘ ⇑(e_z z).symm) (e_z z).target :=
        analyticOnNhd_comp_isothermal hU hf_smooth hf_imm hΩC_open hΩC_sub hΦ_c1 hΦ_J
          (hez_sub z) (hez_ism z) (hez_ic z)
      have hΦζ : Φ ((e_z z).symm ζ) = w := by
        by_contra hne_w
        have hg_an : AnalyticAt ℂ (fun ξ ↦ Φ ((e_z z).symm ξ) - w) ζ :=
          (hh_an ζ hζ_t).sub analyticAt_const
        have h0 : analyticOrderAt (fun ξ ↦ Φ ((e_z z).symm ξ) - w) ζ = 0 :=
          hg_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne_w)
        simp [analyticOrderNatAt, h0] at hne
      exact ⟨(e_z z).symm ζ, ⟨hez_sub z ((e_z z).map_target hζ_t), hΦζ⟩, (e_z z).right_inv hζ_t⟩
    symm
    rw [finsum_mem_eq_sum_of_inter_support_eq (t := S_u.image (e_z z)) (s := ball (0 : ℂ) (r_z z))]
    ext ζ
    simp only [Finset.mem_coe, Finset.mem_image, S_u, Finset.mem_filter, Set.mem_inter_iff,
      Function.mem_support, ne_eq]
    constructor
    · rintro ⟨hζ, hne⟩
      have hζ_t : ζ ∈ (e_z z).target := hcb_t z (ball_subset_closedBall (ball_subset_ball (hrz_bd z).2 hζ))
      have hh_an : AnalyticOnNhd ℂ (Φ ∘ ⇑(e_z z).symm) (e_z z).target :=
        analyticOnNhd_comp_isothermal hU hf_smooth hf_imm hΩC_open hΩC_sub hΦ_c1 hΦ_J
          (hez_sub z) (hez_ism z) (hez_ic z)
      have hΦζ : Φ ((e_z z).symm ζ) = w := by
        by_contra hne_w
        have h0 : analyticOrderAt (fun ξ ↦ Φ ((e_z z).symm ξ) - w) ζ = 0 :=
          ((hh_an ζ hζ_t).sub (analyticAt_const (v := w))).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne_w)
        exact hne (by simp [analyticOrderNatAt, h0])
      exact ⟨⟨(e_z z).symm ζ, ⟨hw_fib.mem_toFinset.mpr ⟨hez_sub z ((e_z z).map_target hζ_t), hΦζ⟩,
        ζ, hζ, rfl⟩, (e_z z).right_inv hζ_t⟩, hne⟩
    · rintro ⟨⟨u, ⟨hu, ζ', hζ', rfl⟩, hζ_eq⟩, hne⟩
      have hζ'_t : ζ' ∈ (e_z z).target := hcb_t z (ball_subset_closedBall (ball_subset_ball (hrz_bd z).2 hζ'))
      rw [(e_z z).right_inv hζ'_t] at hζ_eq
      subst hζ_eq
      exact ⟨hζ', hne⟩
  -- Since A is preconnected, N is constant on A, with value N_const ≥ 1.
  have hA_conn : IsPreconnected A := by
    have heq : A = (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) ''
        (Ioo (Real.exp (-M)) 1 ×ˢ (univ : Set ℝ)) := by
      ext w; constructor
      · intro ⟨h1, h2⟩
        refine ⟨(‖w‖, Complex.arg w), ⟨⟨h1, h2⟩, mem_univ _⟩, ?_⟩
        simp only [Complex.polarCoord_symm_apply]
        rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, Complex.norm_mul_exp_arg_mul_I]
      · rintro ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
        simpa [A, Complex.norm_polarCoord_symm, abs_of_pos ((Real.exp_pos (-M)).trans hr.1)] using hr
    rw [heq]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
      (by
        have heq_p : (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) =
            fun p ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
          funext Complex.polarCoord_symm_apply
        rw [heq_p]; fun_prop)
  have hN_const_ex : ∃ N_const : ℕ, 1 ≤ N_const ∧ ∀ w ∈ A, N w = N_const := by
    have hz₀_mem : (r_mid • p2E0) ∈ (annulusOpen ε r₀ : Set P2) := p2_mem_annulusOpen.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (hε.trans hr_mid.1).le,
        show ‖p2E0‖ = 1 by have : ‖p2E0‖ ^ 2 = 1 := by rw [p2_norm_sq_eq']; simp
                           nlinarith [norm_nonneg p2E0], mul_one]
      exact hr_mid
    let w₀ := Φ (p2ToComplex (r_mid • p2E0))
    have hw₀ : w₀ ∈ A := hΦ_maps ⟨r_mid • p2E0, hz₀_mem, rfl⟩
    refine ⟨N w₀, ?_, fun w hw ↦ ?_⟩
    · have hfin := hfib_fin w₀ hw₀
      have hge := Finset.single_le_sum (f := mult) (fun _ _ ↦ Nat.zero_le _)
        (hfin.mem_toFinset.mpr ⟨⟨r_mid • p2E0, hz₀_mem, rfl⟩, rfl⟩)
      have hsum_eq : N w₀ = ∑ z ∈ hfin.toFinset, mult z := by
        dsimp only [N]; rw [finsum_mem_eq_finite_toFinset_sum mult hfin]
      rw [hsum_eq]; exact (hmult_pos _ ⟨r_mid • p2E0, hz₀_mem, rfl⟩).trans hge
    · have : PreconnectedSpace ↥A := isPreconnected_iff_preconnectedSpace.mp hA_conn
      exact hN_loc_const.apply_eq_of_preconnectedSpace ⟨w, hw⟩ ⟨w₀, hw₀⟩
  obtain ⟨N_const, hN_ge1, hN_eq⟩ := hN_const_ex
  -- Compute N_const = 1 using the smooth annular bump `(ρ, ψ)`!
  obtain ⟨ρ, ψ, hρ_cd, hρ_nn, hρ_zero, hρ_int, hψ_cd, hψ_d, hψ_zero, hψ_one⟩ :=
    exists_annular_bump_weight hM
  -- Image integral = N_const * 2π (via countable disjoint cover of Ω' = ΩC \ crit)
  have himg_int : ∫⁻ z in ΩC, ENNReal.ofReal (ρ ‖Φ z‖ * |(fderiv ℝ Φ z).det|) =
      (N_const : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi) := by
    let Ω' : Set ℂ := ΩC \ crit
    have hΩ'_open : IsOpen Ω' := by
      rw [isOpen_iff_mem_nhds]
      intro z ⟨hzΩ, hznc⟩
      have hbij : Bijective (fderiv ℝ Φ z) := by
        by_contra h; exact hznc ⟨hzΩ, h⟩
      let L : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
      have hstrict : HasStrictFDerivAt Φ (L : ℂ →L[ℝ] ℂ) z :=
        (hΦ_sm.contDiffAt (hΩC_open.mem_nhds hzΩ)).hasStrictFDerivAt (f' := (L : ℂ →L[ℝ] ℂ))
          ((hΦ_sm.contDiffAt (hΩC_open.mem_nhds hzΩ)).differentiableAt (by simp)).hasFDerivAt (by simp)
      let hloc := hstrict.toOpenPartialHomeomorph Φ
      have hz_src : z ∈ hloc.source := hstrict.mem_toOpenPartialHomeomorph_source
      have hdet_ne_z : (fderiv ℝ Φ z).det ≠ 0 := by
        intro h0
        have heq_m := LinearEquiv.isUnit_det (LinearEquiv.ofBijective (fderiv ℝ Φ z).toLinearMap hbij)
          Complex.basisOneI Complex.basisOneI
        rw [LinearMap.det_toMatrix] at heq_m
        exact (isUnit_iff_ne_zero.mp heq_m) h0
      have hcont_det : Continuous (fun T : ℂ →L[ℝ] ℂ ↦ T.det) := by
        have heq_d : (fun T : ℂ →L[ℝ] ℂ ↦ T.det) =
            fun T ↦ (T 1).re * (T Complex.I).im - (T Complex.I).re * (T 1).im := by
          ext T
          change LinearMap.det T.toLinearMap = _
          rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
          simp [LinearMap.toMatrix_apply, Complex.basisOneI]
        rw [heq_d]; fun_prop
      filter_upwards [hΩC_open.mem_nhds hzΩ, hloc.open_source.mem_nhds hz_src,
        (hcont_det.continuousAt.comp ((hΦ_sm.fderiv_of_isOpen hΩC_open (m := (0 : ℕ∞ω)) (by simp)).continuousOn.continuousAt
          (hΩC_open.mem_nhds hzΩ))).tendsto.eventually (isOpen_compl_singleton.mem_nhds hdet_ne_z)] with u huΩ _ hdet_ne
      refine ⟨huΩ, fun ⟨_, hnb⟩ ↦ hnb ?_⟩
      have hinj : Injective (fderiv ℝ Φ u) := by
        intro v₁ v₂ hv
        by_contra hne
        have hmem : v₁ - v₂ ∈ LinearMap.ker (fderiv ℝ Φ u).toLinearMap := by
          simp [LinearMap.mem_ker, map_sub, hv]
        have hker : LinearMap.ker (fderiv ℝ Φ u).toLinearMap ≠ ⊥ := fun hb ↦
          hne (sub_eq_zero.mp (by rwa [hb, Submodule.mem_bot] at hmem))
        exact hdet_ne (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker)
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hΩ'_ae : (Ω' : Set ℂ) =ᵐ[volume] ΩC := by
      have hsub_ae : Ω' ⊆ ΩC := sdiff_subset
      have hdiff_eq : ΩC \ Ω' = crit := by
        ext z; simp only [Ω', Set.mem_sdiff, not_and, not_not]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (h2 h1).2⟩, fun hc ↦ ⟨hc.1, fun _ ↦ hc⟩⟩
      exact (ae_eq_set.mpr ⟨by rw [hdiff_eq]; exact hcrit_null,
        by rw [Set.sdiff_eq_empty.mpr hsub_ae]; simp⟩ : ΩC =ᵐ[volume] Ω').symm
    -- Cover Ω' by countably many open partial homeomorphisms on which Φ is a local diffeomorphism
    have hloc_ex : ∀ z : ↥Ω', ∃ e : OpenPartialHomeomorph ℂ ℂ,
        z.val ∈ e.source ∧ e.source ⊆ Ω' ∧ ∀ u ∈ e.source, e u = Φ u := by
      intro ⟨z, hzΩ, hznc⟩
      have hbij : Bijective (fderiv ℝ Φ z) := by by_contra h; exact hznc ⟨hzΩ, h⟩
      let L : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
      have hstrict : HasStrictFDerivAt Φ (L : ℂ →L[ℝ] ℂ) z :=
        (hΦ_sm.contDiffAt (hΩC_open.mem_nhds hzΩ)).hasStrictFDerivAt (f' := (L : ℂ →L[ℝ] ℂ))
          ((hΦ_sm.contDiffAt (hΩC_open.mem_nhds hzΩ)).differentiableAt (by simp)).hasFDerivAt (by simp)
      let e₀ := hstrict.toOpenPartialHomeomorph Φ
      refine ⟨e₀.restr Ω', ⟨hstrict.mem_toOpenPartialHomeomorph_source, hΩ'_open.interior_eq.symm ▸ ⟨hzΩ, hznc⟩⟩,
        fun u hu ↦ interior_subset hu.2, fun u _ ↦ rfl⟩
    choose e_loc he_src he_sub he_eq using hloc_ex
    have hcov_ex : ∃ (S : Set ↥Ω'), S.Countable ∧ Ω' = ⋃ z ∈ S, (e_loc z).source := by
      have h := TopologicalSpace.isOpen_iUnion_countable (fun z : ↥Ω' ↦ (e_loc z).source)
        (fun z ↦ (e_loc z).open_source)
      obtain ⟨S, hSc, hSeq⟩ := h
      refine ⟨S, hSc, ?_⟩
      ext u; constructor
      · intro hu
        have : u ∈ ⋃ z : ↥Ω', (e_loc z).source := Set.mem_iUnion.mpr ⟨⟨u, hu⟩, he_src ⟨u, hu⟩⟩
        rw [← hSeq] at this; exact this
      · intro hu
        rw [hSeq] at hu
        obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hu
        exact he_sub z hz
    obtain ⟨S, hS_cnt, hS_eq⟩ := hcov_ex
    rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
    · -- Impossible since Ω' has positive measure (crit is countable, ΩC is nonempty open)
      exfalso
      have hΩ'_emp : Ω' = ∅ := by rw [hS_eq, hS_emp]; simp
      have hΩC_null : volume ΩC = 0 := by
        rw [← measure_congr hΩ'_ae, hΩ'_emp, measure_empty]
      have hz0 : p2ToComplex (r_mid • p2E0) ∈ ΩC := ⟨r_mid • p2E0, p2_mem_annulusOpen.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg (hε.trans hr_mid.1).le,
          show ‖p2E0‖ = 1 by have : ‖p2E0‖ ^ 2 = 1 := by rw [p2_norm_sq_eq']; simp
                             nlinarith [norm_nonneg p2E0], mul_one]; exact hr_mid, rfl⟩
      exact (hΩC_open.measure_pos volume ⟨_, hz0⟩).ne' hΩC_null
    -- Enumerate S by `en : ℕ → ↥Ω'` and disjointify `B n := (e_loc (en n)).source \ ⋃ k < n, (e_loc (en k)).source`
    obtain ⟨en, hen_range⟩ := hS_cnt.exists_eq_range hS_ne
    let U_n : ℕ → Set ℂ := fun n ↦ (e_loc (en n)).source
    let B : ℕ → Set ℂ := fun n ↦ U_n n \ ⋃ k < n, U_n k
    have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
      (e_loc (en n)).open_source.measurableSet.diff
        (MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ (e_loc (en k)).open_source.measurableSet)
    have hB_disj : Pairwise (Disjoint on B) := by
      intro m n hmn
      refine Set.disjoint_left.mpr fun u hm hn ↦ ?_
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · exact hn.2 (Set.mem_iUnion₂.mpr ⟨m, hlt, hm.1⟩)
      · exact hm.2 (Set.mem_iUnion₂.mpr ⟨n, hgt, hn.1⟩)
    have hB_union : ⋃ n, B n = Ω' := by
      ext u; constructor
      · rintro ⟨_, ⟨n, rfl⟩, hu⟩
        exact he_sub (en n) hu.1
      · intro hu
        have hmem : u ∈ ⋃ z ∈ S, (e_loc z).source := by rwa [← hS_eq]
        rw [hen_range] at hmem
        obtain ⟨_, ⟨n₀, rfl⟩, hn₀⟩ := Set.mem_iUnion₂.mp hmem
        let hex : ∃ n, u ∈ U_n n := ⟨n₀, hn₀⟩
        let m := Nat.find hex
        exact Set.mem_iUnion.mpr ⟨m, Nat.find_spec hex, fun h ↦ by
          obtain ⟨k, hk, hku⟩ := Set.mem_iUnion₂.mp h
          exact Nat.find_min hex hk hku⟩
    have hB_img_meas : ∀ n, MeasurableSet (Φ '' B n) := fun n ↦ by
      have heq_img : Φ '' B n = (e_loc (en n)).target ∩ (e_loc (en n)).symm ⁻¹' B n := by
        ext w; constructor
        · rintro ⟨u, hu, rfl⟩
          rw [← he_eq (en n) u hu.1]
          exact ⟨(e_loc (en n)).map_source hu.1, by
            show (e_loc (en n)).symm ((e_loc (en n)) u) ∈ B n
            rwa [(e_loc (en n)).left_inv hu.1]⟩
        · rintro ⟨hwt, hwb⟩
          exact ⟨(e_loc (en n)).symm w, hwb, by
            rw [← he_eq (en n) _ hwb.1, (e_loc (en n)).right_inv hwt]⟩
      rw [heq_img]
      have ht_m : MeasurableSet (e_loc (en n)).target := (e_loc (en n)).open_target.measurableSet
      have heq_sub : (e_loc (en n)).target ∩ (e_loc (en n)).symm ⁻¹' B n =
          Subtype.val '' ((e_loc (en n)).target.domRestrict (e_loc (en n)).symm ⁻¹' B n) := by
        ext w; constructor
        · rintro ⟨hw, hb⟩; exact ⟨⟨w, hw⟩, hb, rfl⟩
        · rintro ⟨⟨w, hw⟩, hb, rfl⟩; exact ⟨hw, hb⟩
      rw [heq_sub]
      exact (MeasurableEmbedding.subtype_coe ht_m).measurableSet_image.mpr
        ((continuousOn_iff_continuous_domRestrict.mp (e_loc (en n)).continuousOn_invFun).measurable (hB_meas n))
    have hf_meas : Measurable (fun w : ℂ ↦ ENNReal.ofReal (ρ ‖w‖)) :=
      (ENNReal.continuous_ofReal.comp (hρ_cd.continuous.comp continuous_norm)).measurable
    calc ∫⁻ z in ΩC, ENNReal.ofReal (ρ ‖Φ z‖ * |(fderiv ℝ Φ z).det|)
        = ∫⁻ z in Ω', ENNReal.ofReal (ρ ‖Φ z‖ * |(fderiv ℝ Φ z).det|) :=
          setLIntegral_congr hΩ'_ae.symm
      _ = ∫⁻ z in ⋃ n, B n, ENNReal.ofReal (ρ ‖Φ z‖ * |(fderiv ℝ Φ z).det|) := by rw [hB_union]
      _ = ∑' n, ∫⁻ z in B n, ENNReal.ofReal (ρ ‖Φ z‖ * |(fderiv ℝ Φ z).det|) :=
          lintegral_iUnion hB_meas hB_disj _
      _ = ∑' n, ∫⁻ w in Φ '' B n, ENNReal.ofReal (ρ ‖w‖) := by
          refine tsum_congr fun n ↦ ?_
          have hinj_n : InjOn Φ (B n) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
            have := congrArg (e_loc (en n)).symm (by rwa [he_eq (en n) u₁ hu₁.1, he_eq (en n) u₂ hu₂.1] : e_loc (en n) u₁ = e_loc (en n) u₂)
            rwa [(e_loc (en n)).left_inv hu₁.1, (e_loc (en n)).left_inv hu₂.1] at this
          have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
            (hB_meas n)
            (fun u hu ↦ ((hΦ_sm.contDiffAt (hΩC_open.mem_nhds (he_sub (en n) hu.1).1)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
            hinj_n (fun w ↦ ENNReal.ofReal (ρ ‖w‖))
          rw [hjac]
          refine setLIntegral_congr_fun (hB_meas n) fun u _ ↦ ?_
          rw [ENNReal.ofReal_mul (hρ_nn _), mul_comm]
      _ = ∑' n, ∫⁻ w in A, (Φ '' B n).indicator (fun w ↦ ENNReal.ofReal (ρ ‖w‖)) w := by
          refine tsum_congr fun n ↦ ?_
          rw [lintegral_indicator (hB_img_meas n), Measure.restrict_restrict (hB_img_meas n),
            inter_eq_left.mpr (by rintro _ ⟨u, hu, rfl⟩; exact hΦ_maps (he_sub (en n) hu.1).1)]
      _ = ∫⁻ w in A, ∑' n, (Φ '' B n).indicator (fun w ↦ ENNReal.ofReal (ρ ‖w‖)) w := by
          rw [lintegral_tsum fun n ↦ (hf_meas.indicator (hB_img_meas n)).aemeasurable]
      _ = ∫⁻ w in A, (N_const : ℝ≥0∞) * ENNReal.ofReal (ρ ‖w‖) := by
          have hA_ae : (A \ Φ '' crit : Set ℂ) =ᵐ[volume] A :=
            ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset]; simp,
              by rw [Set.sdiff_sdiff_right_self]; exact measure_mono_null inter_subset_right hcrit_img_null⟩
          rw [setLIntegral_congr hA_ae.symm]
          refine (setLIntegral_congr_fun
            (((isOpen_lt continuous_const continuous_norm).inter
              (isOpen_lt continuous_norm continuous_const)).measurableSet.diff
              ((hcrit_count.image Φ).measurableSet)) fun w ⟨hwA, hwnot⟩ ↦ ?_).trans
            (setLIntegral_congr hA_ae)
          have hfin := hfib_fin w hwA
          have hcard : Nat.card ↥(ΩC ∩ Φ ⁻¹' {w}) = N_const := by
            have h1 := hN_eq w hwA
            dsimp only [N] at h1
            rw [finsum_mem_eq_finite_toFinset_sum mult hfin] at h1
            have hall1 : ∀ z ∈ hfin.toFinset, mult z = 1 := fun z hz ↦ by
              have ⟨hzΩ, hzw⟩ := hfin.mem_toFinset.mp hz
              have hnc : ¬ z ∈ crit := fun hc ↦ hwnot ⟨z, hc, hzw⟩
              have hbij : Bijective (fderiv ℝ Φ z) := by by_contra h; exact hnc ⟨hzΩ, h⟩
              exact (hmult_one_iff z hzΩ).mpr hbij
            rw [Finset.sum_congr rfl hall1, Finset.sum_const, smul_eq_mul, mul_one] at h1
            rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
            exact h1
          have hsum_ind : ∑' n, (Φ '' B n).indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)) w = (N_const : ℝ≥0∞) := by
            let idx : Set ℕ := {n | w ∈ Φ '' B n}
            have hbij_idx : ∃ e : ↥idx ≃ ↥(ΩC ∩ Φ ⁻¹' {w}), True := by
              have hto : ∀ n : ↥idx, ∃ z ∈ ΩC ∩ Φ ⁻¹' {w}, z ∈ B n.val := by
                intro ⟨n, u, hu, hwu⟩
                exact ⟨u, ⟨(he_sub (en n) hu.1).1, hwu⟩, hu⟩
              choose g hg_mem hg_B using hto
              refine ⟨Equiv.ofBijective (fun n ↦ ⟨g n, hg_mem n⟩) ⟨?_, ?_⟩, trivial⟩
              · intro n₁ n₂ heq
                have : g n₁ = g n₂ := congrArg Subtype.val heq
                by_contra hne
                exact Set.disjoint_left.mp (hB_disj (fun h ↦ hne (Subtype.ext h)))
                  (hg_B n₁) (this ▸ hg_B n₂)
              · intro ⟨z, hzΩ, hzw⟩
                have hz' : z ∈ Ω' := ⟨hzΩ, fun hc ↦ hwnot ⟨z, hc, hzw⟩⟩
                rw [← hB_union] at hz'
                obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz'
                have hni : n ∈ idx := ⟨z, hn, hzw⟩
                refine ⟨⟨n, hni⟩, Subtype.ext ?_⟩
                have h1 : g ⟨n, hni⟩ ∈ B n := hg_B ⟨n, hni⟩
                have h2 : Φ (g ⟨n, hni⟩) = Φ z := (hg_mem ⟨n, hni⟩).2.trans hzw.symm
                have := congrArg (e_loc (en n)).symm (by rwa [he_eq (en n) _ h1.1, he_eq (en n) _ hn.1] : e_loc (en n) (g ⟨n, hni⟩) = e_loc (en n) z)
                rwa [(e_loc (en n)).left_inv h1.1, (e_loc (en n)).left_inv hn.1] at this
            obtain ⟨e_bi, _⟩ := hbij_idx
            have hidx_fin : idx.Finite := by
              have : Finite ↥(ΩC ∩ Φ ⁻¹' {w}) := hfin.to_subtype
              have : Finite ↥idx := Finite.of_equiv _ e_bi.symm
              exact Set.toFinite idx
            rw [tsum_eq_sum (s := hidx_fin.toFinset) fun n hn ↦ by
              have : w ∉ Φ '' B n := fun h ↦ hn (hidx_fin.mem_toFinset.mpr h)
              simp [this]]
            rw [Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem (show w ∈ Φ '' B n from hidx_fin.mem_toFinset.mp hn) (fun _ ↦ (1 : ℝ≥0∞)),
              Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1
            have : hidx_fin.toFinset.card = Nat.card ↥idx := by
              rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hidx_fin]
            rw [this, Nat.card_congr e_bi, hcard]
          calc ∑' n, (Φ '' B n).indicator (fun w ↦ ENNReal.ofReal (ρ ‖w‖)) w
              = ∑' n, (Φ '' B n).indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)) w * ENNReal.ofReal (ρ ‖w‖) :=
                tsum_congr fun n ↦ by by_cases h : w ∈ Φ '' B n <;> simp [h]
            _ = (∑' n, (Φ '' B n).indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)) w) * ENNReal.ofReal (ρ ‖w‖) :=
                ENNReal.tsum_mul_right
            _ = (N_const : ℝ≥0∞) * ENNReal.ofReal (ρ ‖w‖) := by rw [hsum_ind]
      _ = (N_const : ℝ≥0∞) * ∫⁻ w in A, ENNReal.ofReal (ρ ‖w‖) :=
          lintegral_const_mul (N_const : ℝ≥0∞) hf_meas
      _ = (N_const : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi) := by
          congr 1
          have hA_meas : MeasurableSet A :=
            ((isOpen_lt continuous_const continuous_norm).inter
              (isOpen_lt continuous_norm continuous_const)).measurableSet
          rw [← lintegral_indicator hA_meas, ← Complex.lintegral_comp_polarCoord_symm]
          let hP : ℝ × ℝ → ℝ≥0∞ :=
            (Ioo (Real.exp (-M)) 1 ×ˢ Ioo (-Real.pi) Real.pi).indicator
              fun p ↦ ENNReal.ofReal (p.1 * ρ p.1)
          have heq_p : ∀ p ∈ polarCoord.target,
              ENNReal.ofReal p.1 • A.indicator (fun w ↦ ENNReal.ofReal (ρ ‖w‖)) (Complex.polarCoord.symm p) =
                hP p := by
            rintro ⟨r, θ⟩ ⟨hr_pos, hθ⟩
            have hnorm_p : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
              rw [Complex.norm_polarCoord_symm, abs_of_pos hr_pos]
            by_cases hr : r ∈ Ioo (Real.exp (-M)) 1
            · have hp_mem : (r, θ) ∈ Ioo (Real.exp (-M)) 1 ×ˢ Ioo (-Real.pi) Real.pi := ⟨hr, hθ⟩
              have ha_mem : Complex.polarCoord.symm (r, θ) ∈ A := by
                show Real.exp (-M) < ‖Complex.polarCoord.symm (r, θ)‖ ∧ ‖Complex.polarCoord.symm (r, θ)‖ < 1
                rwa [hnorm_p]
              dsimp only [hP]
              rw [Set.indicator_of_mem hp_mem, Set.indicator_of_mem ha_mem,
                hnorm_p, smul_eq_mul, ← ENNReal.ofReal_mul hr_pos.le]
            · have hp_nmem : (r, θ) ∉ Ioo (Real.exp (-M)) 1 ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hr h.1
              have ha_nmem : Complex.polarCoord.symm (r, θ) ∉ A := by
                show ¬ (Real.exp (-M) < ‖Complex.polarCoord.symm (r, θ)‖ ∧ ‖Complex.polarCoord.symm (r, θ)‖ < 1)
                rwa [hnorm_p]
              dsimp only [hP]
              rw [Set.indicator_of_notMem hp_nmem, Set.indicator_of_notMem ha_nmem, smul_zero]
          rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet heq_p,
            lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
            Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo),
            inter_eq_left.mpr (fun ⟨r, θ⟩ ⟨hr, hθ⟩ ↦ ⟨(Real.exp_pos (-M)).trans hr.1, hθ⟩),
            show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
            ← Measure.prod_restrict,
            MeasureTheory.lintegral_prod _ (by
              exact (ENNReal.continuous_ofReal.comp (continuous_fst.mul (hρ_cd.continuous.comp continuous_fst))).measurable.aemeasurable)]
          have hinner : ∀ r ∈ Ioo (Real.exp (-M)) 1,
              ∫⁻ _ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (r * ρ r) =
                ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (ρ r * r) := fun r _ ↦ by
            rw [setLIntegral_const, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
              mul_comm r (ρ r), mul_comm]
          rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
            lintegral_const_mul (ENNReal.ofReal (2 * Real.pi))
              (show Measurable (fun r : ℝ ↦ ENNReal.ofReal (ρ r * r)) from
                (ENNReal.continuous_ofReal.comp (hρ_cd.continuous.mul continuous_id)).measurable),
            ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
              (f := fun r : ℝ ↦ ρ r * r)
              (((hρ_cd.continuous.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
              ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun r hr ↦
                mul_nonneg (hρ_nn r) ((Real.exp_pos (-M)).trans hr.1).le)),
            MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hM)).le,
            hρ_int, ENNReal.ofReal_one, mul_one]
  -- Domain integral = 2π (via compact-support IBP + setIntegral_radial_mul_fluxAt')
  have hdom_int : ∫⁻ z in ΩC, ENNReal.ofReal (ρ ‖Φ z‖ * |(fderiv ℝ Φ z).det|) =
      ENNReal.ofReal (2 * Real.pi) := by
    have hmp := p2ToComplex.measurePreserving
    have hdom_p2 : ∫⁻ z in ΩC, ENNReal.ofReal (ρ ‖Φ z‖ * |(fderiv ℝ Φ z).det|) =
        ∫⁻ x in (annulusOpen ε r₀ : Set P2),
          ENNReal.ofReal (matrixBilinearForm (a x) (∇ (fun y ↦ ψ (v y)) x) (∇ v x)) := by
      have h1 : ΩC = p2ToComplex '' (annulusOpen ε r₀ : Set P2) := rfl
      rw [h1, ← hmp.setLIntegral_comp_preimage_emb p2ToComplex.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
      have hpre : p2ToComplex ⁻¹' (p2ToComplex '' (annulusOpen ε r₀ : Set P2)) = (annulusOpen ε r₀ : Set P2) :=
        p2ToComplex.injective.preimage_image _
      rw [hpre]
      refine setLIntegral_congr_fun (annulusOpen ε r₀).isOpen.measurableSet fun x hx ↦ ?_
      have hdet := hΦ_det (p2ToComplex x) ⟨x, hx, rfl⟩
      rw [p2ToComplex.symm_apply_apply] at hdet
      rw [hdet, (hΦ_norm_ne (p2ToComplex x) ⟨x, hx, rfl⟩).1, p2ToComplex.symm_apply_apply]
      have hgr_comp : ∇ (fun y ↦ ψ (v y)) x = (ρ (Real.exp (-v x)) * Real.exp (-2 * v x)) • ∇ v x := by
        have hcomp := (hψ_d (v x)).comp_hasFDerivAt x
          ((hv_cd.contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
        ext i
        rw [show (∇ (fun y ↦ ψ (v y)) x) i = fderiv ℝ (ψ ∘ v) x (EuclideanSpace.single i 1) by
          fin_cases i
          · exact p2_gradient_apply_0' _ x
          · exact p2_gradient_apply_1' _ x, hcomp.fderiv,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          show (∇ v x) i = fderiv ℝ v x (EuclideanSpace.single i 1) by
            fin_cases i
            · exact p2_gradient_apply_0' _ x
            · exact p2_gradient_apply_1' _ x]
        simp [smul_eq_mul]
      rw [hgr_comp, matrixBilinearForm_apply, matrixBilinearForm_apply]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, a]
      ring
    rw [hdom_p2]
    -- Choose r₁_c, r₂_c with ε < r₁_c < r₂_c < r₀ such that v > -log s₁ on |x| ≤ r₁_c and v < -log s₃ on |x| ≥ r₂_c
    let s₁ := (3 * Real.exp (-M) + 1) / 4
    let s₃ := (Real.exp (-M) + 3) / 4
    have hs₁_lt1 : s₁ < 1 := by dsimp [s₁]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hM)]
    have hs₁_gt : Real.exp (-M) < s₁ := by dsimp [s₁]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hM)]
    have hs₃_gt : 0 < s₃ := by dsimp [s₃]; linarith [Real.exp_pos (-M)]
    have hs₃_lt1 : s₃ < 1 := by dsimp [s₃]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hM)]
    have hlog1_lt : -Real.log s₁ < M := by
      have : -M < Real.log s₁ := by rw [← Real.exp_lt_exp, Real.exp_log (lt_trans (Real.exp_pos _) hs₁_gt)]; exact hs₁_gt
      linarith
    have hlog3_pos : 0 < -Real.log s₃ := by linarith [Real.log_neg hs₃_gt hs₃_lt1]
    have hr1_ex : ∃ r₁_c : ℝ, ε < r₁_c ∧ r₁_c < r_mid ∧
        ∀ x ∈ (annulusOpen ε r₀ : Set P2), ‖x‖ ≤ r₁_c → -Real.log s₁ ≤ v x := by
      by_contra hnot; push Not at hnot
      have hseq : ∀ n : ℕ, ∃ x ∈ (annulusOpen ε r₀ : Set P2),
          ‖x‖ ≤ ε + (r_mid - ε) / ((n : ℝ) + 2) ∧ v x < -Real.log s₁ := fun n ↦
        hnot (ε + (r_mid - ε) / ((n : ℝ) + 2))
          (by linarith [div_pos (sub_pos.mpr hr_mid.1) (by positivity : (0 : ℝ) < (n : ℝ) + 2)])
          (by have : (r_mid - ε) / ((n : ℝ) + 2) < r_mid - ε := by rw [div_lt_iff₀ (by positivity)]; have := Nat.cast_nonneg (α := ℝ) n; nlinarith [hr_mid.1]
              linarith)
      choose seq hseqΩ hseqn hseqv using hseq
      have hcpt := isCompact_closedBall (0 : P2) r_mid
      obtain ⟨x_lim, _, φ, hφ_mono, hφ_lim⟩ := hcpt.tendsto_subseq fun n ↦
        by rw [Metric.mem_closedBall, dist_zero_right]
           have : (r_mid - ε) / ((n : ℝ) + 2) < r_mid - ε := by rw [div_lt_iff₀ (by positivity)]; have := Nat.cast_nonneg (α := ℝ) n; nlinarith [hr_mid.1]
           linarith [hseqn n]
      have hnorm_eq : ‖x_lim‖ = ε := by
        have h1 : Tendsto (fun n ↦ ‖seq (φ n)‖) atTop (𝓝 ‖x_lim‖) := hφ_lim.norm
        have h2 : Tendsto (fun n ↦ ε + (r_mid - ε) / ((φ n : ℝ) + 2)) atTop (𝓝 ε) := by
          have ht0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).comp hφ_mono.tendsto_atTop
          have ht0' : Tendsto (fun n ↦ (1 : ℝ) / ((φ n : ℝ) + 2)) atTop (𝓝 0) :=
            ht0.congr fun n ↦ by dsimp [Function.comp_def]; push_cast; ring_nf
          simpa [div_eq_mul_inv] using (ht0'.const_mul (r_mid - ε)).const_add ε
        exact le_antisymm (le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun n ↦ hseqn (φ n)))
          (ge_of_tendsto h1 (Filter.Eventually.of_forall fun n ↦ (p2_mem_annulusOpen.mp (hseqΩ (φ n))).1.le))
      have hlim_v := (hv_in x_lim (by rwa [Metric.mem_sphere, dist_zero_right])).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim (Filter.Eventually.of_forall fun n ↦ hseqΩ (φ n)))
      have hle : M ≤ -Real.log s₁ := le_of_tendsto hlim_v (Filter.Eventually.of_forall fun n ↦ (hseqv (φ n)).le)
      linarith
    have hr2_ex : ∃ r₂_c : ℝ, r_mid < r₂_c ∧ r₂_c < r₀ ∧
        ∀ x ∈ (annulusOpen ε r₀ : Set P2), r₂_c ≤ ‖x‖ → v x ≤ -Real.log s₃ := by
      by_contra hnot; push Not at hnot
      have hseq : ∀ n : ℕ, ∃ x ∈ (annulusOpen ε r₀ : Set P2),
          r₀ - (r₀ - r_mid) / ((n : ℝ) + 2) ≤ ‖x‖ ∧ -Real.log s₃ < v x := fun n ↦
        hnot (r₀ - (r₀ - r_mid) / ((n : ℝ) + 2))
          (by have : (r₀ - r_mid) / ((n : ℝ) + 2) < r₀ - r_mid := by rw [div_lt_iff₀ (by positivity)]; have := Nat.cast_nonneg (α := ℝ) n; nlinarith [hr_mid.2]
              linarith)
          (by linarith [div_pos (sub_pos.mpr hr_mid.2) (by positivity : (0 : ℝ) < (n : ℝ) + 2)])
      choose seq hseqΩ hseqn hseqv using hseq
      obtain ⟨x_lim, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : P2) r₀).tendsto_subseq fun n ↦
        by rw [Metric.mem_closedBall, dist_zero_right]; exact (p2_mem_annulusOpen.mp (hseqΩ n)).2.le
      have hnorm_eq : ‖x_lim‖ = r₀ := by
        have h1 : Tendsto (fun n ↦ ‖seq (φ n)‖) atTop (𝓝 ‖x_lim‖) := hφ_lim.norm
        have h2 : Tendsto (fun n ↦ r₀ - (r₀ - r_mid) / ((φ n : ℝ) + 2)) atTop (𝓝 r₀) := by
          have ht0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).comp hφ_mono.tendsto_atTop
          have ht0' : Tendsto (fun n ↦ (1 : ℝ) / ((φ n : ℝ) + 2)) atTop (𝓝 0) :=
            ht0.congr fun n ↦ by dsimp [Function.comp_def]; push_cast; ring_nf
          simpa [div_eq_mul_inv] using (tendsto_const_nhds.sub (ht0'.const_mul (r₀ - r_mid)))
        exact le_antisymm (le_of_tendsto h1 (Filter.Eventually.of_forall fun n ↦ (p2_mem_annulusOpen.mp (hseqΩ (φ n))).2.le))
          (le_of_tendsto_of_tendsto h2 h1 (Filter.Eventually.of_forall fun n ↦ hseqn (φ n)))
      have hlim_v := (hv_out x_lim (by rwa [Metric.mem_sphere, dist_zero_right])).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim (Filter.Eventually.of_forall fun n ↦ hseqΩ (φ n)))
      have hge : -Real.log s₃ ≤ 0 := ge_of_tendsto hlim_v (Filter.Eventually.of_forall fun n ↦ (hseqv (φ n)).le)
      linarith
    obtain ⟨r₁_c, hr1_gt, hr1_lt, hr1_v⟩ := hr1_ex
    obtain ⟨r₂_c, hr2_gt, hr2_lt, hr2_v⟩ := hr2_ex
    let η : ℝ → ℝ := fun r ↦ Real.smoothTransition ((r₂_c - r) / (r₂_c - r₁_c))
    have hη_cd : ContDiff ℝ 1 η :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).comp ((contDiff_const.sub contDiff_id).div_const _))
    have hη_1 : ∀ r, r ≤ r₁_c → η r = 1 := fun r hr ↦
      Real.smoothTransition.one_of_one_le (by rw [one_le_div (by linarith)]; linarith)
    have hη_0 : ∀ r, r₂_c ≤ r → η r = 0 := fun r hr ↦
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have ha_c1 : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) (annulusOpen ε r₀ : Set P2) := fun i j ↦
      (((contDiffOn_pb_and_hodgeMatrix hU hf_smooth hf_imm).2.2.2.2.2 i j).mono hsub).of_le (by simp)
    have hv_c2 : ContDiffOn ℝ 2 v (annulusOpen ε r₀ : Set P2) := hv_cd.of_le (by simp)
    have hφ_ibp : ∫ x in (annulusOpen ε r₀ : Set P2),
        matrixBilinearForm (a x) (∇ (fun y ↦ ψ (v y) - η ‖y‖) x) (∇ v x) = 0 := by
      refine setIntegral_bilin_eq_zero_of_compact_support hε.le hr1_gt (hr1_lt.trans hr2_gt) hr2_lt
        ha_c1 hv_c2 hdiv ?_ ?_
      · refine ((hψ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp_contDiffOn (hv_cd.of_le (by simp))).sub ?_
        have hnorm_cd : ContDiffOn ℝ 1 (fun y : P2 ↦ ‖y‖) (annulusOpen ε r₀ : Set P2) := fun y hy ↦
          have hy_ne : y ≠ 0 := by intro h0; have h1 := (p2_mem_annulusOpen.mp hy).1; rw [h0, norm_zero] at h1; linarith
          ((contDiffAt_norm ℝ hy_ne).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ⊤)).contDiffWithinAt
        exact hη_cd.comp_contDiffOn hnorm_cd
      · intro x hx hbd
        rcases hbd with hle | hge
        · rw [hψ_one (v x) (hr1_v x hx hle), hη_1 ‖x‖ hle, sub_self]
        · rw [hψ_zero (v x) (hr2_v x hx hge), hη_0 ‖x‖ hge, sub_self]
    have hrad_val := setIntegral_radial_mul_fluxAt' hε (hr1_gt.trans (hr1_lt.trans (hr2_gt.trans hr2_lt)))
      ha_c1 hv_c2 hη_cd hr1_gt (hr1_lt.trans hr2_gt) hr2_lt
      (fun t ht ↦ by rw [hη_1 t ht, hη_1 r₁_c le_rfl])
      (fun t ht ↦ by rw [hη_0 t ht, hη_0 r₂_c le_rfl]) hflux
    rw [hη_1 r₁_c le_rfl, hη_0 r₂_c le_rfl, sub_zero, one_mul] at hrad_val
    have hbilin_nn : ∀ x ∈ (annulusOpen ε r₀ : Set P2),
        0 ≤ matrixBilinearForm (a x) (∇ (fun y ↦ ψ (v y)) x) (∇ v x) := fun x hx ↦ by
      have hq_nn : 0 ≤ dotProduct (∇ v x).ofLp (a x *ᵥ (∇ v x).ofLp) := by
        by_cases h0 : ∇ v x = 0
        · rw [h0]; simp
        · exact (hodgeMatrix_quad_pos (hf_imm x (hsub hx)) h0).le
      have hgr_comp : ∇ (fun y ↦ ψ (v y)) x = (ρ (Real.exp (-v x)) * Real.exp (-2 * v x)) • ∇ v x := by
        have hcomp := (hψ_d (v x)).comp_hasFDerivAt x
          ((hv_cd.contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
        ext i
        rw [show (∇ (fun y ↦ ψ (v y)) x) i = fderiv ℝ (ψ ∘ v) x (EuclideanSpace.single i 1) by
          fin_cases i
          · exact p2_gradient_apply_0' _ x
          · exact p2_gradient_apply_1' _ x, hcomp.fderiv,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          show (∇ v x) i = fderiv ℝ v x (EuclideanSpace.single i 1) by
            fin_cases i
            · exact p2_gradient_apply_0' _ x
            · exact p2_gradient_apply_1' _ x]
        simp [smul_eq_mul]
      rw [hgr_comp, matrixBilinearForm_apply]
      have hcoef : 0 ≤ ρ (Real.exp (-v x)) * Real.exp (-2 * v x) :=
        mul_nonneg (hρ_nn _) (Real.exp_pos _).le
      -- hq_nn already proved via hodgeMatrix_quad_pos
      have heq_s : dotProduct ((ρ (Real.exp (-v x)) * Real.exp (-2 * v x)) • ∇ v x).ofLp (a x *ᵥ (∇ v x).ofLp) =
          (ρ (Real.exp (-v x)) * Real.exp (-2 * v x)) * dotProduct (∇ v x).ofLp (a x *ᵥ (∇ v x).ofLp) := by
        simp [dotProduct, Fin.sum_univ_two]; ring
      rw [heq_s]; exact mul_nonneg hcoef hq_nn
    have h1_int : IntegrableOn (fun x ↦ matrixBilinearForm (a x) (∇ (fun y ↦ ψ (v y)) x) (∇ v x))
        (annulusOpen ε r₀ : Set P2) := by
      let K_c : Set P2 := closedBall (0 : P2) r₂_c \ ball (0 : P2) r₁_c
      have hKc_cpt : IsCompact K_c := (isCompact_closedBall (0 : P2) r₂_c).diff isOpen_ball
      have hKc_sub : K_c ⊆ (annulusOpen ε r₀ : Set P2) := fun x hx ↦ p2_mem_annulusOpen.mpr
        ⟨hr1_gt.trans_le (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx.2)),
         (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1 : ‖x‖ ≤ r₂_c).trans_lt hr2_lt⟩
      have hcont_fn : ContinuousOn (fun x ↦ matrixBilinearForm (a x) (∇ (fun y ↦ ψ (v y)) x) (∇ v x))
          (annulusOpen ε r₀ : Set P2) := by
        have hcd_ψv : ContDiffOn ℝ 1 (fun y ↦ ψ (v y)) (annulusOpen ε r₀ : Set P2) :=
          (hψ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp_contDiffOn (hv_cd.of_le (by simp))
        have hfd1 := (hcd_ψv.fderiv_of_isOpen (annulusOpen ε r₀).isOpen (m := (0 : ℕ∞ω)) (by norm_num)).continuousOn
        have hfd2 := (hv_c2.fderiv_of_isOpen (annulusOpen ε r₀).isOpen (m := (0 : ℕ∞ω)) (by norm_num)).continuousOn
        have heq : (fun x ↦ matrixBilinearForm (a x) (∇ (fun y ↦ ψ (v y)) x) (∇ v x)) =
            fun x ↦ fderiv ℝ (fun y ↦ ψ (v y)) x p2E0 *
              (a x 0 0 * fderiv ℝ v x p2E0 + a x 0 1 * fderiv ℝ v x p2E1) +
              fderiv ℝ (fun y ↦ ψ (v y)) x p2E1 *
              (a x 1 0 * fderiv ℝ v x p2E0 + a x 1 1 * fderiv ℝ v x p2E1) := by
          ext x; simp [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
            p2_gradient_apply_0', p2_gradient_apply_1']
        rw [heq]
        exact (((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd1).mul
          (((ha_c1 0 0).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd2)).add
           ((ha_c1 0 1).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd2)))).add
          (((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd1).mul
          (((ha_c1 1 0).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd2)).add
           ((ha_c1 1 1).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd2))))
      have hzero_out : ∀ x ∈ (annulusOpen ε r₀ : Set P2), x ∉ K_c →
          matrixBilinearForm (a x) (∇ (fun y ↦ ψ (v y)) x) (∇ v x) = 0 := by
        intro x hx hnot
        have hbd : ‖x‖ < r₁_c ∨ r₂_c < ‖x‖ := by
          by_contra h; push Not at h
          exact hnot ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h.2,
            by simp [Metric.mem_ball, dist_zero_right, not_lt.mpr h.1]⟩
        have hgr0 : ∇ (fun y ↦ ψ (v y)) x = 0 := by
          have hev : (fun y ↦ ψ (v y)) =ᶠ[𝓝 x] fun _ ↦ (if ‖x‖ < r₁_c then (1 : ℝ) else 0) := by
            rcases hbd with hlt | hgt
            · filter_upwards [(annulusOpen ε r₀).isOpen.mem_nhds hx,
                isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right])] with y hyΩ hyb
              simp [hlt, hψ_one (v y) (hr1_v y hyΩ (by rw [Metric.mem_ball, dist_zero_right] at hyb; exact hyb.le))]
            · have hnl : ¬ ‖x‖ < r₁_c := by linarith
              filter_upwards [(annulusOpen ε r₀).isOpen.mem_nhds hx,
                isClosed_closedBall.isOpen_compl.mem_nhds (by
                  change ¬ dist x 0 ≤ r₂_c; rw [dist_zero_right]; linarith)] with y hyΩ hyc
              simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hyc
              simp [hnl, hψ_zero (v y) (hr2_v y hyΩ hyc.le)]
          have hfd0 : fderiv ℝ (fun y ↦ ψ (v y)) x = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
          ext i; fin_cases i
          · change (∇ (fun y ↦ ψ (v y)) x).ofLp 0 = 0; rw [p2_gradient_apply_0', hfd0]; simp
          · change (∇ (fun y ↦ ψ (v y)) x).ofLp 1 = 0; rw [p2_gradient_apply_1', hfd0]; simp
        rw [hgr0, matrixBilinearForm_apply]; simp
      have hind_eq : Set.indicator (annulusOpen ε r₀ : Set P2)
          (fun x ↦ matrixBilinearForm (a x) (∇ (fun y ↦ ψ (v y)) x) (∇ v x)) =
          Set.indicator K_c (fun x ↦ matrixBilinearForm (a x) (∇ (fun y ↦ ψ (v y)) x) (∇ v x)) := by
        ext x; by_cases hx : x ∈ (annulusOpen ε r₀ : Set P2)
        · by_cases hxk : x ∈ K_c
          · simp [hx, hxk]
          · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem hxk]; exact hzero_out x hx hxk
        · have : x ∉ K_c := fun h ↦ hx (hKc_sub h)
          simp [hx, this]
      rw [← integrable_indicator_iff (annulusOpen ε r₀).isOpen.measurableSet, hind_eq,
        integrable_indicator_iff hKc_cpt.measurableSet]
      exact (hcont_fn.mono hKc_sub).integrableOn_compact hKc_cpt
    have hint_eq : ∫ x in (annulusOpen ε r₀ : Set P2),
        matrixBilinearForm (a x) (∇ (fun y ↦ ψ (v y)) x) (∇ v x) = 2 * Real.pi := by
      have hdiff_eq : ∀ x ∈ (annulusOpen ε r₀ : Set P2),
          matrixBilinearForm (a x) (∇ (fun y ↦ ψ (v y) - η ‖y‖) x) (∇ v x) =
          matrixBilinearForm (a x) (∇ (fun y ↦ ψ (v y)) x) (∇ v x) -
          matrixBilinearForm (a x) (∇ (fun y ↦ η ‖y‖) x) (∇ v x) := fun x hx ↦ by
        have hd1 : DifferentiableAt ℝ (fun y ↦ ψ (v y)) x :=
          (hψ_cd.differentiable (by simp) _).comp x
            ((hv_cd.contDiffAt ((annulusOpen ε r₀).isOpen.mem_nhds hx)).differentiableAt (by simp))
        have hx_ne : x ≠ 0 := by intro h0; have h1 := (p2_mem_annulusOpen.mp hx).1; rw [h0, norm_zero] at h1; linarith
        have hd2 : DifferentiableAt ℝ (fun y ↦ η ‖y‖) x :=
          (hη_cd.differentiable (by simp) _).comp x (differentiableAt_id.norm ℝ hx_ne)
        have hgr : ∇ (fun y ↦ ψ (v y) - η ‖y‖) x = ∇ (fun y ↦ ψ (v y)) x - ∇ (fun y ↦ η ‖y‖) x := by
          dsimp only [gradient]; rw [fderiv_fun_sub hd1 hd2, map_sub]
        rw [hgr, matrixBilinearForm_apply, matrixBilinearForm_apply, matrixBilinearForm_apply]
        simp [dotProduct, Fin.sum_univ_two]; ring
      have h2_int : IntegrableOn (fun x ↦ matrixBilinearForm (a x) (∇ (fun y ↦ η ‖y‖) x) (∇ v x))
          (annulusOpen ε r₀ : Set P2) := by
        let K_c : Set P2 := closedBall (0 : P2) r₂_c \ ball (0 : P2) r₁_c
        have hKc_cpt : IsCompact K_c := (isCompact_closedBall (0 : P2) r₂_c).diff isOpen_ball
        have hKc_sub : K_c ⊆ (annulusOpen ε r₀ : Set P2) := fun x hx ↦ p2_mem_annulusOpen.mpr
          ⟨hr1_gt.trans_le (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx.2)),
           (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1 : ‖x‖ ≤ r₂_c).trans_lt hr2_lt⟩
        have hcd_η : ContDiffOn ℝ 1 (fun y : P2 ↦ η ‖y‖) (annulusOpen ε r₀ : Set P2) := fun y hy ↦
          have hy_ne : y ≠ 0 := by intro h0; have h1 := (p2_mem_annulusOpen.mp hy).1; rw [h0, norm_zero] at h1; linarith
          (hη_cd.contDiffAt.comp y ((contDiffAt_norm ℝ hy_ne).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ⊤))).contDiffWithinAt
        have hfd1 := (hcd_η.fderiv_of_isOpen (annulusOpen ε r₀).isOpen (m := (0 : ℕ∞ω)) (by norm_num)).continuousOn
        have hfd2 := (hv_c2.fderiv_of_isOpen (annulusOpen ε r₀).isOpen (m := (0 : ℕ∞ω)) (by norm_num)).continuousOn
        have hcont_fn : ContinuousOn (fun x ↦ matrixBilinearForm (a x) (∇ (fun y ↦ η ‖y‖) x) (∇ v x))
            (annulusOpen ε r₀ : Set P2) := by
          have heq : (fun x ↦ matrixBilinearForm (a x) (∇ (fun y ↦ η ‖y‖) x) (∇ v x)) =
              fun x ↦ fderiv ℝ (fun y ↦ η ‖y‖) x p2E0 *
                (a x 0 0 * fderiv ℝ v x p2E0 + a x 0 1 * fderiv ℝ v x p2E1) +
                fderiv ℝ (fun y ↦ η ‖y‖) x p2E1 *
                (a x 1 0 * fderiv ℝ v x p2E0 + a x 1 1 * fderiv ℝ v x p2E1) := by
            ext x; simp [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
              p2_gradient_apply_0', p2_gradient_apply_1']
          rw [heq]
          exact (((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd1).mul
            (((ha_c1 0 0).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd2)).add
             ((ha_c1 0 1).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd2)))).add
            (((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd1).mul
            (((ha_c1 1 0).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd2)).add
             ((ha_c1 1 1).continuousOn.mul ((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd2))))
        have hzero_out : ∀ x ∈ (annulusOpen ε r₀ : Set P2), x ∉ K_c →
            matrixBilinearForm (a x) (∇ (fun y ↦ η ‖y‖) x) (∇ v x) = 0 := by
          intro x _ hnot
          have hbd : ‖x‖ < r₁_c ∨ r₂_c < ‖x‖ := by
            by_contra h; push Not at h
            exact hnot ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h.2,
              by simp [Metric.mem_ball, dist_zero_right, not_lt.mpr h.1]⟩
          have hev : (fun y : P2 ↦ η ‖y‖) =ᶠ[𝓝 x] fun _ ↦ (if ‖x‖ < r₁_c then (1 : ℝ) else 0) := by
            rcases hbd with hlt | hgt
            · filter_upwards [isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right])] with y hyb
              simp [hlt, hη_1 ‖y‖ (by rw [Metric.mem_ball, dist_zero_right] at hyb; exact hyb.le)]
            · have hnl : ¬ ‖x‖ < r₁_c := by linarith
              filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (by
                change ¬ dist x 0 ≤ r₂_c; rw [dist_zero_right]; linarith)] with y hyc
              simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hyc
              simp [hnl, hη_0 ‖y‖ hyc.le]
          have hgr0 : ∇ (fun y : P2 ↦ η ‖y‖) x = 0 := by
            have hfd0 : fderiv ℝ (fun y : P2 ↦ η ‖y‖) x = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
            ext i; fin_cases i
            · change (∇ (fun y : P2 ↦ η ‖y‖) x).ofLp 0 = 0; rw [p2_gradient_apply_0', hfd0]; simp
            · change (∇ (fun y : P2 ↦ η ‖y‖) x).ofLp 1 = 0; rw [p2_gradient_apply_1', hfd0]; simp
          rw [hgr0, matrixBilinearForm_apply]; simp
        have hind_eq : Set.indicator (annulusOpen ε r₀ : Set P2)
            (fun x ↦ matrixBilinearForm (a x) (∇ (fun y ↦ η ‖y‖) x) (∇ v x)) =
            Set.indicator K_c (fun x ↦ matrixBilinearForm (a x) (∇ (fun y ↦ η ‖y‖) x) (∇ v x)) := by
          ext x; by_cases hx : x ∈ (annulusOpen ε r₀ : Set P2)
          · by_cases hxk : x ∈ K_c
            · simp [hx, hxk]
            · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem hxk]; exact hzero_out x hx hxk
          · have : x ∉ K_c := fun h ↦ hx (hKc_sub h)
            simp [hx, this]
        rw [← integrable_indicator_iff (annulusOpen ε r₀).isOpen.measurableSet, hind_eq,
          integrable_indicator_iff hKc_cpt.measurableSet]
        exact (hcont_fn.mono hKc_sub).integrableOn_compact hKc_cpt
      rw [setIntegral_congr_fun (annulusOpen ε r₀).isOpen.measurableSet hdiff_eq,
        integral_sub h1_int h2_int, hrad_val] at hφ_ibp
      linarith
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h1_int
      ((ae_restrict_iff' (annulusOpen ε r₀).isOpen.measurableSet).mpr (Filter.Eventually.of_forall hbilin_nn)),
      hint_eq]
  have hN_eq_one : N_const = 1 := by
    have heq : (N_const : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi) = 1 * ENNReal.ofReal (2 * Real.pi) := by
      rw [one_mul, ← himg_int, hdom_int]
    have hpos : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
    have hne_top : ENNReal.ofReal (2 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
    exact Nat.cast_injective ((ENNReal.mul_left_inj hpos hne_top).mp (by simpa using heq))
  have hN_all_one : ∀ w ∈ A, N w = 1 := fun w hw ↦ (hN_eq w hw).trans hN_eq_one
  refine ⟨⟨hΦ_maps, ?_, ?_⟩, ?_, hv_strict⟩
  · -- Injectivity
    intro z₁ hz₁ z₂ hz₂ heq
    by_contra hne
    have hfin := hfib_fin (Φ z₁) (hΦ_maps hz₁)
    have hsum : N (Φ z₁) = ∑ z ∈ hfin.toFinset, mult z := by
      dsimp only [N]; rw [finsum_mem_eq_finite_toFinset_sum mult hfin]
    have h1 : z₁ ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hz₁, rfl⟩
    have h2 : z₂ ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hz₂, heq.symm⟩
    have hge2 : 2 ≤ ∑ z ∈ hfin.toFinset, mult z := by
      calc 2 = 1 + 1 := rfl
        _ ≤ mult z₁ + mult z₂ := add_le_add (hmult_pos z₁ hz₁) (hmult_pos z₂ hz₂)
        _ = ∑ z ∈ ({z₁, z₂} : Finset ℂ), mult z := by rw [Finset.sum_pair hne]
        _ ≤ ∑ z ∈ hfin.toFinset, mult z := Finset.sum_le_sum_of_subset_of_nonneg
            (fun z hz ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
            (fun _ _ _ ↦ Nat.zero_le _)
    have := hN_all_one (Φ z₁) (hΦ_maps hz₁)
    omega
  · -- Surjectivity
    intro w hw
    have hfin := hfib_fin w hw
    have h1 := hN_all_one w hw
    dsimp only [N] at h1
    rw [finsum_mem_eq_finite_toFinset_sum mult hfin] at h1
    have hne : hfin.toFinset.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at h1; omega
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, (hfin.mem_toFinset.mp hz).1, (hfin.mem_toFinset.mp hz).2⟩
  · -- Bijective fderiv everywhere on ΩC
    intro z hz
    have hfin := hfib_fin (Φ z) (hΦ_maps hz)
    have h1 := hN_all_one (Φ z) (hΦ_maps hz)
    dsimp only [N] at h1
    rw [finsum_mem_eq_finite_toFinset_sum mult hfin] at h1
    have hle := Finset.single_le_sum (f := mult) (fun _ _ ↦ Nat.zero_le _) (hfin.mem_toFinset.mpr ⟨hz, rfl⟩)
    have hpos := hmult_pos z hz
    exact (hmult_one_iff z hz).mp (by omega)

/-- **Inner capacity bound for a finite-annulus conformal map**:
if `Φ_n : A(ε_n, r₀) → A_ℂ(exp(-M_n), 1)` is a `J_g`-holomorphic diffeomorphism from a potential
`v_n` with `ε_n < ε_k < r₀`, `g_k` is an `a`-harmonic Dirichlet potential on `A(ε_k, r₀)` with
energy `F_k`, and `x_n ∈ A(ε_n, r₀)` satisfies `‖x_n‖ ≤ ε_k` and `exp(-M_n) < ‖Φ_n(x_n)‖ < 1`,
then `‖Φ_n(x_n)‖ ≤ 2 * F_k`. -/
private lemma norm_le_two_mul_flux_of_le_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : P2 → E} {U : Set P2} (hU : IsOpen U)
    (hf_smooth : ContDiffOn ℝ ∞ f U) (hf_imm : ∀ x ∈ U, Injective (fderiv ℝ f x))
    {ε_n ε_k r₀ r_mid M_n F_k : ℝ}
    (hεn : 0 < ε_n) (hεnk : ε_n < ε_k) (hεkr : ε_k < r₀)
    (hr_mid : r_mid ∈ Ioo ε_n r₀) (hM : 0 < M_n)
    (hsub : ball (0 : P2) 1 \ {0} ⊆ U) (hr0_lt1 : r₀ < 1)
    {v_n g_k : P2 → ℝ}
    (hvn_cd : ContDiffOn ℝ ∞ v_n (annulusOpen ε_n r₀ : Set P2))
    (hvn_div : ∀ x ∈ (annulusOpen ε_n r₀ : Set P2), varDivGrad (hodgeMatrix f) v_n x = 0)
    (hvn_flux : ∀ ρ ∈ Ioo ε_n r₀, fluxAt (hodgeMatrix f) v_n ρ = 2 * Real.pi)
    (hvn_in : ∀ x ∈ Metric.sphere (0 : P2) ε_n, Tendsto v_n (𝓝[(annulusOpen ε_n r₀ : Set P2)] x) (𝓝 M_n))
    (hvn_out : ∀ x ∈ Metric.sphere (0 : P2) r₀, Tendsto v_n (𝓝[(annulusOpen ε_n r₀ : Set P2)] x) (𝓝 0))
    (hΦ_bij : BijOn (harmonicConjExp (hodgeMatrix f) v_n r_mid)
      (p2ToComplex '' (annulusOpen ε_n r₀ : Set P2))
      {w : ℂ | Real.exp (-M_n) < ‖w‖ ∧ ‖w‖ < 1})
    (hΦ_df : ∀ z ∈ p2ToComplex '' (annulusOpen ε_n r₀ : Set P2),
      Bijective (fderiv ℝ (harmonicConjExp (hodgeMatrix f) v_n r_mid) z))
    (hgk_cd : ContDiffOn ℝ ∞ g_k (annulusOpen ε_k r₀ : Set P2))
    (hgk_in : ∀ x ∈ Metric.sphere (0 : P2) ε_k, Tendsto g_k (𝓝[(annulusOpen ε_k r₀ : Set P2)] x) (𝓝 1))
    (hgk_out : ∀ x ∈ Metric.sphere (0 : P2) r₀, Tendsto g_k (𝓝[(annulusOpen ε_k r₀ : Set P2)] x) (𝓝 0))
    (hgk_en : ∫⁻ x in (annulusOpen ε_k r₀ : Set P2),
      ENNReal.ofReal (matrixBilinearForm (hodgeMatrix f x) (∇ g_k x) (∇ g_k x)) = ENNReal.ofReal F_k)
    {x_n : P2} (hxn : x_n ∈ (annulusOpen ε_n r₀ : Set P2)) (hxn_le : ‖x_n‖ ≤ ε_k) :
    ‖harmonicConjExp (hodgeMatrix f) v_n r_mid (p2ToComplex x_n)‖ ≤ 2 * F_k := by
  let a := hodgeMatrix f
  let Φ := harmonicConjExp a v_n r_mid
  let ΩC := p2ToComplex '' (annulusOpen ε_n r₀ : Set P2)
  let A_n : Set ℂ := {w : ℂ | Real.exp (-M_n) < ‖w‖ ∧ ‖w‖ < 1}
  have hsub_ann : (annulusOpen ε_n r₀ : Set P2) ⊆ U := fun x hx ↦
    hsub ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith [(p2_mem_annulusOpen.mp hx).2],
      by intro h0; have := (p2_mem_annulusOpen.mp hx).1; rw [h0, norm_zero] at this; linarith⟩
  have hΩC_open : IsOpen ΩC := p2ToComplex.toHomeomorph.isOpenMap _ (annulusOpen ε_n r₀).isOpen
  have ⟨hΦ_sm, hΦ_J, _, _, hΦ_norm_ne⟩ :=
    exists_harmonic_conjugate_exp hU hf_smooth hf_imm hεn.le hr_mid hsub_ann hvn_cd hvn_div hvn_flux
  let w_n := Φ (p2ToComplex x_n)
  have hwn_A : w_n ∈ A_n := hΦ_bij.mapsTo ⟨x_n, hxn, rfl⟩
  let r_star : ℝ := ‖w_n‖
  have hr_pos : 0 < r_star := (Real.exp_pos (-M_n)).trans hwn_A.1
  have hr_lt : r_star < 1 := hwn_A.2
  -- Unit rotation sending w_n to r_star ∈ (0, 1)
  let u₀ : ℂ := w_n⁻¹ * (r_star : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact inv_mul_cancel₀ hr_pos.ne'
  have hu₀_wn : u₀ * w_n = (r_star : ℂ) := by
    dsimp [u₀]; have hwne : w_n ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'; field_simp [hwne]
  have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  let Φr : ℂ → ℂ := fun z ↦ u₀ * Φ z
  have hΦr_norm : ∀ z, ‖Φr z‖ = ‖Φ z‖ := fun z ↦ by dsimp [Φr]; rw [norm_mul, hu₀_norm, one_mul]
  have hΦr_bij : BijOn Φr ΩC A_n := by
    refine ⟨fun z hz ↦ by
        have h := hΦ_bij.mapsTo hz
        exact ⟨by rw [hΦr_norm]; exact h.1, by rw [hΦr_norm]; exact h.2⟩,
      fun z₁ hz₁ z₂ hz₂ heq ↦ hΦ_bij.injOn hz₁ hz₂ (mul_left_cancel₀ hu₀_ne heq),
      fun w hw ↦ ?_⟩
    have hinv_A : u₀⁻¹ * w ∈ A_n := by
      have hn : ‖u₀⁻¹ * w‖ = ‖w‖ := by rw [norm_mul, norm_inv, hu₀_norm, inv_one, one_mul]
      exact ⟨by rw [hn]; exact hw.1, by rw [hn]; exact hw.2⟩
    obtain ⟨z, hz, hz_eq⟩ := hΦ_bij.surjOn hinv_A
    exact ⟨z, hz, by dsimp [Φr, Φ]; rw [hz_eq, ← mul_assoc, mul_inv_cancel₀ hu₀_ne, one_mul]⟩
  -- Define S and U in ball 0 1
  let Ω_in : Set P2 := {x : P2 | ε_n < ‖x‖ ∧ ‖x‖ ≤ ε_k}
  let Ω_out : Set P2 := annulusOpen ε_k r₀
  let S : Set ℂ := closedBall (0 : ℂ) (Real.exp (-M_n)) ∪ Φr '' (p2ToComplex '' Ω_in)
  let U_img : Set ℂ := Φr '' (p2ToComplex '' Ω_out)
  have hS_sub : S ⊆ ball (0 : ℂ) 1 := by
    rintro w (hw | ⟨z, ⟨x, hx, rfl⟩, rfl⟩)
    · rw [Metric.mem_ball, dist_zero_right]
      exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hw : ‖w‖ ≤ Real.exp (-M_n)).trans_lt
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hM))
    · rw [Metric.mem_ball, dist_zero_right]
      exact (hΦr_bij.mapsTo ⟨x, p2_mem_annulusOpen.mpr ⟨hx.1, hx.2.trans_lt hεkr⟩, rfl⟩).2
  have hU_open : IsOpen U_img := by
    have hΩ_out_C : IsOpen (p2ToComplex '' Ω_out) :=
      p2ToComplex.toHomeomorph.isOpenMap _ (annulusOpen ε_k r₀).isOpen
    have hΦ_out_open : IsOpen (Φ '' (p2ToComplex '' Ω_out)) := by
      rw [isOpen_iff_mem_nhds]
      rintro w' ⟨z', hz', rfl⟩
      have hx' : p2ToComplex.symm z' ∈ (annulusOpen ε_n r₀ : Set P2) := by
        obtain ⟨y, hy, hyz⟩ := hz'
        rw [← hyz, p2ToComplex.symm_apply_apply]
        exact p2_mem_annulusOpen.mpr ⟨hεnk.trans (p2_mem_annulusOpen.mp hy).1, (p2_mem_annulusOpen.mp hy).2⟩
      have hz'Ω : z' ∈ ΩC := ⟨p2ToComplex.symm z', hx', p2ToComplex.apply_symm_apply _⟩
      have hbij' := hΦ_df z' hz'Ω
      let L' : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective _ hbij').toContinuousLinearEquiv
      have hs' : HasStrictFDerivAt Φ (L' : ℂ →L[ℝ] ℂ) z' :=
        ((hΦ_sm.contDiffAt (hΩC_open.mem_nhds hz'Ω)).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).hasStrictFDerivAt
          (f' := (L' : ℂ →L[ℝ] ℂ))
          ((hΦ_sm.contDiffAt (hΩC_open.mem_nhds hz'Ω)).differentiableAt (by simp)).hasFDerivAt one_ne_zero
      let e' := hs'.toOpenPartialHomeomorph Φ
      have htgt := e'.isOpen_image_of_subset_source (e'.open_source.inter hΩ_out_C) inter_subset_left
      exact Filter.mem_of_superset (htgt.mem_nhds ⟨z', ⟨hs'.mem_toOpenPartialHomeomorph_source, hz'⟩, rfl⟩)
        (fun _ ⟨u, hu, heq⟩ ↦ ⟨u, hu.2, heq⟩)
    have hrot : U_img = (Homeomorph.mulLeft₀ u₀ hu₀_ne) '' (Φ '' (p2ToComplex '' Ω_out)) := by
      ext y; simp [U_img, Φr, Set.mem_image]
    rw [hrot]
    exact (Homeomorph.mulLeft₀ u₀ hu₀_ne).isOpenMap _ hΦ_out_open
  have hdisj : Disjoint S U_img := by
    refine Set.disjoint_left.mpr ?_
    rintro w (hw_cb | ⟨z₁, ⟨x₁, hx₁, rfl⟩, rfl⟩) ⟨z₂, ⟨x₂, hx₂, rfl⟩, heq⟩
    · have hx2Ω : x₂ ∈ (annulusOpen ε_n r₀ : Set P2) :=
        p2_mem_annulusOpen.mpr ⟨hεnk.trans (p2_mem_annulusOpen.mp hx₂).1, (p2_mem_annulusOpen.mp hx₂).2⟩
      have hgt : Real.exp (-M_n) < ‖w‖ := heq ▸ (hΦr_bij.mapsTo ⟨x₂, hx2Ω, rfl⟩).1
      have hle : ‖w‖ ≤ Real.exp (-M_n) := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_cb
      linarith
    · have h1 : p2ToComplex x₁ ∈ ΩC := ⟨x₁, p2_mem_annulusOpen.mpr ⟨hx₁.1, hx₁.2.trans_lt hεkr⟩, rfl⟩
      have h2 : p2ToComplex x₂ ∈ ΩC := ⟨x₂, p2_mem_annulusOpen.mpr ⟨hεnk.trans (p2_mem_annulusOpen.mp hx₂).1, (p2_mem_annulusOpen.mp hx₂).2⟩, rfl⟩
      have hx_eq : x₁ = x₂ := p2ToComplex.injective (hΦr_bij.injOn h1 h2 heq.symm)
      rw [hx_eq] at hx₁; linarith [(p2_mem_annulusOpen.mp hx₂).1, hx₁.2]
  have hcover : S ∪ U_img = ball (0 : ℂ) 1 := by
    ext w; constructor
    · rintro (hS | ⟨z, ⟨x, hx, rfl⟩, rfl⟩)
      · exact hS_sub hS
      · rw [Metric.mem_ball, dist_zero_right]
        exact (hΦr_bij.mapsTo ⟨x, p2_mem_annulusOpen.mpr ⟨hεnk.trans (p2_mem_annulusOpen.mp hx).1, (p2_mem_annulusOpen.mp hx).2⟩, rfl⟩).2
    · intro hw
      have hwn : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      by_cases hcb : ‖w‖ ≤ Real.exp (-M_n)
      · exact Or.inl (Or.inl (by rwa [Metric.mem_closedBall, dist_zero_right]))
      · push Not at hcb
        obtain ⟨z, ⟨x, hx, rfl⟩, rfl⟩ := hΦr_bij.surjOn ⟨hcb, hwn⟩
        have hxr := p2_mem_annulusOpen.mp hx
        by_cases hle : ‖x‖ ≤ ε_k
        · exact Or.inl (Or.inr ⟨p2ToComplex x, ⟨x, ⟨hxr.1, hle⟩, rfl⟩, rfl⟩)
        · push Not at hle
          exact Or.inr ⟨p2ToComplex x, ⟨x, p2_mem_annulusOpen.mpr ⟨hle, hxr.2⟩, rfl⟩, rfl⟩
  have hS_cpt : IsCompact S := by
    have hρ_max_ex : ∃ ρ_max : ℝ, ρ_max < 1 ∧ S ⊆ closedBall (0 : ℂ) ρ_max := by
      have hmin_pos : ∃ δ_m : ℝ, 0 < δ_m ∧ ∀ x ∈ Ω_in, δ_m ≤ v_n x := by
        have hs_cpt := isCompact_sphere (0 : P2) ε_k
        have hs_ne : (Metric.sphere (0 : P2) ε_k).Nonempty :=
          ⟨ε_k • p2E0, by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (hεn.trans hεnk).le,
            show ‖p2E0‖ = 1 by have : ‖p2E0‖ ^ 2 = 1 := by rw [p2_norm_sq_eq']; simp
                               nlinarith [norm_nonneg p2E0], mul_one]⟩
        have hs_sub : Metric.sphere (0 : P2) ε_k ⊆ (annulusOpen ε_n r₀ : Set P2) := fun x hx ↦
          p2_mem_annulusOpen.mpr (by rw [Metric.mem_sphere, dist_zero_right] at hx; rw [hx]; exact ⟨hεnk, hεkr⟩)
        obtain ⟨xm, hxm_s, hxm_min⟩ := hs_cpt.exists_isMinOn hs_ne (hvn_cd.continuousOn.mono hs_sub)
        have hxm_pos : 0 < v_n xm := by
          have h1 := (hΦ_bij.mapsTo ⟨xm, hs_sub hxm_s, rfl⟩).2
          rw [(hΦ_norm_ne (p2ToComplex xm) ⟨xm, hs_sub hxm_s, rfl⟩).1, p2ToComplex.symm_apply_apply] at h1
          linarith [Real.exp_lt_one_iff.mp h1]
        let δ_m := min (v_n xm) M_n
        have hδm_pos : 0 < δ_m := lt_min hxm_pos hM
        refine ⟨δ_m, hδm_pos, fun x hx ↦ ?_⟩
        rcases eq_or_lt_of_le hx.2 with heq | hlt
        · exact (min_le_left _ _).trans (hxm_min (by rwa [Metric.mem_sphere, dist_zero_right]))
        · let V_in : Set P2 := annulusOpen (ε_n / 2) ((ε_k + r₀) / 2)
          have hcl_in : closedBall (0 : P2) ((ε_k + r₀) / 2) \ ball (0 : P2) (ε_n / 2) ⊆ ball (0 : P2) 1 \ {0} :=
            fun y hy ↦ ⟨by rw [Metric.mem_ball, dist_zero_right]
                           have : ‖y‖ ≤ (ε_k + r₀) / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy.1
                           linarith,
              fun h0 ↦ by
                have := hy.2; rw [h0, Metric.mem_ball, dist_zero_right, norm_zero] at this
                exact this (by positivity)⟩
          have hcl_cpt : IsCompact (closedBall (0 : P2) ((ε_k + r₀) / 2) \ ball (0 : P2) (ε_n / 2)) :=
            (isCompact_closedBall _ _).diff isOpen_ball
          obtain ⟨lam, Lam, hell_cl⟩ := exists_uniformlyEllipticOn_hodgeMatrix_of_isCompact
            (isOpen_ball.sdiff isClosed_singleton) (hf_smooth.mono hsub) (fun y hy ↦ hf_imm y (hsub hy))
            hcl_cpt hcl_in
          have hle_0 := divGrad_le_zero_of_frontier_le_zero hεn hεnk
            (annulusOpen (ε_n / 2) ((ε_k + r₀) / 2)).isOpen
            (fun y hy ↦ p2_mem_annulusOpen.mpr ⟨by
              have := hy.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; linarith,
              by have : ‖y‖ ≤ ε_k := by simpa [Metric.mem_closedBall, dist_zero_right] using hy.1
                 linarith⟩)
            (hell_cl.mono_set fun y hy ↦ ⟨by
              rw [Metric.mem_closedBall, dist_zero_right]; exact (p2_mem_annulusOpen.mp hy).2.le,
              by simp [Metric.mem_ball, dist_zero_right, not_lt.mpr (p2_mem_annulusOpen.mp hy).1.le]⟩)
            (fun y _ ↦ hodgeMatrix_isSymm f y)
            (fun i j ↦ (((contDiffOn_pb_and_hodgeMatrix hU hf_smooth hf_imm).2.2.2.2.2 i j).mono
              (fun y hy ↦ hsub (hcl_in ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (p2_mem_annulusOpen.mp hy).2.le,
                by simp [Metric.mem_ball, dist_zero_right, not_lt.mpr (p2_mem_annulusOpen.mp hy).1.le]⟩))).of_le (by simp))
            (u := fun y ↦ δ_m - v_n y)
            (contDiffOn_const.sub ((hvn_cd.mono fun y hy ↦ p2_mem_annulusOpen.mpr
              ⟨(p2_mem_annulusOpen.mp hy).1, (p2_mem_annulusOpen.mp hy).2.trans hεkr⟩).of_le (by simp)))
            (fun y hy ↦ by
              have hyΩ : y ∈ (annulusOpen ε_n r₀ : Set P2) := p2_mem_annulusOpen.mpr
                ⟨(p2_mem_annulusOpen.mp hy).1, (p2_mem_annulusOpen.mp hy).2.trans hεkr⟩
              have hgr_eq : ∀ z, ∇ (fun w ↦ δ_m - v_n w) z = -∇ v_n z := fun z ↦ by
                simp [gradient, fderiv_const_sub]
              have hcomp (k : Fin 2) : (fun z ↦ (a z *ᵥ (∇ (fun w ↦ δ_m - v_n w) z).ofLp) k) =
                  fun z ↦ -(a z *ᵥ (∇ v_n z).ofLp) k := by
                ext z; rw [hgr_eq z]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
              rw [varDivGrad, hcomp 0, hcomp 1, fderiv_fun_neg, fderiv_fun_neg]
              have := hvn_div y hyΩ; rw [varDivGrad] at this
              simp only [neg_apply]; linarith)
            (fun y hy ↦ by
              rcases p2_frontier_annulusOpen_subset hy with hin | hout
              · refine ⟨δ_m - M_n, by linarith [min_le_right (v_n xm) M_n], ?_⟩
                exact (tendsto_const_nhds.sub (hvn_in y hin)).mono_left
                  (nhdsWithin_mono y fun z hz ↦ p2_mem_annulusOpen.mpr
                    ⟨(p2_mem_annulusOpen.mp hz).1, (p2_mem_annulusOpen.mp hz).2.trans hεkr⟩)
              · refine ⟨δ_m - v_n y, by linarith [(min_le_left (v_n xm) M_n).trans (hxm_min hout)], ?_⟩
                exact (tendsto_const_nhds.sub (hvn_cd.continuousOn.continuousAt
                  ((annulusOpen ε_n r₀).isOpen.mem_nhds (p2_mem_annulusOpen.mpr
                    (by rw [Metric.mem_sphere, dist_zero_right] at hout; rw [hout]; exact ⟨hεnk, hεkr⟩)))).tendsto).mono_left nhdsWithin_le_nhds)
          linarith [hle_0 x (p2_mem_annulusOpen.mpr ⟨hx.1, hlt⟩)]
      obtain ⟨δ_m, hδm_pos, hδm_le⟩ := hmin_pos
      refine ⟨max (Real.exp (-M_n)) (Real.exp (-δ_m)),
        max_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hM)) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδm_pos)), ?_⟩
      rintro w (hw | ⟨z, ⟨x, hx, rfl⟩, rfl⟩)
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hw : ‖w‖ ≤ Real.exp (-M_n)).trans (le_max_left _ _)
      · rw [Metric.mem_closedBall, dist_zero_right, hΦr_norm, (hΦ_norm_ne _ ⟨x, p2_mem_annulusOpen.mpr ⟨hx.1, hx.2.trans_lt hεkr⟩, rfl⟩).1,
          p2ToComplex.symm_apply_apply]
        exact (Real.exp_le_exp.mpr (by linarith [hδm_le x hx])).trans (le_max_right _ _)
    obtain ⟨ρ_max, hρ_lt1, hS_max⟩ := hρ_max_ex
    have hS_eq : S = closedBall (0 : ℂ) ρ_max \ U_img := by
      ext w; constructor
      · intro hw; exact ⟨hS_max hw, Set.disjoint_left.mp hdisj hw⟩
      · intro ⟨hcb, hnotU⟩
        have hb : w ∈ ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right]
          exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hcb : ‖w‖ ≤ ρ_max).trans_lt hρ_lt1
        rw [← hcover] at hb; exact hb.resolve_right hnotU
    rw [hS_eq]
    exact (isCompact_closedBall (0 : ℂ) ρ_max).diff hU_open
  have hS_conn : IsConnected S := by
    have hcb_conn : IsConnected (closedBall (0 : ℂ) (Real.exp (-M_n))) :=
      ⟨⟨0, mem_closedBall_self (Real.exp_pos _).le⟩, (convex_closedBall _ _).isPreconnected⟩
    have hΩin_conn : IsPreconnected Ω_in := by
      have heq : Ω_in = (fun p : ℝ × ℝ ↦ p.1 • polarDir p.2) '' (Ioc ε_n ε_k ×ˢ (univ : Set ℝ)) := by
        ext x; constructor
        · intro hx
          have hne : x ≠ 0 := by intro h0; have := hx.1; rw [h0, norm_zero] at this; linarith
          exact ⟨(‖x‖, Complex.arg (p2ToComplex x)), ⟨hx, mem_univ _⟩, polarDir_arg_eq hne⟩
        · rintro ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
          rw [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (hεn.trans hr.1).le, polarDir_norm, mul_one]
          exact hr
      rw [heq]
      exact (isPreconnected_Ioc.prod isPreconnected_univ).image _
        (continuous_fst.smul (contDiff_polarDir.continuous.comp continuous_snd)).continuousOn
    have himg_conn : IsPreconnected (Φr '' (p2ToComplex '' Ω_in)) :=
      (hΩin_conn.image p2ToComplex p2ToComplex.continuous.continuousOn).image Φr
        (continuousOn_const.mul (hΦ_sm.continuousOn.mono fun z hz ↦ by
          obtain ⟨x, hx, hxz⟩ := hz
          exact ⟨x, p2_mem_annulusOpen.mpr ⟨hx.1, hx.2.trans_lt hεkr⟩, hxz⟩))
    have hmeet : (closedBall (0 : ℂ) (Real.exp (-M_n)) ∩ closure (Φr '' (p2ToComplex '' Ω_in))).Nonempty := by
      let r_seq : ℕ → ℝ := fun m ↦ ε_n + (ε_k - ε_n) / ((m : ℝ) + 2)
      let x_seq : ℕ → P2 := fun m ↦ r_seq m • p2E0
      have hx_in : ∀ m, x_seq m ∈ Ω_in := fun m ↦ by
        have hpos : 0 < (ε_k - ε_n) / ((m : ℝ) + 2) := div_pos (sub_pos.mpr hεnk) (by positivity)
        have hlt : (ε_k - ε_n) / ((m : ℝ) + 2) < ε_k - ε_n := by rw [div_lt_iff₀ (by positivity)]; nlinarith
        have hnorm : ‖x_seq m‖ = r_seq m := by
          dsimp [x_seq]; rw [norm_smul, Real.norm_of_nonneg (by dsimp [r_seq]; linarith),
            show ‖p2E0‖ = 1 by have : ‖p2E0‖ ^ 2 = 1 := by rw [p2_norm_sq_eq']; simp
                               nlinarith [norm_nonneg p2E0], mul_one]
        exact ⟨by rw [hnorm]; dsimp [r_seq]; linarith, by rw [hnorm]; dsimp [r_seq]; linarith⟩
      obtain ⟨w_lim, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
        fun m ↦ ball_subset_closedBall (hS_sub (Or.inr ⟨p2ToComplex (x_seq m), ⟨x_seq m, hx_in m, rfl⟩, rfl⟩))
      have hx_lim : Tendsto (fun m ↦ x_seq (φ m)) atTop (𝓝[(annulusOpen ε_n r₀ : Set P2)] (ε_n • p2E0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.Eventually.of_forall fun m ↦ p2_mem_annulusOpen.mpr ⟨(hx_in (φ m)).1, (hx_in (φ m)).2.trans_lt hεkr⟩)
        have ht0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).comp hφ_mono.tendsto_atTop
        have ht0' : Tendsto (fun m ↦ (1 : ℝ) / ((φ m : ℝ) + 2)) atTop (𝓝 0) :=
          ht0.congr fun m ↦ by dsimp [Function.comp_def]; push_cast; ring_nf
        exact (by simpa [r_seq, div_eq_mul_inv] using (ht0'.const_mul (ε_k - ε_n)).const_add ε_n :
          Tendsto (fun m ↦ r_seq (φ m)) atTop (𝓝 ε_n)).smul_const p2E0
      have hwn_lim : Tendsto (fun m ↦ ‖Φr (p2ToComplex (x_seq (φ m)))‖) atTop (𝓝 (Real.exp (-M_n))) := by
        have h1 := hvn_in (ε_n • p2E0) (by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hεn.le,
            show ‖p2E0‖ = 1 by have : ‖p2E0‖ ^ 2 = 1 := by rw [p2_norm_sq_eq']; simp
                               nlinarith [norm_nonneg p2E0], mul_one])
        refine (Real.continuous_exp.continuousAt.tendsto.comp (h1.comp hx_lim).neg).congr fun m ↦ ?_
        have hmem := p2_mem_annulusOpen.mpr ⟨(hx_in (φ m)).1, (hx_in (φ m)).2.trans_lt hεkr⟩
        change Real.exp (-v_n (x_seq (φ m))) = ‖Φr (p2ToComplex (x_seq (φ m)))‖
        rw [hΦr_norm, (hΦ_norm_ne _ ⟨x_seq (φ m), hmem, rfl⟩).1, p2ToComplex.symm_apply_apply]
      have hw_norm : ‖w_lim‖ = Real.exp (-M_n) := tendsto_nhds_unique hφ_lim.norm hwn_lim
      exact ⟨w_lim, by rw [Metric.mem_closedBall, dist_zero_right, hw_norm],
        mem_closure_of_tendsto hφ_lim (Filter.Eventually.of_forall fun m ↦
          ⟨p2ToComplex (x_seq (φ m)), ⟨x_seq (φ m), hx_in (φ m), rfl⟩, rfl⟩)⟩
    refine ⟨⟨0, Or.inl (mem_closedBall_self (Real.exp_pos _).le)⟩, ?_⟩
    have hcl_pre : IsPreconnected (closure (Φr '' (p2ToComplex '' Ω_in))) := himg_conn.closure
    have hunion := hcb_conn.isPreconnected.union hmeet.some hmeet.choose_spec.1 hmeet.choose_spec.2 hcl_pre
    have hS_eq' : S = closedBall (0 : ℂ) (Real.exp (-M_n)) ∪ closure (Φr '' (p2ToComplex '' Ω_in)) :=
      Subset.antisymm (union_subset_union_right _ subset_closure)
        (union_subset subset_union_left (closure_minimal subset_union_right hS_cpt.isClosed))
    rwa [← hS_eq'] at hunion
  -- Define u := g_k ∘ p2ToComplex.symm ∘ Φr⁻¹ on U_img
  let Ψr : ℂ → ℂ := Function.invFunOn Φr ΩC
  have hΨr_right : ∀ w ∈ A_n, Φr (Ψr w) = w := fun w hw ↦
    Function.invFunOn_eq (hΦr_bij.surjOn hw)
  have hΨr_mem : ∀ w ∈ A_n, Ψr w ∈ ΩC := fun w hw ↦
    Function.invFunOn_mem (hΦr_bij.surjOn hw)
  have hΨr_left : ∀ z ∈ ΩC, Ψr (Φr z) = z := fun z hz ↦
    hΦr_bij.injOn (hΨr_mem _ (hΦr_bij.mapsTo hz)) hz (hΨr_right _ (hΦr_bij.mapsTo hz))
  have hΨr_maps_out : ∀ w ∈ U_img, p2ToComplex.symm (Ψr w) ∈ (annulusOpen ε_k r₀ : Set P2) := by
    rintro w ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    have hz : p2ToComplex x ∈ ΩC := ⟨x, p2_mem_annulusOpen.mpr ⟨hεnk.trans (p2_mem_annulusOpen.mp hx).1, (p2_mem_annulusOpen.mp hx).2⟩, rfl⟩
    rwa [hΨr_left _ hz, p2ToComplex.symm_apply_apply]
  have hΨr_c1 : ContDiffOn ℝ 1 Ψr U_img := by
    intro w hw
    have hwA : w ∈ A_n := by
      obtain ⟨z, ⟨x, hx, hxz⟩, hwz⟩ := hw
      rw [← hwz]
      exact hΦr_bij.mapsTo ⟨x, p2_mem_annulusOpen.mpr ⟨hεnk.trans (p2_mem_annulusOpen.mp hx).1, (p2_mem_annulusOpen.mp hx).2⟩, hxz⟩
    have hzΩ : Ψr w ∈ ΩC := hΨr_mem w hwA
    have hbij : Bijective (fderiv ℝ Φr (Ψr w)) := by
      have h1 := hΦ_df (Ψr w) hzΩ
      have hfd_r : fderiv ℝ Φr (Ψr w) = (ContinuousLinearMap.mulLeftRight ℝ ℂ u₀ 1).comp (fderiv ℝ Φ (Ψr w)) := by
        have hd : HasFDerivAt Φ (fderiv ℝ Φ (Ψr w)) (Ψr w) :=
          ((hΦ_sm.contDiffAt (hΩC_open.mem_nhds hzΩ)).differentiableAt (by norm_num)).hasFDerivAt
        have hcomp := (ContinuousLinearMap.mulLeftRight ℝ ℂ u₀ 1).hasFDerivAt.comp (Ψr w) hd
        have heq_fn : (⇑(ContinuousLinearMap.mulLeftRight ℝ ℂ u₀ 1) ∘ Φ) = Φr := by
          ext ζ; simp [Φr]
        rw [heq_fn] at hcomp
        exact hcomp.fderiv
      rw [hfd_r]
      exact ⟨fun v₁ v₂ hv ↦ h1.1 (mul_left_cancel₀ hu₀_ne (by simpa using hv)),
        fun y ↦ by obtain ⟨v, hv⟩ := h1.2 (u₀⁻¹ * y); exact ⟨v, by
          change u₀ * fderiv ℝ Φ (Ψr w) v * 1 = y
          rw [mul_one, hv, ← mul_assoc, mul_inv_cancel₀ hu₀_ne, one_mul]⟩⟩
    let L : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
    have hΦr_at : ContDiffAt ℝ ∞ Φr (Ψr w) := by
      have h1 := (ContinuousLinearMap.mulLeftRight ℝ ℂ u₀ 1).contDiff.contDiffAt.comp (Ψr w)
        (hΦ_sm.contDiffAt (hΩC_open.mem_nhds hzΩ))
      have heq_fn : (⇑(ContinuousLinearMap.mulLeftRight ℝ ℂ u₀ 1) ∘ Φ) = Φr := by
        ext ζ; simp [Φr]
      rwa [heq_fn] at h1
    have hfd_eq : HasFDerivAt Φr (L : ℂ →L[ℝ] ℂ) (Ψr w) :=
      (hΦr_at.differentiableAt (by norm_num)).hasFDerivAt
    have hΦr_1 : ContDiffAt ℝ 1 Φr (Ψr w) := hΦr_at.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hstrict := hΦr_1.hasStrictFDerivAt (f' := (L : ℂ →L[ℝ] ℂ)) hfd_eq one_ne_zero
    have hinv_cd : ContDiffAt ℝ 1 (hstrict.localInverse Φr L (Ψr w)) (Φr (Ψr w)) :=
      hΦr_1.to_localInverse (f' := L) hfd_eq one_ne_zero
    rw [hΨr_right w hwA] at hinv_cd
    have heq_ev : Ψr =ᶠ[𝓝 w] hstrict.localInverse Φr L (Ψr w) := by
      have hmem_t : ∀ᶠ y in 𝓝 w, hstrict.localInverse Φr L (Ψr w) y ∈ ΩC :=
        (hinv_cd.continuousAt).tendsto.eventually (by
          have h0 : hstrict.localInverse Φr L (Ψr w) (Φr (Ψr w)) = Ψr w :=
            hstrict.localInverse_apply_image
          rw [hΨr_right w hwA] at h0
          rw [h0]
          exact hΩC_open.mem_nhds hzΩ)
      have hri := hstrict.eventually_right_inverse
      rw [hΨr_right w hwA] at hri
      filter_upwards [hri, hmem_t,
        ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds hwA]
        with y hyr hyΩ hyA
      have hyr' : Φr (hstrict.localInverse Φr L (Ψr w) y) = y := hyr
      exact hΦr_bij.injOn (hΨr_mem y hyA) hyΩ ((hΨr_right y hyA).trans hyr'.symm)
    exact (hinv_cd.congr_of_eventuallyEq heq_ev).contDiffWithinAt
  let u : ℂ → ℝ := fun w ↦ g_k (p2ToComplex.symm (Ψr w))
  have hu_c1 : ContDiffOn ℝ 1 u U_img := fun w hw ↦
    (((hgk_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt ((annulusOpen ε_k r₀).isOpen.mem_nhds (hΨr_maps_out w hw))).comp w
      (p2ToComplex.symm.contDiff.contDiffAt.comp w (hΨr_c1.contDiffAt (hU_open.mem_nhds hw)))).contDiffWithinAt
  -- Helper: any sequence `y_m ∈ U_img` converging to `w` has `x_m := p2ToComplex.symm (Ψr y_m)`
  -- accumulating only on `sphere 0 ε_k` (when `w ∈ frontier U_img ∩ ball 0 1`) or `sphere 0 r₀` (when `w ∈ sphere 0 1`).
  have hlim_of_seq : ∀ {w : ℂ} {s : Set P2} {L : ℝ},
      (∀ x ∈ s, Tendsto g_k (𝓝[(annulusOpen ε_k r₀ : Set P2)] x) (𝓝 L)) →
      (∀ x_lim : P2, x_lim ∈ closure (annulusOpen ε_k r₀ : Set P2) →
        (∀ seq : ℕ → P2, (∀ m, seq m ∈ (annulusOpen ε_k r₀ : Set P2)) →
          Tendsto seq atTop (𝓝 x_lim) →
          Tendsto (fun m ↦ Φr (p2ToComplex (seq m))) atTop (𝓝 w) → x_lim ∈ s)) →
      Tendsto u (𝓝[U_img] w) (𝓝 L) := by
    intro w s L hgk_lim hacc
    rw [tendsto_iff_seq_tendsto]
    intro y_seq hy_lim
    have hy_U : ∀ᶠ m in atTop, y_seq m ∈ U_img := tendsto_nhdsWithin_iff.mp hy_lim |>.2
    have hy_w : Tendsto y_seq atTop (𝓝 w) := tendsto_nhdsWithin_iff.mp hy_lim |>.1
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hns.eventually hy_U)
    let x_seq : ℕ → P2 := fun m ↦ p2ToComplex.symm (Ψr (y_seq (ns (m + N))))
    have hx_mem : ∀ m, x_seq m ∈ (annulusOpen ε_k r₀ : Set P2) := fun m ↦
      hΨr_maps_out _ (hN (m + N) (Nat.le_add_left N m))
    obtain ⟨x_lim, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : P2) r₀).tendsto_subseq
      fun m ↦ mem_closedBall_zero_iff.mpr (p2_mem_annulusOpen.mp (hx_mem m)).2.le
    have hx_cl : x_lim ∈ closure (annulusOpen ε_k r₀ : Set P2) :=
      mem_closure_of_tendsto hφ_lim (Filter.Eventually.of_forall fun m ↦ hx_mem (φ m))
    have hΦ_seq : Tendsto (fun m ↦ Φr (p2ToComplex (x_seq (φ m)))) atTop (𝓝 w) := by
      have heq : (fun m ↦ Φr (p2ToComplex (x_seq (φ m)))) = fun m ↦ y_seq (ns (φ m + N)) := by
        ext m; dsimp [x_seq]
        rw [p2ToComplex.apply_symm_apply, hΨr_right _ (by
          obtain ⟨z, ⟨x, hx, hxz⟩, hyz⟩ := hN (φ m + N) (Nat.le_add_left N (φ m))
          have hz_in : z ∈ ΩC := hxz ▸ ⟨x, p2_mem_annulusOpen.mpr ⟨hεnk.trans (p2_mem_annulusOpen.mp hx).1, (p2_mem_annulusOpen.mp hx).2⟩, rfl⟩
          exact hyz ▸ hΦr_bij.mapsTo hz_in)]
      rw [heq]
      exact hy_w.comp (hns.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop))
    have hx_s : x_lim ∈ s := hacc x_lim hx_cl (fun m ↦ x_seq (φ m)) (fun m ↦ hx_mem (φ m)) hφ_lim hΦ_seq
    refine ⟨fun m ↦ φ m + N, ?_⟩
    have := (hgk_lim x_lim hx_s).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Filter.Eventually.of_forall fun m ↦ hx_mem (φ m)))
    exact this
  have hu_in : ∀ w ∈ frontier U_img, w ∈ ball (0 : ℂ) 1 → Tendsto u (𝓝[U_img] w) (𝓝 1) := by
    intro w hw_fr hw_ball
    refine hlim_of_seq hgk_in fun x_lim hx_cl seq hseq_mem hseq_lim hΦ_lim ↦ ?_
    have hx_bd := p2_closure_annulusOpen_subset hx_cl
    have hge : ε_k ≤ ‖x_lim‖ := by
      have := hx_bd.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; exact this
    have hle : ‖x_lim‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_bd.1
    by_cases hlt_r : ‖x_lim‖ < r₀
    · by_cases hgt_k : ε_k < ‖x_lim‖
      · exfalso
        have hx_out : x_lim ∈ Ω_out := p2_mem_annulusOpen.mpr ⟨hgt_k, hlt_r⟩
        have hx_Ωn : x_lim ∈ (annulusOpen ε_n r₀ : Set P2) :=
          p2_mem_annulusOpen.mpr ⟨hεnk.trans hgt_k, hlt_r⟩
        have hw_eq : Φr (p2ToComplex x_lim) = w :=
          tendsto_nhds_unique
            ((((hΦ_sm.continuousOn.continuousAt (hΩC_open.mem_nhds ⟨x_lim, hx_Ωn, rfl⟩)).tendsto.const_mul u₀).comp
              (p2ToComplex.continuous.continuousAt.tendsto.comp hseq_lim)))
            hΦ_lim
        have hw_U : w ∈ U_img := ⟨p2ToComplex x_lim, ⟨x_lim, hx_out, rfl⟩, hw_eq⟩
        exact hw_fr.2 (by rwa [hU_open.interior_eq])
      · rw [Metric.mem_sphere, dist_zero_right]; linarith
    · exfalso
      have hsph : x_lim ∈ Metric.sphere (0 : P2) r₀ := by rw [Metric.mem_sphere, dist_zero_right]; linarith
      have hwn_lim : Tendsto (fun m ↦ ‖Φr (p2ToComplex (seq m))‖) atTop (𝓝 1) := by
        have hv_l := (hvn_out x_lim hsph).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
          (Filter.Eventually.of_forall fun m ↦ p2_mem_annulusOpen.mpr
            ⟨hεnk.trans (p2_mem_annulusOpen.mp (hseq_mem m)).1, (p2_mem_annulusOpen.mp (hseq_mem m)).2⟩))
        have hexp_l : Tendsto (fun m ↦ Real.exp (-v_n (seq m))) atTop (𝓝 1) := by
          have := (Real.continuous_exp.continuousAt.tendsto.comp hv_l.neg)
          rw [neg_zero, Real.exp_zero] at this
          exact this
        exact hexp_l.congr fun m ↦ by
          rw [hΦr_norm, (hΦ_norm_ne _ ⟨seq m, p2_mem_annulusOpen.mpr
            ⟨hεnk.trans (p2_mem_annulusOpen.mp (hseq_mem m)).1, (p2_mem_annulusOpen.mp (hseq_mem m)).2⟩, rfl⟩).1,
            p2ToComplex.symm_apply_apply]
      have hw1 : ‖w‖ = 1 := tendsto_nhds_unique hΦ_lim.norm hwn_lim
      have hlt1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
      linarith
  have hu_out : ∀ w ∈ Metric.sphere (0 : ℂ) 1, Tendsto u (𝓝[U_img] w) (𝓝 0) := by
    intro w hw_sph
    have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_sph
    refine hlim_of_seq hgk_out fun x_lim hx_cl seq hseq_mem hseq_lim hΦ_lim ↦ ?_
    have hx_bd := p2_closure_annulusOpen_subset hx_cl
    have hge : ε_k ≤ ‖x_lim‖ := by
      have := hx_bd.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; exact this
    have hle : ‖x_lim‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_bd.1
    by_cases hlt_r : ‖x_lim‖ < r₀
    · exfalso
      have hx_Ωn : x_lim ∈ (annulusOpen ε_n r₀ : Set P2) :=
        p2_mem_annulusOpen.mpr ⟨hεnk.trans_le hge, hlt_r⟩
      have hw_eq : Φr (p2ToComplex x_lim) = w :=
        tendsto_nhds_unique
          ((((hΦ_sm.continuousOn.continuousAt (hΩC_open.mem_nhds ⟨x_lim, hx_Ωn, rfl⟩)).tendsto.const_mul u₀).comp
            (p2ToComplex.continuous.continuousAt.tendsto.comp hseq_lim)))
          hΦ_lim
      have hlt1 : ‖w‖ < 1 := hw_eq ▸ (hΦr_bij.mapsTo ⟨x_lim, hx_Ωn, rfl⟩).2
      linarith
    · rw [Metric.mem_sphere, dist_zero_right]; linarith
  -- Conformal energy equality: ∫⁻_{U_img} ‖fderiv ℝ u‖² = ENNReal.ofReal F_k
  have hu_en : ∫⁻ w in U_img, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) = ENNReal.ofReal F_k := by
    let ΩkC : Set ℂ := p2ToComplex '' Ω_out
    have hU_eq : U_img = Φr '' ΩkC := rfl
    have heq_Φr : (⇑(ContinuousLinearMap.mulLeftRight ℝ ℂ u₀ 1) ∘ Φ) = Φr := by
      ext ζ; simp [Φr]
    rw [hU_eq, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (show MeasurableSet ΩkC from (p2ToComplex.toHomeomorph.isOpenMap _ (annulusOpen ε_k r₀).isOpen).measurableSet)
      (fun z hz ↦ by
        have hzΩ : z ∈ ΩC := by
          obtain ⟨x, hx, rfl⟩ := hz
          exact ⟨x, p2_mem_annulusOpen.mpr ⟨hεnk.trans (p2_mem_annulusOpen.mp hx).1, (p2_mem_annulusOpen.mp hx).2⟩, rfl⟩
        have hd := ((ContinuousLinearMap.mulLeftRight ℝ ℂ u₀ 1).hasFDerivAt.comp z
          ((hΦ_sm.contDiffAt (hΩC_open.mem_nhds hzΩ)).differentiableAt (by simp)).hasFDerivAt)
        rw [heq_Φr] at hd
        exact hd.hasFDerivWithinAt)
      (fun z₁ hz₁ z₂ hz₂ heq ↦ hΦr_bij.injOn
        (by obtain ⟨x, hx, rfl⟩ := hz₁; exact ⟨x, p2_mem_annulusOpen.mpr ⟨hεnk.trans (p2_mem_annulusOpen.mp hx).1, (p2_mem_annulusOpen.mp hx).2⟩, rfl⟩)
        (by obtain ⟨x, hx, rfl⟩ := hz₂; exact ⟨x, p2_mem_annulusOpen.mpr ⟨hεnk.trans (p2_mem_annulusOpen.mp hx).1, (p2_mem_annulusOpen.mp hx).2⟩, rfl⟩)
        heq)]
    have hmp := p2ToComplex.measurePreserving
    rw [← hmp.setLIntegral_comp_preimage_emb p2ToComplex.toHomeomorph.toMeasurableEquiv.measurableEmbedding,
      p2ToComplex.injective.preimage_image _, ← hgk_en]
    refine setLIntegral_congr_fun (annulusOpen ε_k r₀).isOpen.measurableSet fun x hx ↦ ?_
    have hxΩ : x ∈ (annulusOpen ε_n r₀ : Set P2) :=
      p2_mem_annulusOpen.mpr ⟨hεnk.trans (p2_mem_annulusOpen.mp hx).1, (p2_mem_annulusOpen.mp hx).2⟩
    have hzΩ : p2ToComplex x ∈ ΩC := ⟨x, hxΩ, rfl⟩
    have hΦr_J : ∀ v : ℂ, fderiv ℝ Φr (p2ToComplex x) (hodgeACS f x v) = Complex.I * fderiv ℝ Φr (p2ToComplex x) v := by
      intro v
      have hfd_r : fderiv ℝ Φr (p2ToComplex x) = (ContinuousLinearMap.mulLeftRight ℝ ℂ u₀ 1).comp (fderiv ℝ Φ (p2ToComplex x)) := by
        have hd := ((ContinuousLinearMap.mulLeftRight ℝ ℂ u₀ 1).hasFDerivAt.comp (p2ToComplex x)
          ((hΦ_sm.contDiffAt (hΩC_open.mem_nhds hzΩ)).differentiableAt (by simp)).hasFDerivAt)
        rw [heq_Φr] at hd; exact hd.fderiv
      rw [hfd_r]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, mul_one]
      have hj := hΦ_J (p2ToComplex x) hzΩ v; rw [p2ToComplex.symm_apply_apply] at hj; rw [hj]; ring
    have hcov_eq := (conformal_dirichlet_energy_density_eq (hf_imm x (hsub_ann hxΩ)) hΦr_J
      (fderiv ℝ u (Φr (p2ToComplex x)))).2
    have hcomp_eq : (fun z : ℂ ↦ u (Φr z)) =ᶠ[𝓝 (p2ToComplex x)] fun z ↦ g_k (p2ToComplex.symm z) := by
      filter_upwards [hΩC_open.mem_nhds hzΩ] with z hz
      simp [u, hΨr_left z hz]
    have hgk_d : HasFDerivAt g_k (fderiv ℝ g_k (p2ToComplex.symm (p2ToComplex x))) (p2ToComplex.symm (p2ToComplex x)) := by
      rw [p2ToComplex.symm_apply_apply]
      exact ((hgk_cd.contDiffAt ((annulusOpen ε_k r₀).isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hcomp_fd := hcomp_eq.fderiv_eq.trans ((hgk_d.comp (p2ToComplex x) p2ToComplex.symm.hasFDerivAt).fderiv)
    have hΦ_d_x := ((hΦ_sm.contDiffAt (hΩC_open.mem_nhds hzΩ)).differentiableAt (by simp)).hasFDerivAt
    have hΦr_d_x : HasFDerivAt Φr ((ContinuousLinearMap.mulLeftRight ℝ ℂ u₀ 1).comp (fderiv ℝ Φ (p2ToComplex x))) (p2ToComplex x) := by
      have h0 := (ContinuousLinearMap.mulLeftRight ℝ ℂ u₀ 1).hasFDerivAt.comp (p2ToComplex x) hΦ_d_x
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        change Φr z = u₀ * Φ z * 1; simp [Φr])
    have hcomp_fd' := (((hu_c1.contDiffAt (hU_open.mem_nhds ⟨p2ToComplex x, ⟨x, hx, rfl⟩, rfl⟩)).differentiableAt (by simp)).hasFDerivAt.comp
      (p2ToComplex x) hΦr_d_x).fderiv
    have hgrad_eq : WithLp.toLp 2 ![fderiv ℝ u (Φr (p2ToComplex x)) (fderiv ℝ Φr (p2ToComplex x) 1),
        fderiv ℝ u (Φr (p2ToComplex x)) (fderiv ℝ Φr (p2ToComplex x) Complex.I)] = ∇ g_k x := by
      have hfd_r : fderiv ℝ Φr (p2ToComplex x) = (ContinuousLinearMap.mulLeftRight ℝ ℂ u₀ 1).comp (fderiv ℝ Φ (p2ToComplex x)) :=
        hΦr_d_x.fderiv
      have h1 := DFunLike.congr_fun (hcomp_fd'.symm.trans hcomp_fd) 1
      have h2 := DFunLike.congr_fun (hcomp_fd'.symm.trans hcomp_fd) Complex.I
      have hfd_r' : fderiv ℝ Φr (p2ToComplex x) = (ContinuousLinearMap.mulLeftRight ℝ ℂ u₀ 1).comp (fderiv ℝ Φ (p2ToComplex x)) := hfd_r
      have he0 : p2ToComplex.symm 1 = p2E0 := by apply p2ToComplex.injective; simp
      have he1 : p2ToComplex.symm Complex.I = p2E1 := by apply p2ToComplex.injective; simp
      ext i; fin_cases i
      · change fderiv ℝ u (Φr (p2ToComplex x)) (fderiv ℝ Φr (p2ToComplex x) 1) = (∇ g_k x).ofLp 0
        rw [p2_gradient_apply_0']
        have hl : fderiv ℝ u (Φr (p2ToComplex x)) (fderiv ℝ Φr (p2ToComplex x) 1) =
            fderiv ℝ g_k (p2ToComplex.symm (p2ToComplex x)) (p2ToComplex.symm 1) := by
          rw [hfd_r']; exact h1
        rw [hl, p2ToComplex.symm_apply_apply, he0]
      · change fderiv ℝ u (Φr (p2ToComplex x)) (fderiv ℝ Φr (p2ToComplex x) Complex.I) = (∇ g_k x).ofLp 1
        rw [p2_gradient_apply_1']
        have hl : fderiv ℝ u (Φr (p2ToComplex x)) (fderiv ℝ Φr (p2ToComplex x) Complex.I) =
            fderiv ℝ g_k (p2ToComplex.symm (p2ToComplex x)) (p2ToComplex.symm Complex.I) := by
          rw [hfd_r']; exact h2
        rw [hl, p2ToComplex.symm_apply_apply, he1]
    rw [hgrad_eq] at hcov_eq
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, ← hΦr_d_x.fderiv]
    exact congrArg ENNReal.ofReal hcov_eq
  -- Apply vertical-segment capacity bound!
  have hcap := r_star_le_two_mul_dirichlet_energy hr_pos hr_lt hS_cpt hS_conn hS_sub
    (Or.inl (mem_closedBall_self (Real.exp_pos _).le))
    (Or.inr ⟨p2ToComplex x_n, ⟨x_n, ⟨(p2_mem_annulusOpen.mp hxn).1, hxn_le⟩, rfl⟩, hu₀_wn⟩)
    hU_open hdisj hcover hu_c1 hu_in hu_out
  rw [hu_en, show (2 : ℝ≥0∞) * ENNReal.ofReal F_k = ENNReal.ofReal (2 * F_k) by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num] at hcap
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have hnn : 0 ≤ ENNReal.toReal (ENNReal.ofReal F_k) := ENNReal.toReal_nonneg
    have h0 : 0 ≤ F_k := by
      by_contra hlt; push Not at hlt
      have : ENNReal.ofReal F_k = 0 := ENNReal.ofReal_of_nonpos hlt.le
      rw [this] at hgk_en
      -- if F_k < 0, then 2 * F_k < 0 < r_star, impossible since ENNReal.ofReal r_star ≤ 0!
      rw [this] at hu_en
      exact (ENNReal.ofReal_pos.mpr hr_pos).not_ge (by simpa [this] using hcap)
    linarith)).mp hcap

/-- Chain rule for `pbAreaDensity`: `pbAreaDensity (f ∘ g) y = pbAreaDensity f (g y) * |det Dg(y)|`. -/
private lemma pbAreaDensity_comp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : P2 → E} {g : P2 → P2} {y : P2}
    (hf : DifferentiableAt ℝ f (g y)) (hg : DifferentiableAt ℝ g y) :
    pbAreaDensity (f ∘ g) y = pbAreaDensity f (g y) * |(fderiv ℝ g y).det| := by
  have hfd : fderiv ℝ (f ∘ g) y = (fderiv ℝ f (g y)).comp (fderiv ℝ g y) :=
    (hf.hasFDerivAt.comp y hg.hasFDerivAt).fderiv
  let A := fderiv ℝ f (g y)
  let B := fderiv ℝ g y
  have hAB0 : A (B p2E0) = (B p2E0 0) • A p2E0 + (B p2E0 1) • A p2E1 := by
    have := congrArg A (p2_eq_lin_comb' (B p2E0))
    simpa [map_add, map_smul] using this
  have hAB1 : A (B p2E1) = (B p2E1 0) • A p2E0 + (B p2E1 1) • A p2E1 := by
    have := congrArg A (p2_eq_lin_comb' (B p2E1))
    simpa [map_add, map_smul] using this
  have hdet_B : B.det = B p2E0 0 * B p2E1 1 - B p2E1 0 * B p2E0 1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [show B.det = LinearMap.det B.toLinearMap from rfl, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have hm := LinearMap.toMatrix_apply b b B.toLinearMap
    simp only [hm, b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    rfl
  have hdet_eq : pbDet (f ∘ g) y = pbDet f (g y) * B.det ^ 2 := by
    simp only [pbDet, pbG11, pbG12, pbG22, hfd, ContinuousLinearMap.comp_apply,
      show fderiv ℝ f (g y) = A from rfl, show fderiv ℝ g y = B from rfl,
      hAB0, hAB1, hdet_B]
    simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (A p2E1) (A p2E0)]
    ring
  rw [pbAreaDensity, pbAreaDensity, hdet_eq, Real.sqrt_mul (by
    have hcs : |⟪A p2E0, A p2E1⟫_ℝ| ≤ ‖A p2E0‖ * ‖A p2E1‖ := abs_real_inner_le_norm (A p2E0) (A p2E1)
    have hsq : ⟪A p2E0, A p2E1⟫_ℝ ^ 2 ≤ (‖A p2E0‖ * ‖A p2E1‖) ^ 2 := by
      rw [← sq_abs ⟪A p2E0, A p2E1⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    dsimp only [pbDet, pbG11, pbG12, pbG22]
    rw [mul_pow] at hsq
    change 0 ≤ ‖A p2E0‖ ^ 2 * ‖A p2E1‖ ^ 2 - ⟪A p2E0, A p2E1⟫_ℝ ^ 2
    linarith),
    Real.sqrt_sq_eq_abs]

set_option maxHeartbeats 400000 in
/-- **Main global annular conformal uniformization theorem (Section 5d)**:
Given a smooth radial immersion `f : P2 → E` on `ball 0 1 \ {0}` with `‖f x - c‖ = r_end * ‖x‖`
and quadratic area bound on `ball 0 r \ {0}`, produces:
- the positive smooth `hodgeMatrix`-harmonic potential `v` on `annulusOpen 0 (1 / 2)`,
- a smooth diffeomorphism `Ψ : ℂ → P2` from `𝔻* = ball 0 1 \ {0}` onto `annulusOpen 0 (1 / 2)`
  with `‖w‖ = exp(-v (Ψ w))` everywhere on `𝔻*`,
such that `F := f ∘ Ψ` is `C^∞`, conformal, and an immersion on `𝔻*`, has finite Dirichlet energy
`∫_{ball 0 (3 / 4)} ‖fderiv ℝ F w‖ ^ 2 < ∞`, and satisfies `Tendsto F (𝓝[≠] 0) (𝓝 c)`. -/
public theorem exists_conformal_uniformization_on_punctured_disc
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : P2 → E} {c : E} {r_end A₀ : ℝ}
    (hr_end : 0 < r_end) (hA₀ : 0 ≤ A₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (ball (0 : P2) 1 \ {0}))
    (hf_imm : ∀ x ∈ ball (0 : P2) 1 \ {0}, Injective (fderiv ℝ f x))
    (hf_rad : ∀ x ∈ ball (0 : P2) 1 \ {0}, ‖f x - c‖ = r_end * ‖x‖)
    (harea : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫⁻ x in ball (0 : P2) r \ {0}, ENNReal.ofReal (pbAreaDensity f x) ≤
        ENNReal.ofReal (A₀ * r ^ 2)) :
    let r₀ : ℝ := 1 / 2
    let punctured : Set ℂ := ball (0 : ℂ) 1 \ {0}
    ∃ (v : P2 → ℝ) (Ψ : ℂ → P2),
      ContDiffOn ℝ ∞ v (annulusOpen 0 r₀ : Set P2) ∧
      (∀ x ∈ (annulusOpen 0 r₀ : Set P2), 0 < v x) ∧
      ContDiffOn ℝ ∞ Ψ punctured ∧
      BijOn Ψ punctured (annulusOpen 0 r₀ : Set P2) ∧
      (∀ w ∈ punctured, Bijective (fderiv ℝ Ψ w)) ∧
      (∀ w ∈ punctured, ‖w‖ = Real.exp (-v (Ψ w))) ∧
      ContDiffOn ℝ ∞ (f ∘ Ψ) punctured ∧
      (∀ w ∈ punctured,
        ‖fderiv ℝ (f ∘ Ψ) w 1‖ = ‖fderiv ℝ (f ∘ Ψ) w Complex.I‖ ∧
        ⟪fderiv ℝ (f ∘ Ψ) w 1, fderiv ℝ (f ∘ Ψ) w Complex.I⟫_ℝ = 0 ∧
        Injective (fderiv ℝ (f ∘ Ψ) w)) ∧
      IntegrableOn (fun w : ℂ ↦ ‖fderiv ℝ (f ∘ Ψ) w‖ ^ 2) (ball (0 : ℂ) (3 / 4)) ∧
      Tendsto (f ∘ Ψ) (𝓝[≠] 0) (𝓝 c) ∧
      Tendsto Ψ (𝓝[≠] 0) (𝓝 0) ∧
      (∀ ρ_in ∈ Ioo (0 : ℝ) r₀, ∃ ρ_out ∈ Ioo (0 : ℝ) 1,
        ∀ w ∈ punctured, ‖Ψ w‖ ≤ ρ_in → ‖w‖ ≤ ρ_out) := by
  intro r₀ punctured
  let r₁ : ℝ := 1 / 4
  let r_mid : ℝ := 3 / 8
  let a := hodgeMatrix f
  let U : Set P2 := ball (0 : P2) 1 \ {0}
  have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  let K : ℕ → Set P2 := fun k ↦
    closedBall (0 : P2) (r₀ - r₁ / ((k : ℝ) + 4)) \ ball (0 : P2) (r₁ / ((k : ℝ) + 2))
  obtain ⟨ε_seq, g_seq, F_seq, v, hε_mem, hε_lim, hF_pos, hF_lim,
    hg_cd, hg_props, hg_in, hg_out, hg_flux, hg_en,
    hv_cd, hv_props, hv_flux, hv_out, hconv⟩ :=
    exists_harmonic_potential_on_punctured_disc hr_end hA₀ hf_smooth hf_imm hf_rad harea
  let v_n : ℕ → P2 → ℝ := fun n x ↦ (2 * Real.pi / F_seq n) * g_seq n x
  let M_n : ℕ → ℝ := fun n ↦ 2 * Real.pi / F_seq n
  let Φ_n : ℕ → ℂ → ℂ := fun n ↦ harmonicConjExp a (v_n n) r_mid
  let Φ : ℂ → ℂ := harmonicConjExp a v r_mid
  let ΩC : Set ℂ := p2ToComplex '' (annulusOpen 0 r₀ : Set P2)
  let Ω_n : ℕ → Set ℂ := fun n ↦ p2ToComplex '' (annulusOpen (ε_seq n) r₀ : Set P2)
  let A_n : ℕ → Set ℂ := fun n ↦ {w : ℂ | Real.exp (-M_n n) < ‖w‖ ∧ ‖w‖ < 1}
  have hM_pos : ∀ n, 0 < M_n n := fun n ↦ div_pos (by linarith [Real.pi_pos]) (hF_pos n)
  have hM_top : Tendsto M_n atTop atTop := by
    dsimp only [M_n]
    exact Filter.Tendsto.const_mul_atTop (by linarith [Real.pi_pos])
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hF_lim
        (Filter.Eventually.of_forall hF_pos)))
  have hexpM_lim : Tendsto (fun n ↦ Real.exp (-M_n n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hM_top)
  have hsub_0 : (annulusOpen 0 r₀ : Set P2) ⊆ U := fun x hx ↦
    ⟨by rw [Metric.mem_ball, dist_zero_right]; have := (p2_mem_annulusOpen.mp hx).2; dsimp [r₀] at this; linarith,
     by intro h0; have := (p2_mem_annulusOpen.mp hx).1; rw [h0, norm_zero] at this; linarith⟩
  have hsub_n : ∀ n, (annulusOpen (ε_seq n) r₀ : Set P2) ⊆ U := fun n x hx ↦
    ⟨by rw [Metric.mem_ball, dist_zero_right]; have := (p2_mem_annulusOpen.mp hx).2; dsimp [r₀] at this; linarith,
     by intro h0; have := (p2_mem_annulusOpen.mp hx).1; rw [h0, norm_zero] at this; linarith [(hε_mem n).1]⟩
  have hrmid_0 : r_mid ∈ Ioo (0 : ℝ) r₀ := by norm_num [r_mid, r₀]
  have hrmid_n : ∀ n, r_mid ∈ Ioo (ε_seq n) r₀ := fun n ↦
    ⟨(hε_mem n).2.trans (by norm_num [r₁, r_mid]), by norm_num [r_mid, r₀]⟩
  have hrmid_K : ∀ k : ℕ, r_mid ∈ Icc (r₁ / ((k : ℝ) + 2)) (r₀ - r₁ / ((k : ℝ) + 4)) := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    constructor
    · dsimp [r₁, r_mid]; rw [div_le_iff₀ (by linarith)]; linarith
    · dsimp [r₁, r₀, r_mid]; rw [le_sub_iff_add_le]
      have : (1 / 4 : ℝ) / ((k : ℝ) + 4) ≤ 1 / 8 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
  have hΩC_open : IsOpen ΩC := p2ToComplex.toHomeomorph.isOpenMap _ (annulusOpen 0 r₀).isOpen
  have ⟨hΦ_sm, hΦ_J, _, _, hΦ_norm_ne⟩ :=
    exists_harmonic_conjugate_exp hU_open hf_smooth hf_imm le_rfl hrmid_0 hsub_0 hv_cd
      (fun x hx ↦ (hv_props x hx).1) hv_flux
  -- Finite-annulus properties for each n
  have hvn_props : ∀ n,
      ContDiffOn ℝ ∞ (v_n n) (annulusOpen (ε_seq n) r₀ : Set P2) ∧
      (∀ x ∈ (annulusOpen (ε_seq n) r₀ : Set P2), varDivGrad a (v_n n) x = 0) ∧
      (∀ x ∈ (annulusOpen (ε_seq n) r₀ : Set P2), 0 ≤ v_n n x ∧ v_n n x ≤ M_n n) ∧
      (∀ x ∈ Metric.sphere (0 : P2) (ε_seq n), Tendsto (v_n n) (𝓝[(annulusOpen (ε_seq n) r₀ : Set P2)] x) (𝓝 (M_n n))) ∧
      (∀ x ∈ Metric.sphere (0 : P2) r₀, Tendsto (v_n n) (𝓝[(annulusOpen (ε_seq n) r₀ : Set P2)] x) (𝓝 0)) ∧
      (∀ ρ ∈ Ioo (ε_seq n) r₀, fluxAt a (v_n n) ρ = 2 * Real.pi) := by
    intro n
    refine ⟨contDiffOn_const.mul (hg_cd n), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hgr_eq : ∀ y ∈ (annulusOpen (ε_seq n) r₀ : Set P2), ∇ (v_n n) y = M_n n • ∇ (g_seq n) y := by
        intro y hy
        have hdy : DifferentiableAt ℝ (g_seq n) y :=
          ((hg_cd n).contDiffAt ((annulusOpen (ε_seq n) r₀).isOpen.mem_nhds hy)).differentiableAt (by simp)
        rw [gradient, gradient, show v_n n = fun z ↦ M_n n * g_seq n z from rfl,
          fderiv_const_mul hdy, map_smul]
      have hcomp (k : Fin 2) : (fun y ↦ (a y *ᵥ (∇ (v_n n) y).ofLp) k) =ᶠ[𝓝 x]
          fun y ↦ M_n n * (a y *ᵥ (∇ (g_seq n) y).ofLp) k := by
        filter_upwards [(annulusOpen (ε_seq n) r₀).isOpen.mem_nhds hx] with y hy
        rw [hgr_eq y hy]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hd (k : Fin 2) : DifferentiableAt ℝ (fun y ↦ (a y *ᵥ (∇ (g_seq n) y).ofLp) k) x := by
        have ha_c := (contDiffOn_pb_and_hodgeMatrix hU_open hf_smooth hf_imm).2.2.2.2.2
        have hfd := (((hg_cd n).contDiffAt ((annulusOpen (ε_seq n) r₀).isOpen.mem_nhds hx)).of_le
          (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).fderiv_right
          (m := (1 : ℕ∞ω)) (by norm_num) |>.differentiableAt (by norm_num)
        have heq : (fun y ↦ (a y *ᵥ (∇ (g_seq n) y).ofLp) k) =
            fun y ↦ a y k 0 * fderiv ℝ (g_seq n) y p2E0 + a y k 1 * fderiv ℝ (g_seq n) y p2E1 := by
          ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p2_gradient_apply_0', p2_gradient_apply_1']
        rw [heq]
        exact (((ha_c k 0).contDiffAt (hU_open.mem_nhds (hsub_n n hx))).differentiableAt (by norm_num) |>.mul
          ((ContinuousLinearMap.apply ℝ ℝ p2E0).differentiableAt.comp x hfd)).add
          (((ha_c k 1).contDiffAt (hU_open.mem_nhds (hsub_n n hx))).differentiableAt (by norm_num) |>.mul
          ((ContinuousLinearMap.apply ℝ ℝ p2E1).differentiableAt.comp x hfd))
      rw [varDivGrad, (hcomp 0).fderiv_eq, (hcomp 1).fderiv_eq, fderiv_const_mul (hd 0), fderiv_const_mul (hd 1)]
      have h0 := (hg_props n x hx).1; rw [varDivGrad] at h0
      simp only [smul_apply, smul_eq_mul]
      rw [show M_n n * (fderiv ℝ (fun y ↦ (a y *ᵥ (∇ (g_seq n) y).ofLp) 0) x) p2E0 +
          M_n n * (fderiv ℝ (fun y ↦ (a y *ᵥ (∇ (g_seq n) y).ofLp) 1) x) p2E1 =
        M_n n * ((fderiv ℝ (fun y ↦ (a y *ᵥ (∇ (g_seq n) y).ofLp) 0) x) p2E0 +
          (fderiv ℝ (fun y ↦ (a y *ᵥ (∇ (g_seq n) y).ofLp) 1) x) p2E1) by ring, h0, mul_zero]
    · intro x hx
      have ⟨_, h0, h1⟩ := hg_props n x hx
      exact ⟨mul_nonneg (hM_pos n).le h0, by dsimp [v_n, M_n]; nlinarith [hM_pos n]⟩
    · intro x hx
      have h1 := (hg_in n x hx).const_mul (M_n n)
      rw [mul_one] at h1
      exact h1
    · intro x hx
      have h1 := (hg_out n x hx).const_mul (M_n n)
      rw [mul_zero] at h1
      exact h1
    · intro ρ hρ
      have hgr_eq : ∀ y ∈ (annulusOpen (ε_seq n) r₀ : Set P2), ∇ (v_n n) y = M_n n • ∇ (g_seq n) y := by
        intro y hy
        have hdy : DifferentiableAt ℝ (g_seq n) y :=
          ((hg_cd n).contDiffAt ((annulusOpen (ε_seq n) r₀).isOpen.mem_nhds hy)).differentiableAt (by simp)
        rw [gradient, gradient, show v_n n = fun z ↦ M_n n * g_seq n z from rfl,
          fderiv_const_mul hdy, map_smul]
      dsimp only [fluxAt]
      have heq : (fun θ ↦ ρ * dotProduct (polarDir θ).ofLp (a (ρ • polarDir θ) *ᵥ (∇ (v_n n) (ρ • polarDir θ)).ofLp)) =
          fun θ ↦ M_n n * (ρ * dotProduct (polarDir θ).ofLp (a (ρ • polarDir θ) *ᵥ (∇ (g_seq n) (ρ • polarDir θ)).ofLp)) := by
        ext θ
        have hmem : ρ • polarDir θ ∈ (annulusOpen (ε_seq n) r₀ : Set P2) := p2_mem_annulusOpen.mpr <| by
          rw [norm_smul, Real.norm_of_nonneg (lt_trans (hε_mem n).1 hρ.1).le, polarDir_norm, mul_one]; exact hρ
        rw [hgr_eq _ hmem]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [heq, intervalIntegral.integral_const_mul]
      have hfl := hg_flux n ρ hρ; dsimp only [fluxAt] at hfl
      have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ρ * dotProduct (polarDir θ).ofLp (a (ρ • polarDir θ) *ᵥ (∇ (g_seq n) (ρ • polarDir θ)).ofLp) = -F_seq n := by
        linarith
      rw [hint_eq]; dsimp [M_n]; field_simp [(hF_pos n).ne']
  have hΦn_bij : ∀ n, BijOn (Φ_n n) (Ω_n n) (A_n n) ∧
      (∀ z ∈ Ω_n n, Bijective (fderiv ℝ (Φ_n n) z)) := fun n ↦ by
    have ⟨hcd, hdiv, hbd, hin, hout, hfl⟩ := hvn_props n
    have ⟨hb, hd, _⟩ := bijective_of_annulus_potential hU_open hf_smooth hf_imm (hε_mem n).1
      (hrmid_n n) (hM_pos n) (hsub_n n) hcd hdiv hbd hin hout hfl
    exact ⟨hb, hd⟩
  -- Uniform convergence Φ_n → Φ on p2ToComplex '' K k for every k
  have hΦ_unif : ∀ k, TendstoUniformlyOn Φ_n Φ atTop (p2ToComplex '' K k) := by
    intro k
    have hs₁_pos : 0 < r₁ / ((k : ℝ) + 2) := by dsimp [r₁]; positivity
    have hK_sub_U : K k ⊆ U := fun x hx ↦
      ⟨by rw [Metric.mem_ball, dist_zero_right]
          have : ‖x‖ ≤ r₀ - r₁ / ((k : ℝ) + 4) := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
          have : 0 < r₁ / ((k : ℝ) + 4) := by dsimp [r₁]; positivity
          dsimp [r₀] at *; linarith,
       fun h0 ↦ by
         have := hx.2; rw [h0, Metric.mem_ball, dist_zero_right, norm_zero] at this; exact this hs₁_pos⟩
    have hK_sub_0 : K k ⊆ (annulusOpen 0 r₀ : Set P2) := fun x hx ↦
      p2_mem_annulusOpen.mpr
        ⟨lt_of_lt_of_le hs₁_pos (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx.2)),
         (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1 : ‖x‖ ≤ r₀ - r₁ / ((k : ℝ) + 4)).trans_lt
           (sub_lt_self r₀ (by dsimp [r₁]; positivity))⟩
    have hgrad_seq_c : ∀ᶠ n in atTop, ContinuousOn (∇ (v_n n)) (K k) := by
      filter_upwards [hε_lim.eventually (Iio_mem_nhds hs₁_pos)] with n hn
      have hK_sub_n : K k ⊆ (annulusOpen (ε_seq n) r₀ : Set P2) := fun x hx ↦
        p2_mem_annulusOpen.mpr
          ⟨lt_of_lt_of_le hn (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx.2)),
           (p2_mem_annulusOpen.mp (hK_sub_0 hx)).2⟩
      have hfd := ((hvn_props n).1.fderiv_of_isOpen
        (annulusOpen (ε_seq n) r₀).isOpen (m := (0 : ℕ∞ω)) (by simp)).continuousOn.mono hK_sub_n
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun i ↦ by
          fin_cases i
          · exact ((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd).congr fun x _ ↦
              p2_gradient_apply_0' _ x
          · exact ((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd).congr fun x _ ↦
              p2_gradient_apply_1' _ x)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hgrad_seq_c
    have hshift := tendstoUniformlyOn_harmonicConjExp (a := a) (v_seq := fun m ↦ v_n (m + N₀)) (v := v)
      (r_mid := r_mid) hs₁_pos (hrmid_K k)
      (fun i j ↦ (((contDiffOn_pb_and_hodgeMatrix hU_open hf_smooth hf_imm).2.2.2.2.2 i j).mono hK_sub_U).continuousOn)
      (by rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
          exact (tendsto_add_atTop_nat N₀).eventually (Metric.tendstoUniformlyOn_iff.mp (hconv k).1 ε hε))
      (by rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
          exact (tendsto_add_atTop_nat N₀).eventually (Metric.tendstoUniformlyOn_iff.mp (hconv k).2 ε hε))
      (hv_cd.continuousOn.mono hK_sub_0)
      (by
        have hfd := (hv_cd.fderiv_of_isOpen
          (annulusOpen 0 r₀).isOpen (m := (0 : ℕ∞ω)) (by simp)).continuousOn.mono hK_sub_0
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
          (continuousOn_pi.mpr fun i ↦ by
            fin_cases i
            · exact ((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd).congr fun x _ ↦
                p2_gradient_apply_0' _ x
            · exact ((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd).congr fun x _ ↦
                p2_gradient_apply_1' _ x))
      (fun m ↦ hN₀ (m + N₀) (Nat.le_add_left N₀ m))
    rw [Metric.tendstoUniformlyOn_iff] at hshift ⊢
    intro η hη
    filter_upwards [(tendsto_sub_atTop_nat N₀).eventually (hshift η hη), eventually_ge_atTop N₀] with n hn hge z hz
    simpa [Nat.sub_add_cancel hge] using hn z hz
  -- Helper: any x ∈ annulusOpen 0 r₀ sits in the interior of K k for large k
  have hmem_K_int : ∀ x ∈ (annulusOpen 0 r₀ : Set P2),
      ∃ k : ℕ, ∃ ρ > 0, closedBall x ρ ⊆ K k := by
    intro x hx
    have hxr := p2_mem_annulusOpen.mp hx
    have h1 : Tendsto (fun k : ℕ ↦ r₁ / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have ht' : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        ht.congr fun k ↦ by dsimp [Function.comp_def]; push_cast; ring_nf
      simpa [div_eq_mul_inv] using ht'.const_mul r₁
    have h2 : Tendsto (fun k : ℕ ↦ r₀ - r₁ / ((k : ℝ) + 4)) atTop (𝓝 r₀) := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)
      have ht' : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 4)) atTop (𝓝 0) :=
        ht.congr fun k ↦ by dsimp [Function.comp_def]; push_cast; ring_nf
      simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (ht'.const_mul r₁)
    obtain ⟨k, hk1, hk2⟩ := ((h1.eventually (Iio_mem_nhds hxr.1)).and (h2.eventually (Ioi_mem_nhds hxr.2))).exists
    let ρ := min (‖x‖ - r₁ / ((k : ℝ) + 2)) (r₀ - r₁ / ((k : ℝ) + 4) - ‖x‖) / 2
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [lt_min (sub_pos.mpr hk1) (sub_pos.mpr hk2)]
    refine ⟨k, ρ, hρ_pos, fun y hy ↦ ?_⟩
    have hd : ‖y - x‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hle_n : ‖y‖ ≤ ‖x‖ + ρ := by linarith [norm_sub_norm_le y x, norm_add_le x (y - x)]
    have hge_n : ‖x‖ - ρ ≤ ‖y‖ := by linarith [norm_sub_norm_le x y, norm_sub_rev y x]
    have hd1 : ρ ≤ (‖x‖ - r₁ / ((k : ℝ) + 2)) / 2 := by dsimp [ρ]; linarith [min_le_left (‖x‖ - r₁ / ((k : ℝ) + 2)) (r₀ - r₁ / ((k : ℝ) + 4) - ‖x‖)]
    have hd2 : ρ ≤ (r₀ - r₁ / ((k : ℝ) + 4) - ‖x‖) / 2 := by dsimp [ρ]; linarith [min_le_right (‖x‖ - r₁ / ((k : ℝ) + 2)) (r₀ - r₁ / ((k : ℝ) + 4) - ‖x‖)]
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith,
      by rw [Metric.mem_ball, dist_zero_right, not_lt]; linarith⟩
  -- MapsTo Φ ΩC punctured
  have hΦ_maps : MapsTo Φ ΩC punctured := fun z hz ↦ by
    have hx : p2ToComplex.symm z ∈ (annulusOpen 0 r₀ : Set P2) := by
      obtain ⟨x, hx, rfl⟩ := hz; rwa [p2ToComplex.symm_apply_apply]
    have ⟨hnorm, hne⟩ := hΦ_norm_ne z hz
    exact ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]
              exact Real.exp_lt_one_iff.mpr (by linarith [(hv_props _ hx).2]), hne⟩
  -- Helper: Φ is nonconstant on every isothermal chart around z₀ ∈ ΩC (via Hurwitz + Φ_n injectivity)
  have hΦ_chart_inj_df : ∀ z₀ ∈ ΩC,
      (∀ᶠ z in 𝓝 z₀, Φ z = Φ z₀ → z = z₀) ∧ Bijective (fderiv ℝ Φ z₀) := by
    intro z₀ hz₀
    obtain ⟨x₀, hx₀, rfl⟩ := hz₀
    obtain ⟨k, ρ, hρ_pos, hcb_K⟩ := hmem_K_int x₀ hx₀
    obtain ⟨e, hx₀_e, he_sub, he_0, he_sm, he_inv_sm, _, he_inv_c⟩ :=
      exists_smooth_isothermal_chart_at (annulusOpen 0 r₀).isOpen
        (hf_smooth.mono hsub_0) (fun x hx ↦ hf_imm x (hsub_0 hx)) hx₀
    have h0_t : (0 : ℂ) ∈ e.target := he_0 ▸ e.map_source hx₀_e
    have hh_an : AnalyticOnNhd ℂ (Φ ∘ ⇑e.symm) e.target :=
      analyticOnNhd_comp_isothermal hU_open hf_smooth hf_imm hΩC_open (Set.image_mono hsub_0)
        (hΦ_sm.of_le (by simp)) hΦ_J he_sub he_inv_sm he_inv_c
    have hδ_ex : ∃ δ > 0, closedBall (0 : ℂ) δ ⊆ e.target ∧
        e.symm '' closedBall (0 : ℂ) δ ⊆ p2ToComplex '' K k := by
      have h1 : e.target ∈ 𝓝 (0 : ℂ) := e.open_target.mem_nhds h0_t
      have h2 := (he_inv_sm.continuousOn.continuousAt h1).tendsto.eventually
        (by rw [show e.symm 0 = p2ToComplex x₀ by rw [← he_0, e.left_inv hx₀_e]]
            exact (p2ToComplex.toHomeomorph.isOpenMap _ isOpen_ball).mem_nhds ⟨x₀, mem_ball_self hρ_pos, rfl⟩)
      obtain ⟨δ, hδ, hδ_p⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h1 h2)
      refine ⟨δ / 2, half_pos hδ, fun ζ hζ ↦ (hδ_p (by rw [mem_ball, dist_zero_right]; rw [mem_closedBall, dist_zero_right] at hζ; linarith)).1, ?_⟩
      rintro _ ⟨ζ, hζ, rfl⟩
      obtain ⟨y, hy, hy_eq⟩ := (hδ_p (by rw [mem_ball, dist_zero_right]; rw [mem_closedBall, dist_zero_right] at hζ; linarith)).2
      exact ⟨y, hcb_K (ball_subset_closedBall hy), hy_eq⟩
    obtain ⟨δ, hδ, hcb_t, hcb_K'⟩ := hδ_ex
    -- Show h_n := Φ_n n ∘ e.symm are analytic and injective on ball 0 δ for large n, and converge uniformly to Φ ∘ e.symm!
    have hs₁_pos : 0 < r₁ / ((k : ℝ) + 2) := by dsimp [r₁]; positivity
    have hK_sub_ev : ∀ᶠ n in atTop, p2ToComplex '' K k ⊆ Ω_n n := by
      filter_upwards [hε_lim.eventually (Iio_mem_nhds hs₁_pos)] with n hn
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, p2_mem_annulusOpen.mpr
        ⟨lt_of_lt_of_le hn (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx.2)),
         (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1 : ‖x‖ ≤ r₀ - r₁ / ((k : ℝ) + 4)).trans_lt
           (sub_lt_self r₀ (by dsimp [r₁]; positivity))⟩, rfl⟩
    have hhn_an : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (Φ_n n ∘ ⇑e.symm) (ball (0 : ℂ) δ) := by
      filter_upwards [hK_sub_ev] with n hn
      have ⟨hsm_n, hJ_n, _, _, _⟩ := exists_harmonic_conjugate_exp hU_open hf_smooth hf_imm (hε_mem n).1.le
        (hrmid_n n) (hsub_n n) (hvn_props n).1 (hvn_props n).2.1 (hvn_props n).2.2.2.2.2
      have hΩn_open : IsOpen (Ω_n n) := p2ToComplex.toHomeomorph.isOpenMap _ (annulusOpen (ε_seq n) r₀).isOpen
      let e' : OpenPartialHomeomorph ℂ ℂ := e.restr (Ω_n n)
      have he'_sub : e'.source ⊆ Ω_n n := fun _ hz ↦ interior_subset hz.2
      have he'_ism : ContDiffOn ℝ ∞ (⇑e'.symm) e'.target := he_inv_sm.mono inter_subset_left
      have he'_ic : ∀ w ∈ e'.target, ∀ u : ℂ,
          fderiv ℝ (⇑e'.symm) w (Complex.I * u) =
            hodgeACS f (p2ToComplex.symm (e'.symm w)) (fderiv ℝ (⇑e'.symm) w u) :=
        fun w hw u ↦ he_inv_c w hw.1 u
      have han := analyticOnNhd_comp_isothermal hU_open hf_smooth hf_imm hΩn_open (Set.image_mono (hsub_n n))
        (hsm_n.of_le (by simp)) hJ_n he'_sub he'_ism he'_ic
      refine han.mono fun ζ hζ ↦ ?_
      have hζ_t : ζ ∈ e.target := hcb_t (ball_subset_closedBall hζ)
      have hζ_n : e.symm ζ ∈ interior (Ω_n n) := hΩn_open.interior_eq.symm ▸ hn (hcb_K' ⟨ζ, ball_subset_closedBall hζ, rfl⟩)
      exact ⟨hζ_t, hζ_n⟩
    have hhn_unif : TendstoUniformlyOn (fun n ζ ↦ Φ_n n (e.symm ζ)) (fun ζ ↦ Φ (e.symm ζ)) atTop (ball (0 : ℂ) δ) :=
      (hΦ_unif k).comp (fun ζ ↦ e.symm ζ) |>.mono fun ζ hζ ↦ hcb_K' ⟨ζ, ball_subset_closedBall hζ, rfl⟩
    have hhn_inj : ∀ᶠ n in atTop, InjOn (fun ζ ↦ Φ_n n (e.symm ζ)) (ball (0 : ℂ) δ) := by
      filter_upwards [hK_sub_ev] with n hn ζ₁ hζ₁ ζ₂ hζ₂ heq
      have h1 := hn (hcb_K' ⟨ζ₁, ball_subset_closedBall hζ₁, rfl⟩)
      have h2 := hn (hcb_K' ⟨ζ₂, ball_subset_closedBall hζ₂, rfl⟩)
      have heq_e := (hΦn_bij n).1.injOn h1 h2 heq
      have := congrArg e heq_e
      rwa [e.right_inv (hcb_t (ball_subset_closedBall hζ₁)), e.right_inv (hcb_t (ball_subset_closedBall hζ₂))] at this
    -- By Hurwitz for injectivity, Φ ∘ e.symm is injective on ball 0 δ OR constant!
    have hhurw := TauCeti.hurwitz_injOn isOpen_ball (convex_ball (0 : ℂ) δ).isPreconnected
      (hhn_an.mono fun _ h ↦ h.differentiableOn) hhn_unif.tendstoLocallyUniformlyOn hhn_inj.frequently
    -- Cannot be constant (else by identity theorem Φ is constant on connected ΩC, contradicting fluxAt = 2π)
    have hnot_const : ¬ ∃ w, ∀ ζ ∈ ball (0 : ℂ) δ, Φ (e.symm ζ) = w := by
      rintro ⟨w, hw⟩
      have hΩC_conn : IsPreconnected ΩC :=
        (isPreconnected_annulusOpen le_rfl).image p2ToComplex p2ToComplex.continuous.continuousOn
      let S : Set ℂ := {z ∈ ΩC | ∀ᶠ u in 𝓝 z, Φ u = Φ z}
      have hS_open : IsOpen S := by
        rw [isOpen_iff_mem_nhds]
        intro z ⟨hzΩ, hev⟩
        filter_upwards [hΩC_open.mem_nhds hzΩ, eventually_eventually_nhds.mpr hev] with u huΩ hu
        exact ⟨huΩ, hu.mono fun ξ hξ ↦ hξ.trans hu.self_of_nhds.symm⟩
      have hS_cl : IsOpen (ΩC \ S) := by
        rw [isOpen_iff_mem_nhds]
        intro z ⟨hzΩ, hznot⟩
        obtain ⟨x, hx, rfl⟩ := hzΩ
        obtain ⟨e', hx_e', he'_sub, he'_0, he'_sm, he'_inv_sm, _, he'_inv_c⟩ :=
          exists_smooth_isothermal_chart_at (annulusOpen 0 r₀).isOpen
            (hf_smooth.mono hsub_0) (fun y hy ↦ hf_imm y (hsub_0 hy)) hx
        have hh'_an : AnalyticOnNhd ℂ (Φ ∘ ⇑e'.symm) e'.target :=
          analyticOnNhd_comp_isothermal hU_open hf_smooth hf_imm hΩC_open (Set.image_mono hsub_0)
            (hΦ_sm.of_le (by simp)) hΦ_J he'_sub he'_inv_sm he'_inv_c
        obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.isOpen_iff.mp e'.open_target 0 (he'_0 ▸ e'.map_source hx_e')
        have hnot_const_B : ¬ ∀ ξ ∈ ball (0 : ℂ) δ', (Φ ∘ ⇑e'.symm) ξ = Φ (p2ToComplex x) := by
          intro hc; apply hznot
          refine ⟨⟨x, hx, rfl⟩, ?_⟩
          filter_upwards [e'.open_source.mem_nhds hx_e',
            (he'_sm.continuousOn.continuousAt (e'.open_source.mem_nhds hx_e')).tendsto.eventually
              (by rw [he'_0]; exact Metric.ball_mem_nhds 0 hδ')] with u hu hball
          simpa [e'.left_inv hu] using hc (e' u) hball
        filter_upwards [e'.open_source.mem_nhds hx_e',
          (he'_sm.continuousOn.continuousAt (e'.open_source.mem_nhds hx_e')).tendsto.eventually
            (by rw [he'_0]; exact Metric.ball_mem_nhds 0 hδ')] with u hu hball
        refine ⟨he'_sub hu, fun ⟨_, hu_ev⟩ ↦ hnot_const_B fun ξ hξ ↦ ?_⟩
        have hfreq : ∃ᶠ η in 𝓝[≠] (e' u), (Φ ∘ ⇑e'.symm) η = Φ u := by
          have hcomp_ev : ∀ᶠ η in 𝓝 (e' u), (Φ ∘ ⇑e'.symm) η = Φ u :=
            (he'_inv_sm.continuousOn.continuousAt (e'.open_target.mem_nhds (e'.map_source hu))).tendsto.eventually
              (by simpa [e'.left_inv hu] using hu_ev)
          exact (eventually_nhdsWithin_of_eventually_nhds hcomp_ev).frequently
        have heq_on := (hh'_an.mono hδ'_sub).eqOn_of_preconnected_of_frequently_eq
          analyticOnNhd_const (convex_ball (0 : ℂ) δ').isPreconnected hball hfreq
        have h0_eq : Φ (p2ToComplex x) = Φ u := by
          have := (heq_on (mem_ball_self hδ')).symm
          dsimp only [Function.comp_apply] at this
          rw [← he'_0, e'.left_inv hx_e'] at this
          exact this.symm
        rw [h0_eq]; exact heq_on hξ
      have hz₀_S : p2ToComplex x₀ ∈ S := by
        refine ⟨⟨x₀, hx₀, rfl⟩, ?_⟩
        filter_upwards [e.open_source.mem_nhds hx₀_e,
          (he_sm.continuousOn.continuousAt (e.open_source.mem_nhds hx₀_e)).tendsto.eventually
            (by rw [he_0]; exact Metric.ball_mem_nhds 0 hδ)] with u hu hball
        have h1 : Φ u = w := by simpa [e.left_inv hu] using hw (e u) hball
        have h2 : Φ (p2ToComplex x₀) = w := by
          have := hw 0 (mem_ball_self hδ)
          rwa [← he_0, e.left_inv hx₀_e] at this
        exact h1.trans h2.symm
      have hΩ_sub_S : ΩC ⊆ S := by
        intro z hz; by_contra hnot
        have hcov : ΩC ⊆ S ∪ (ΩC \ S) := fun u hu ↦ by
          by_cases hus : u ∈ S
          · exact Or.inl hus
          · exact Or.inr ⟨hu, hus⟩
        obtain ⟨u, _, huS, huNS⟩ := hΩC_conn S (ΩC \ S) hS_open hS_cl hcov
          ⟨p2ToComplex x₀, ⟨x₀, hx₀, rfl⟩, hz₀_S⟩ ⟨z, hz, hz, hnot⟩
        exact huNS.2 huS
      have hgrad0 : ∀ x ∈ (annulusOpen 0 r₀ : Set P2), ∇ v x = 0 := by
        intro x hx
        have hloc_x := (hΩ_sub_S ⟨x, hx, rfl⟩).2
        have hv_loc : v =ᶠ[𝓝 x] fun _ ↦ v x := by
          filter_upwards [p2ToComplex.continuous.continuousAt.tendsto.eventually hloc_x] with y hy
          have hn := congrArg (fun u : ℂ ↦ -Real.log ‖u‖) hy
          dsimp only [Φ] at hn
          rw [norm_harmonicConjExp, norm_harmonicConjExp, p2ToComplex.symm_apply_apply,
            p2ToComplex.symm_apply_apply, Real.log_exp, Real.log_exp] at hn
          linarith
        have hfd0 : fderiv ℝ v x = 0 := by
          rw [hv_loc.fderiv_eq, fderiv_const_apply]
        ext i; fin_cases i
        · change (∇ v x) 0 = 0; rw [p2_gradient_apply_0', hfd0]; simp
        · change (∇ v x) 1 = 0; rw [p2_gradient_apply_1', hfd0]; simp
      have hfl := hv_flux r_mid hrmid_0
      have hfl0 : fluxAt a v r_mid = 0 := by
        dsimp only [fluxAt]
        rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (by
          filter_upwards with θ _
          have hmem : r_mid • polarDir θ ∈ (annulusOpen 0 r₀ : Set P2) := p2_mem_annulusOpen.mpr <| by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num [r_mid] : (0 : ℝ) ≤ r_mid), polarDir_norm, mul_one]
            exact hrmid_0
          rw [hgrad0 _ hmem]; simp), intervalIntegral.integral_zero]
        simp
      linarith [Real.pi_pos]
    have hinj_ball : InjOn (Φ ∘ ⇑e.symm) (ball (0 : ℂ) δ) := hhurw.resolve_right hnot_const
    -- Univalent holomorphic ⇒ nonzero derivative everywhere on ball 0 δ ⇒ Bijective (fderiv ℝ Φ (p2ToComplex x₀))!
    have hd_ne : deriv (Φ ∘ ⇑e.symm) 0 ≠ 0 := by
      intro hd0
      have han_0 : AnalyticAt ℂ (fun ξ ↦ Φ (e.symm ξ) - Φ (p2ToComplex x₀)) 0 :=
        (hh_an 0 h0_t).sub analyticAt_const
      have hne_top : analyticOrderAt (fun ζ ↦ Φ (e.symm ζ) - Φ (p2ToComplex x₀)) 0 ≠ ⊤ := by
        intro htop
        have hev := analyticOrderAt_eq_top.mp htop
        obtain ⟨ζ, hζ_ne, hζ_ball, hζ_eq⟩ : ∃ ζ, ζ ≠ 0 ∧ ζ ∈ ball (0 : ℂ) δ ∧ Φ (e.symm ζ) = Φ (p2ToComplex x₀) := by
          obtain ⟨r, hr, hr_p⟩ := Metric.eventually_nhds_iff.mp hev
          let r' := min r δ / 2
          have hr'_pos : 0 < r' := half_pos (lt_min hr hδ)
          refine ⟨(r' : ℂ), Complex.ofReal_ne_zero.mpr hr'_pos.ne',
            by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]; dsimp [r']; linarith [min_le_right r δ],
            sub_eq_zero.mp (hr_p (by rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]; dsimp [r']; linarith [min_le_left r δ]))⟩
        exact hζ_ne (hinj_ball hζ_ball (mem_ball_self hδ)
          (by change Φ (e.symm ζ) = Φ (e.symm 0); rw [he_0.symm, e.left_inv hx₀_e]; exact hζ_eq))
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_top
      have hm_ge2 : 2 ≤ m := by
        obtain ⟨q, hq_an, hq_ne, hq_eq⟩ := han_0.analyticOrderAt_eq_natCast.mp hm.symm
        by_contra hlt2; interval_cases m
        · have h0 : Φ (e.symm 0) - Φ (p2ToComplex x₀) = q 0 := by simpa using hq_eq.self_of_nhds
          have hz0 : Φ (e.symm 0) - Φ (p2ToComplex x₀) = 0 := by
            conv_lhs => rw [← he_0]
            rw [e.left_inv hx₀_e, sub_self]
          exact hq_ne (h0.symm.trans hz0)
        · have hd : HasDerivAt (fun ζ ↦ ζ * q ζ) (q 0) 0 := by
            have h0 := (hasDerivAt_id (0 : ℂ)).mul hq_an.differentiableAt.hasDerivAt
            exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
          have hq0 := (hd.congr_of_eventuallyEq (by filter_upwards [hq_eq] with ζ hζ; simpa [smul_eq_mul] using hζ)).deriv
          have hd_eq : deriv (Φ ∘ ⇑e.symm) 0 = deriv (fun ζ ↦ Φ (e.symm ζ) - Φ (p2ToComplex x₀)) 0 := by
            change deriv (Φ ∘ ⇑e.symm) 0 = deriv (fun ζ ↦ (Φ ∘ ⇑e.symm) ζ - Φ (p2ToComplex x₀)) 0
            rw [deriv_sub_const]
          have hq0_zero : q 0 = 0 := by
            rw [← hq0]
            have : deriv (fun ζ ↦ Φ (e.symm ζ) - Φ (p2ToComplex x₀)) 0 = 0 := by
              rw [← hd_eq, hd0]
            exact this
          exact hq_ne hq0_zero
      -- Pick r = δ / 2; for large n, Φ_n ∘ e.symm - Φ z₀ has ≥ 2 zeros (with mult) in ball 0 r,
      -- contradicting injectivity + nonvanishing derivative of Φ_n ∘ e.symm on ball 0 δ!
      let r := δ / 2
      have hr_pos : 0 < r := half_pos hδ
      have hcb_r : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) δ := closedBall_subset_ball (by dsimp [r]; linarith)
      let g : ℂ → ℂ := fun ζ ↦ Φ (e.symm ζ) - Φ (p2ToComplex x₀)
      let F_n : ℕ → ℂ → ℂ := fun n ζ ↦ Φ_n n (e.symm ζ) - Φ (p2ToComplex x₀)
      have hg_an : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) r) :=
        (hh_an.mono (hcb_r.trans (ball_subset_closedBall.trans hcb_t))).sub analyticOnNhd_const
      have hFn_an_r : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (F_n n) (closedBall (0 : ℂ) r) := by
        filter_upwards [hhn_an] with n hn
        exact (hn.mono hcb_r).sub analyticOnNhd_const
      have hconv_sph : TendstoUniformlyOn F_n g atTop (sphere (0 : ℂ) r) := by
        rw [Metric.tendstoUniformlyOn_iff] at hhn_unif ⊢
        intro η hη
        filter_upwards [hhn_unif η hη] with n hn ζ hζ
        simpa [F_n, g, Complex.dist_eq] using hn ζ (hcb_r (sphere_subset_closedBall hζ))
      have hsph_ne : ∀ ζ ∈ sphere (0 : ℂ) r, g ζ ≠ 0 := by
        intro ζ hζ h0
        have hζ_ne : ζ ≠ 0 := by intro hz; rw [hz, mem_sphere, dist_zero_right, norm_zero] at hζ; linarith
        exact hζ_ne (hinj_ball (hcb_r (sphere_subset_closedBall hζ)) (mem_ball_self hδ)
          (by change Φ (e.symm ζ) = Φ (e.symm 0); rw [← he_0, e.left_inv hx₀_e]; exact sub_eq_zero.mp h0))
      have hhurw_eq := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq hg_an hFn_an_r hconv_sph hsph_ne
      have hg_sum_ge2 : 2 ≤ ∑ᶠ ζ ∈ ball (0 : ℂ) r, analyticOrderNatAt g ζ := by
        have hm_nat : analyticOrderNatAt g 0 = m := by
          change (analyticOrderAt (fun ζ ↦ Φ (e.symm ζ) - Φ (p2ToComplex x₀)) 0).toNat = m
          rw [← hm]; rfl
        have hsupp_g : ball (0 : ℂ) r ∩ Function.support (analyticOrderNatAt g) =
            (({0} : Finset ℂ) : Set ℂ) ∩ Function.support (analyticOrderNatAt g) := by
          ext ζ; simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_inter_iff, Function.mem_support, ne_eq]
          constructor
          · rintro ⟨hζ, hne⟩; refine ⟨?_, hne⟩; by_contra hζ0
            have hnz : g ζ ≠ 0 := fun h0 ↦ hζ0 (hinj_ball (ball_subset_ball (by dsimp [r]; linarith) hζ)
              (mem_ball_self hδ) (by
                change Φ (e.symm ζ) = Φ (e.symm 0)
                conv_rhs => rw [← he_0]
                rw [e.left_inv hx₀_e]
                exact sub_eq_zero.mp (show Φ (e.symm ζ) - Φ (p2ToComplex x₀) = 0 from h0)))
            exact hne (by simp [analyticOrderNatAt, (hg_an ζ (ball_subset_closedBall hζ)).analyticOrderAt_eq_zero.mpr hnz])
          · rintro ⟨rfl, hne⟩; exact ⟨mem_ball_self hr_pos, hne⟩
        rw [finsum_mem_eq_sum_of_inter_support_eq (s := ball (0 : ℂ) r) (t := ({0} : Finset ℂ)) (analyticOrderNatAt g) hsupp_g,
          Finset.sum_singleton, hm_nat]
        exact hm_ge2
      obtain ⟨n, hn_eq, hn_an, hn_inj, hn_K⟩ := (hhurw_eq.and (hhn_an.and (hhn_inj.and hK_sub_ev))).exists
      have hFn_sum_le1 : ∑ᶠ ζ ∈ ball (0 : ℂ) r, analyticOrderNatAt (F_n n) ζ ≤ 1 := by
        by_cases hex : ∃ ζ₀ ∈ ball (0 : ℂ) r, F_n n ζ₀ = 0
        · obtain ⟨ζ₀, hζ₀_b, hζ₀_eq⟩ := hex
          have hsum_eq : ∑ᶠ ζ ∈ ball (0 : ℂ) r, analyticOrderNatAt (F_n n) ζ = analyticOrderNatAt (F_n n) ζ₀ := by
            have hsupp : ball (0 : ℂ) r ∩ Function.support (analyticOrderNatAt (F_n n)) =
                (({ζ₀} : Finset ℂ) : Set ℂ) ∩ Function.support (analyticOrderNatAt (F_n n)) := by
              ext ζ; simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_inter_iff, Function.mem_support, ne_eq]
              constructor
              · rintro ⟨hζ, hne⟩; refine ⟨?_, hne⟩; by_contra hζ0
                have hnz : F_n n ζ ≠ 0 := fun h0 ↦ hζ0 (hn_inj (ball_subset_ball (by dsimp [r]; linarith) hζ)
                  (ball_subset_ball (by dsimp [r]; linarith) hζ₀_b) (sub_eq_zero.mp h0 |>.trans (sub_eq_zero.mp hζ₀_eq).symm))
                have h0ord : analyticOrderAt (F_n n) ζ = 0 :=
                  ((hn_an ζ (ball_subset_ball (by dsimp [r]; linarith) hζ)).sub analyticAt_const).analyticOrderAt_eq_zero.mpr hnz
                exact hne (by simp [analyticOrderNatAt, h0ord])
              · rintro ⟨rfl, hne⟩; exact ⟨hζ₀_b, hne⟩
            rw [finsum_mem_eq_sum_of_inter_support_eq (s := ball (0 : ℂ) r) (t := ({ζ₀} : Finset ℂ)) (analyticOrderNatAt (F_n n)) hsupp,
              Finset.sum_singleton]
          rw [hsum_eq]
          have hderiv_ne : deriv (F_n n) ζ₀ ≠ 0 := by
            have hζ₀_δ : ζ₀ ∈ ball (0 : ℂ) δ := ball_subset_ball (by dsimp [r]; linarith) hζ₀_b
            have hζ₀_t : ζ₀ ∈ e.target := hcb_t (ball_subset_closedBall hζ₀_δ)
            have hζ₀_n : e.symm ζ₀ ∈ Ω_n n := hn_K (hcb_K' ⟨ζ₀, ball_subset_closedBall hζ₀_δ, rfl⟩)
            have ⟨hsm_n, _, _, _, _⟩ := exists_harmonic_conjugate_exp hU_open hf_smooth hf_imm (hε_mem n).1.le
              (hrmid_n n) (hsub_n n) (hvn_props n).1 (hvn_props n).2.1 (hvn_props n).2.2.2.2.2
            have hΩn_open : IsOpen (Ω_n n) := p2ToComplex.toHomeomorph.isOpenMap _ (annulusOpen (ε_seq n) r₀).isOpen
            have hbij_Φn := (hΦn_bij n).2 (e.symm ζ₀) hζ₀_n
            have hbij_e : Bijective (fderiv ℝ (⇑e.symm) ζ₀) := by
              have h1 := ((he_sm.contDiffAt (e.open_source.mem_nhds (e.map_target hζ₀_t))).differentiableAt (by simp)).hasFDerivAt
              have h2 := ((he_inv_sm.contDiffAt (e.open_target.mem_nhds hζ₀_t)).differentiableAt (by simp)).hasFDerivAt
              have hcomp := (h1.comp ζ₀ h2).congr_of_eventuallyEq
                (Filter.eventually_of_mem (e.open_target.mem_nhds hζ₀_t) fun ζ hζ ↦ (e.right_inv hζ).symm)
              have hlin := hcomp.unique (hasFDerivAt_id ζ₀)
              have hinj : Injective (fderiv ℝ (⇑e.symm) ζ₀) := fun u₁ u₂ hu ↦ by
                calc u₁ = fderiv ℝ (⇑e) (e.symm ζ₀) (fderiv ℝ (⇑e.symm) ζ₀ u₁) := (DFunLike.congr_fun hlin u₁).symm
                  _ = fderiv ℝ (⇑e) (e.symm ζ₀) (fderiv ℝ (⇑e.symm) ζ₀ u₂) := by rw [hu]
                  _ = u₂ := DFunLike.congr_fun hlin u₂
              exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
            have hfd_comp : fderiv ℝ (Φ_n n ∘ ⇑e.symm) ζ₀ =
                (fderiv ℝ (Φ_n n) (e.symm ζ₀)).comp (fderiv ℝ (⇑e.symm) ζ₀) :=
              (((hsm_n.contDiffAt (hΩn_open.mem_nhds hζ₀_n)).differentiableAt (by simp)).hasFDerivAt.comp
                ζ₀ ((he_inv_sm.contDiffAt (e.open_target.mem_nhds hζ₀_t)).differentiableAt (by simp)).hasFDerivAt).fderiv
            have hfd_eq : fderiv ℝ (F_n n) ζ₀ = fderiv ℝ (Φ_n n ∘ ⇑e.symm) ζ₀ := by
              change fderiv ℝ (fun ζ ↦ Φ_n n (e.symm ζ) - Φ (p2ToComplex x₀)) ζ₀ = _
              rw [fderiv_sub_const]; rfl
            intro hd_z
            have hfr := (((hn_an ζ₀ hζ₀_δ).sub (analyticAt_const (v := Φ (p2ToComplex x₀)))).differentiableAt.hasDerivAt).hasFDerivAt.restrictScalars ℝ
            have h0_ap := DFunLike.congr_fun hfr.fderiv 1
            rw [show fderiv ℝ (Φ_n n ∘ ⇑e.symm - fun _ ↦ Φ (p2ToComplex x₀)) ζ₀ = fderiv ℝ (F_n n) ζ₀ from rfl,
              hfd_eq, hfd_comp] at h0_ap
            have : fderiv ℝ (Φ_n n) (e.symm ζ₀) (fderiv ℝ (⇑e.symm) ζ₀ 1) = 0 := by
              rw [show Φ_n n ∘ ⇑e.symm - (fun _ ↦ Φ (p2ToComplex x₀)) = F_n n from rfl, hd_z] at h0_ap
              simpa using h0_ap
            exact one_ne_zero (hbij_e.1 (hbij_Φn.1 (by simpa using this)))
          have hord1 : analyticOrderAt (F_n n) ζ₀ = 1 := by
            have hne_top : analyticOrderAt (F_n n) ζ₀ ≠ ⊤ := by
              intro htop
              have hev : F_n n =ᶠ[𝓝 ζ₀] fun _ ↦ (0 : ℂ) := analyticOrderAt_eq_top.mp htop
              exact hderiv_ne (by rw [hev.deriv_eq, deriv_const])
            obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_top
            obtain ⟨q, hq_an, hq_ne, hq_eq⟩ := ((hn_an ζ₀ (ball_subset_ball (by dsimp [r]; linarith) hζ₀_b)).sub analyticAt_const).analyticOrderAt_eq_natCast.mp hk.symm
            by_cases hk0 : k = 0
            · subst hk0; have h0 := hq_eq.self_of_nhds; change F_n n ζ₀ = (ζ₀ - ζ₀) ^ 0 • q ζ₀ at h0; rw [hζ₀_eq, pow_zero, one_smul] at h0; exact (hq_ne h0.symm).elim
            · by_cases hk1 : k = 1
              · subst hk1; exact hk.symm
              · exfalso
                have hk_ge2 : 2 ≤ k := by omega
                have hhd : HasDerivAt (fun ζ ↦ (ζ - ζ₀) ^ k * q ζ) 0 ζ₀ := by
                  have hsub_d : HasDerivAt (fun ζ : ℂ ↦ ζ - ζ₀) 1 ζ₀ := (hasDerivAt_id ζ₀).sub_const ζ₀
                  have h1 : HasDerivAt (fun ζ : ℂ ↦ (ζ - ζ₀) ^ k) ((k : ℂ) * (ζ₀ - ζ₀) ^ (k - 1) * 1) ζ₀ :=
                    hsub_d.pow k
                  have h2 := h1.mul hq_an.differentiableAt.hasDerivAt
                  exact h2.congr_deriv (by rw [sub_self, zero_pow (by omega : k - 1 ≠ 0), zero_pow hk0]; ring)
                exact hderiv_ne ((hhd.congr_of_eventuallyEq (by filter_upwards [hq_eq] with ζ hζ; exact hζ.trans (by simp [smul_eq_mul]))).deriv)
          simp [analyticOrderNatAt, hord1]
        · push Not at hex
          have hsum0 : ∑ᶠ ζ ∈ ball (0 : ℂ) r, analyticOrderNatAt (F_n n) ζ = 0 :=
            finsum_mem_eq_zero_of_forall_eq_zero fun ζ hζ ↦ by
              have h0ord : analyticOrderAt (F_n n) ζ = 0 :=
                ((hn_an ζ (ball_subset_ball (by dsimp [r]; linarith) hζ)).sub analyticAt_const).analyticOrderAt_eq_zero.mpr (hex ζ hζ)
              simp [analyticOrderNatAt, h0ord]
          omega
      omega
    have hbij_Φ : Bijective (fderiv ℝ Φ (p2ToComplex x₀)) := by
      have he0z : e.symm 0 = p2ToComplex x₀ := by rw [← he_0, e.left_inv hx₀_e]
      have hcomp_fd : fderiv ℝ (Φ ∘ ⇑e.symm) 0 =
          (fderiv ℝ Φ (p2ToComplex x₀)).comp (fderiv ℝ (⇑e.symm) 0) := by
        have h1 : HasFDerivAt Φ (fderiv ℝ Φ (e.symm 0)) (e.symm 0) := by
          rw [he0z]; exact ((hΦ_sm.contDiffAt (hΩC_open.mem_nhds ⟨x₀, hx₀, rfl⟩)).differentiableAt (by simp)).hasFDerivAt
        have h2 := ((he_inv_sm.contDiffAt (e.open_target.mem_nhds h0_t)).differentiableAt (by simp)).hasFDerivAt
        have hc := (h1.comp 0 h2).fderiv
        rwa [he0z] at hc
      have hbij_e : Bijective (fderiv ℝ (⇑e.symm) 0) := by
        have h1 : HasFDerivAt (⇑e) (fderiv ℝ (⇑e) (e.symm 0)) (e.symm 0) := by
          rw [he0z]; exact ((he_sm.contDiffAt (e.open_source.mem_nhds hx₀_e)).differentiableAt (by simp)).hasFDerivAt
        have h2 := ((he_inv_sm.contDiffAt (e.open_target.mem_nhds h0_t)).differentiableAt (by simp)).hasFDerivAt
        have hcomp := (h1.comp 0 h2).congr_of_eventuallyEq
          (Filter.eventually_of_mem (e.open_target.mem_nhds h0_t) fun ζ hζ ↦ (e.right_inv hζ).symm)
        have hlin := hcomp.unique (hasFDerivAt_id 0)
        rw [he0z] at hlin
        have hinj : Injective (fderiv ℝ (⇑e.symm) 0) := fun u₁ u₂ hu ↦ by
          calc u₁ = fderiv ℝ (⇑e) (p2ToComplex x₀) (fderiv ℝ (⇑e.symm) 0 u₁) := (DFunLike.congr_fun hlin u₁).symm
            _ = fderiv ℝ (⇑e) (p2ToComplex x₀) (fderiv ℝ (⇑e.symm) 0 u₂) := by rw [hu]
            _ = u₂ := DFunLike.congr_fun hlin u₂
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      have hbij_h : Bijective (fderiv ℝ (Φ ∘ ⇑e.symm) 0) := by
        have hfr : HasFDerivAt (Φ ∘ ⇑e.symm)
            ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (Φ ∘ ⇑e.symm) 0)).restrictScalars ℝ) 0 :=
          ((hh_an 0 h0_t).differentiableAt.hasDerivAt).hasFDerivAt.restrictScalars ℝ
        rw [hfr.fderiv]
        exact ⟨fun u₁ u₂ hu ↦ mul_right_cancel₀ hd_ne (by simpa [mul_comm] using hu),
          fun w ↦ ⟨w / deriv (Φ ∘ ⇑e.symm) 0, by change (w / deriv (Φ ∘ ⇑e.symm) 0) • deriv (Φ ∘ ⇑e.symm) 0 = w; rw [smul_eq_mul]; field_simp [hd_ne]⟩⟩
      exact ⟨fun u₁ u₂ hu ↦ by
        obtain ⟨v₁, rfl⟩ := hbij_e.2 u₁
        obtain ⟨v₂, rfl⟩ := hbij_e.2 u₂
        have hv12 : v₁ = v₂ := hbij_h.1 (by rw [hcomp_fd]; exact hu)
        rw [hv12],
        fun w ↦ by
          obtain ⟨v, hv⟩ := hbij_h.2 w
          exact ⟨fderiv ℝ (⇑e.symm) 0 v, by rw [hcomp_fd] at hv; exact hv⟩⟩
    refine ⟨?_, hbij_Φ⟩
    filter_upwards [e.open_source.mem_nhds hx₀_e,
      (he_sm.continuousOn.continuousAt (e.open_source.mem_nhds hx₀_e)).tendsto.eventually
        (by rw [he_0]; exact Metric.ball_mem_nhds 0 hδ)] with z hz hzb hΦeq
    have heq_0 := hinj_ball hzb (mem_ball_self hδ) (by
      change Φ (e.symm (e z)) = Φ (e.symm 0)
      rw [e.left_inv hz, ← he_0, e.left_inv hx₀_e]; exact hΦeq)
    have := congrArg e.symm heq_0
    rwa [e.left_inv hz, ← he_0, e.left_inv hx₀_e] at this
  -- Global injectivity of Φ on ΩC (via Hurwitz counting on disjoint isothermal chart-balls!)
  have hΦ_inj : InjOn Φ ΩC := by
    intro z₁ hz₁ z₂ hz₂ hΦeq
    by_contra hne
    have hex_ball : ∀ z ∈ ΩC, ∀ (ρ_sep : ℝ), 0 < ρ_sep →
        ∃ (k : ℕ) (e : OpenPartialHomeomorph ℂ ℂ) (δ : ℝ),
          0 < δ ∧ z ∈ e.source ∧ e z = 0 ∧
          closedBall (0 : ℂ) δ ⊆ e.target ∧
          e.symm '' closedBall (0 : ℂ) δ ⊆ p2ToComplex '' K k ∧
          e.symm '' closedBall (0 : ℂ) δ ⊆ ball z ρ_sep ∧
          (∀ ζ ∈ sphere (0 : ℂ) δ, Φ (e.symm ζ) ≠ Φ z) ∧
          ContDiffOn ℝ ∞ (⇑e.symm) e.target ∧
          (∀ w ∈ e.target, ∀ u : ℂ,
            fderiv ℝ (⇑e.symm) w (Complex.I * u) =
              hodgeACS f (p2ToComplex.symm (e.symm w)) (fderiv ℝ (⇑e.symm) w u)) ∧
          e.source ⊆ ΩC := by
      intro z hz ρ_sep hρ_sep
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨k, ρ, hρ_pos, hcb_K⟩ := hmem_K_int x hx
      obtain ⟨e, hx_e, he_sub, he_0, _, he_inv_sm, _, he_inv_c⟩ :=
        exists_smooth_isothermal_chart_at (annulusOpen 0 r₀).isOpen
          (hf_smooth.mono hsub_0) (fun y hy ↦ hf_imm y (hsub_0 hy)) hx
      have h0_t : (0 : ℂ) ∈ e.target := he_0 ▸ e.map_source hx_e
      have he0_eq : e.symm 0 = p2ToComplex x := by rw [← he_0, e.left_inv hx_e]
      have hcont : ContinuousAt (⇑e.symm) 0 := he_inv_sm.continuousOn.continuousAt (e.open_target.mem_nhds h0_t)
      have h1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ e.target := e.open_target.mem_nhds h0_t
      have h2 : ∀ᶠ ζ in 𝓝 (0 : ℂ), e.symm ζ ∈ p2ToComplex '' ball x ρ :=
        hcont.tendsto.eventually (by
          rw [he0_eq]
          exact (p2ToComplex.toHomeomorph.isOpenMap _ isOpen_ball).mem_nhds ⟨x, mem_ball_self hρ_pos, rfl⟩)
      have h3 : ∀ᶠ ζ in 𝓝 (0 : ℂ), e.symm ζ ∈ ball (p2ToComplex x) ρ_sep :=
        hcont.tendsto.eventually (by rw [he0_eq]; exact Metric.ball_mem_nhds _ hρ_sep)
      have h4' : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ e.target → ζ ≠ 0 → Φ (e.symm ζ) ≠ Φ (p2ToComplex x) := by
        filter_upwards [hcont.tendsto.eventually (by rw [he0_eq]; exact (hΦ_chart_inj_df _ ⟨x, hx, rfl⟩).1)] with ζ hζ hζ_t hζ_ne hEq
        have heq_s := hζ hEq
        have := congrArg e heq_s
        rw [e.right_inv hζ_t, he_0] at this
        exact hζ_ne this
      obtain ⟨δ, hδ, hδ_p⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and (h3.and h4')))
      refine ⟨k, e, δ / 2, half_pos hδ, hx_e, he_0,
        fun ζ hζ ↦ (hδ_p (by rw [mem_closedBall, dist_zero_right] at hζ; rw [dist_zero_right]; linarith)).1,
        ?_,
        fun _ ⟨ζ, hζ, hζeq⟩ ↦ hζeq ▸ (hδ_p (by rw [mem_closedBall, dist_zero_right] at hζ; rw [dist_zero_right]; linarith)).2.2.1,
        fun ζ hζ ↦ by
          have hp := hδ_p (by rw [mem_sphere, dist_zero_right] at hζ; rw [dist_zero_right]; linarith)
          exact hp.2.2.2 hp.1 (by intro hz0; rw [hz0, mem_sphere, dist_zero_right, norm_zero] at hζ; linarith),
        he_inv_sm, he_inv_c, he_sub⟩
      rintro _ ⟨ζ, hζ, rfl⟩
      obtain ⟨y, hy, hy_eq⟩ := (hδ_p (by rw [mem_closedBall, dist_zero_right] at hζ; rw [dist_zero_right]; linarith)).2.1
      exact ⟨y, hcb_K (ball_subset_closedBall hy), hy_eq⟩
    let ρ_sep : ℝ := dist z₁ z₂ / 2
    have hρ_sep : 0 < ρ_sep := half_pos (dist_pos.mpr hne)
    obtain ⟨k₁, e₁, δ₁, hδ₁, hz₁_e, he₁_0, hcb₁_t, hcb₁_K, hcb₁_b, hsph₁_ne, he₁_ism, he₁_ic, he₁_sub⟩ :=
      hex_ball z₁ hz₁ ρ_sep hρ_sep
    obtain ⟨k₂, e₂, δ₂, hδ₂, hz₂_e, he₂_0, hcb₂_t, hcb₂_K, hcb₂_b, hsph₂_ne, he₂_ism, he₂_ic, he₂_sub⟩ :=
      hex_ball z₂ hz₂ ρ_sep hρ_sep
    have hdisj : Disjoint (e₁.symm '' closedBall (0 : ℂ) δ₁) (e₂.symm '' closedBall (0 : ℂ) δ₂) :=
      Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
        have d1 : dist u z₁ < ρ_sep := hcb₁_b hu₁
        have d2 : dist u z₂ < ρ_sep := hcb₂_b hu₂
        have htri := dist_triangle_left z₁ z₂ u
        dsimp [ρ_sep] at d1 d2; linarith
    have hK_mono : ∀ {m n : ℕ}, m ≤ n → K m ⊆ K n := fun {m n} hmn x hx ↦ by
      have hm2 : 0 < ((m : ℝ) + 2) := by positivity
      have hm4 : 0 < ((m : ℝ) + 4) := by positivity
      have hle2 : r₁ / ((n : ℝ) + 2) ≤ r₁ / ((m : ℝ) + 2) :=
        div_le_div_of_nonneg_left (by norm_num [r₁]) hm2 (by exact_mod_cast Nat.add_le_add_right hmn 2)
      have hle4 : r₁ / ((n : ℝ) + 4) ≤ r₁ / ((m : ℝ) + 4) :=
        div_le_div_of_nonneg_left (by norm_num [r₁]) hm4 (by exact_mod_cast Nat.add_le_add_right hmn 4)
      exact ⟨by
        have := hx.1; rw [mem_closedBall, dist_zero_right] at this ⊢; linarith,
        fun h ↦ hx.2 (ball_subset_ball hle2 h)⟩
    have hhit_ev : ∀ {z : ℂ} (hz : z ∈ ΩC) {k : ℕ} {e : OpenPartialHomeomorph ℂ ℂ} {δ : ℝ}
        (hδ : 0 < δ) (hz_e : z ∈ e.source) (he_0 : e z = 0)
        (hcb_t : closedBall (0 : ℂ) δ ⊆ e.target)
        (hcb_K : e.symm '' closedBall (0 : ℂ) δ ⊆ p2ToComplex '' K k)
        (hsph_ne : ∀ ζ ∈ sphere (0 : ℂ) δ, Φ (e.symm ζ) ≠ Φ z)
        (he_ism : ContDiffOn ℝ ∞ (⇑e.symm) e.target)
        (he_ic : ∀ w ∈ e.target, ∀ u : ℂ,
          fderiv ℝ (⇑e.symm) w (Complex.I * u) =
            hodgeACS f (p2ToComplex.symm (e.symm w)) (fderiv ℝ (⇑e.symm) w u))
        (he_sub : e.source ⊆ ΩC),
        ∀ᶠ n in atTop, ∃ ζ ∈ ball (0 : ℂ) δ, Φ_n n (e.symm ζ) = Φ z := by
      intro z hz k e δ hδ hz_e he_0 hcb_t hcb_K hsph_ne he_ism he_ic he_sub
      have hh_an : AnalyticOnNhd ℂ (Φ ∘ ⇑e.symm) e.target :=
        analyticOnNhd_comp_isothermal hU_open hf_smooth hf_imm hΩC_open (Set.image_mono hsub_0)
          (hΦ_sm.of_le (by simp)) hΦ_J he_sub he_ism he_ic
      have hg_an : AnalyticOnNhd ℂ (fun ζ ↦ Φ (e.symm ζ) - Φ z) (closedBall (0 : ℂ) δ) :=
        (hh_an.mono hcb_t).sub analyticOnNhd_const
      have hK_ev : ∀ᶠ n in atTop, p2ToComplex '' K k ⊆ Ω_n n := by
        have hs₁_pos : 0 < r₁ / ((k : ℝ) + 2) := by dsimp [r₁]; positivity
        filter_upwards [hε_lim.eventually (Iio_mem_nhds hs₁_pos)] with n hn
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, p2_mem_annulusOpen.mpr
          ⟨lt_of_lt_of_le hn (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx.2)),
           (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1 : ‖x‖ ≤ r₀ - r₁ / ((k : ℝ) + 4)).trans_lt
             (sub_lt_self r₀ (by dsimp [r₁]; positivity))⟩, rfl⟩
      have hFn_an : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (fun ζ ↦ Φ_n n (e.symm ζ) - Φ z) (closedBall (0 : ℂ) δ) := by
        filter_upwards [hK_ev] with n hn
        have ⟨hsm_n, hJ_n, _, _, _⟩ := exists_harmonic_conjugate_exp hU_open hf_smooth hf_imm (hε_mem n).1.le
          (hrmid_n n) (hsub_n n) (hvn_props n).1 (hvn_props n).2.1 (hvn_props n).2.2.2.2.2
        have hΩn_open : IsOpen (Ω_n n) := p2ToComplex.toHomeomorph.isOpenMap _ (annulusOpen (ε_seq n) r₀).isOpen
        let e' : OpenPartialHomeomorph ℂ ℂ := e.restr (Ω_n n)
        have he'_t : e'.target ⊆ e.target := fun w hw ↦
          (by simpa [e', OpenPartialHomeomorph.restr_target] using hw : w ∈ e.target ∧ _).1
        have han := analyticOnNhd_comp_isothermal (e := e') hU_open hf_smooth hf_imm hΩn_open (Set.image_mono (hsub_n n))
          (hsm_n.of_le (by simp)) hJ_n (fun _ hx ↦ interior_subset hx.2) (he_ism.mono he'_t)
          (fun w hw u ↦ he_ic w (he'_t hw) u)
        exact (han.mono fun ζ hζ ↦ ⟨hcb_t hζ, hΩn_open.interior_eq.symm ▸ hn (hcb_K ⟨ζ, hζ, rfl⟩)⟩).sub analyticOnNhd_const
      have hconv_s : TendstoUniformlyOn (fun n ζ ↦ Φ_n n (e.symm ζ) - Φ z) (fun ζ ↦ Φ (e.symm ζ) - Φ z)
          atTop (sphere (0 : ℂ) δ) := by
        have h1 := (hΦ_unif k).comp (fun ζ ↦ e.symm ζ) |>.mono fun ζ hζ ↦ hcb_K ⟨ζ, sphere_subset_closedBall hζ, rfl⟩
        rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
        intro η hη
        filter_upwards [h1 η hη] with n hn ζ hζ
        simpa [Complex.dist_eq] using hn ζ hζ
      have heq_f := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq hg_an hFn_an hconv_s
        (fun ζ hζ ↦ sub_ne_zero.mpr (hsph_ne ζ hζ))
      have hrhs_pos : 0 < ∑ᶠ ζ ∈ ball (0 : ℂ) δ, analyticOrderNatAt (fun ξ ↦ Φ (e.symm ξ) - Φ z) ζ := by
        have h0_ord : analyticOrderNatAt (fun ξ ↦ Φ (e.symm ξ) - Φ z) 0 ≠ 0 := by
          have hne_top : analyticOrderAt (fun ξ ↦ Φ (e.symm ξ) - Φ z) 0 ≠ ⊤ := by
            intro htop
            have hev := analyticOrderAt_eq_top.mp htop
            have h0_t : (0 : ℂ) ∈ e.target := he_0 ▸ e.map_source hz_e
            have he0_eq : e.symm 0 = z := by rw [← he_0, e.left_inv hz_e]
            have hcont := he_ism.continuousOn.continuousAt (e.open_target.mem_nhds h0_t)
            have hboth : ∀ᶠ ξ in 𝓝 (0 : ℂ), Φ (e.symm ξ) = Φ z ∧ ξ ∈ e.target ∧
                (Φ (e.symm ξ) = Φ z → e.symm ξ = z) :=
              Filter.Eventually.and (hev.mono fun _ h ↦ sub_eq_zero.mp h)
                (Filter.Eventually.and (e.open_target.mem_nhds h0_t)
                  (hcont.tendsto.eventually (by rw [he0_eq]; exact (hΦ_chart_inj_df z hz).1)))
            obtain ⟨ρ, hρ, hρ_p⟩ := Metric.eventually_nhds_iff.mp hboth
            have hmem := hρ_p (y := ((ρ / 2 : ℝ) : ℂ)) (by
              rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hρ).le]; linarith)
            have heq := congrArg e (hmem.2.2 hmem.1)
            rw [e.right_inv hmem.2.1, he_0] at heq
            exact Complex.ofReal_ne_zero.mpr (half_pos hρ).ne' heq
          obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_top
          have hm_ne0 : m ≠ 0 := by
            intro hm0; subst hm0
            exact (hg_an 0 (mem_closedBall_self hδ.le)).analyticOrderAt_eq_zero.not.mpr (by
              simp [← he_0, e.left_inv hz_e]) hm.symm
          change (analyticOrderAt (fun ξ ↦ Φ (e.symm ξ) - Φ z) 0).toNat ≠ 0
          rw [← hm]; exact hm_ne0
        have hfin_supp : (ball (0 : ℂ) δ ∩ Function.support (analyticOrderNatAt (fun ξ ↦ Φ (e.symm ξ) - Φ z))).Finite := by
          have hsub : ∀ ζ ∈ ball (0 : ℂ) δ, analyticOrderNatAt (fun ξ ↦ Φ (e.symm ξ) - Φ z) ζ ≠ 0 →
              Φ (e.symm ζ) = Φ z := fun ζ hζ hne ↦ by
            by_contra hnz
            exact hne (by simp [analyticOrderNatAt, (hg_an ζ (ball_subset_closedBall hζ)).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hnz)])
          have hdisc : IsDiscrete (closedBall (0 : ℂ) δ ∩ (fun ξ ↦ Φ (e.symm ξ) - Φ z) ⁻¹' {0}) := by
            rw [isDiscrete_iff_nhdsWithin]
            intro ζ ⟨hζ_cb, hζ_0⟩
            have hζ_b : ζ ∈ ball (0 : ℂ) δ := by
              rcases lt_or_eq_of_le (by simpa [mem_closedBall, dist_zero_right] using hζ_cb : ‖ζ‖ ≤ δ) with hlt | heq
              · simpa [mem_ball, dist_zero_right] using hlt
              · exfalso; exact hsph_ne ζ (by simpa [mem_sphere, dist_zero_right] using heq) (sub_eq_zero.mp hζ_0)
            have hζ_Ω : e.symm ζ ∈ ΩC := he_sub (e.map_target (hcb_t hζ_cb))
            have hev_inj := (hΦ_chart_inj_df (e.symm ζ) hζ_Ω).1
            have hcont := he_ism.continuousOn.continuousAt (e.open_target.mem_nhds (hcb_t hζ_cb))
            refine le_antisymm ?_ (pure_le_nhdsWithin ⟨hζ_cb, hζ_0⟩)
            rw [Filter.le_pure_iff]
            refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_,
              Filter.Eventually.and (hcont.tendsto.eventually hev_inj) (e.open_target.mem_nhds (hcb_t hζ_cb)), ?_⟩
            rintro ξ ⟨⟨hξ_inj, hξ_t⟩, ⟨_, hξ_0⟩⟩
            have heq_s := hξ_inj (sub_eq_zero.mp hξ_0 |>.trans (sub_eq_zero.mp hζ_0).symm)
            have := congrArg e heq_s
            rw [e.right_inv hξ_t, e.right_inv (hcb_t hζ_cb)] at this
            exact this
          exact ((isCompact_closedBall (0 : ℂ) δ).of_isClosed_subset
            (hg_an.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
            (inter_subset_left)).finite hdisc |>.subset fun ζ ⟨hζ_b, hζ_ne⟩ ↦
              ⟨ball_subset_closedBall hζ_b, sub_eq_zero.mpr (hsub ζ hζ_b hζ_ne)⟩
        have hsum_eq := finsum_mem_eq_finite_toFinset_sum (analyticOrderNatAt (fun ξ ↦ Φ (e.symm ξ) - Φ z)) hfin_supp
        rw [← finsum_mem_inter_support, hsum_eq]
        exact Nat.pos_of_ne_zero (by
          have hle := Finset.single_le_sum (f := analyticOrderNatAt (fun ξ ↦ Φ (e.symm ξ) - Φ z))
            (fun _ _ ↦ Nat.zero_le _) (hfin_supp.mem_toFinset.mpr ⟨mem_ball_self hδ, h0_ord⟩)
          omega)
      filter_upwards [heq_f, hFn_an] with n hn_eq hn_an
      by_contra hno; push Not at hno
      have h0 : ∑ᶠ ζ ∈ ball (0 : ℂ) δ, analyticOrderNatAt (fun ξ ↦ Φ_n n (e.symm ξ) - Φ z) ζ = 0 :=
        finsum_mem_eq_zero_of_forall_eq_zero fun ζ hζ ↦ by
          simp [analyticOrderNatAt, (hn_an ζ (ball_subset_closedBall hζ)).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr (hno ζ hζ))]
      omega
    have hK_ev_max : ∀ᶠ n in atTop, p2ToComplex '' K (max k₁ k₂) ⊆ Ω_n n := by
      have hs₁_pos : 0 < r₁ / ((max k₁ k₂ : ℝ) + 2) := by dsimp [r₁]; positivity
      filter_upwards [hε_lim.eventually (Iio_mem_nhds hs₁_pos)] with n hn
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, p2_mem_annulusOpen.mpr
        ⟨lt_of_lt_of_le hn (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx.2)),
         (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1 : ‖x‖ ≤ r₀ - r₁ / ((max k₁ k₂ : ℝ) + 4)).trans_lt
           (sub_lt_self r₀ (by dsimp [r₁]; positivity))⟩, rfl⟩
    have hh1 := hhit_ev hz₁ hδ₁ hz₁_e he₁_0 hcb₁_t hcb₁_K hsph₁_ne he₁_ism he₁_ic he₁_sub
    have hh2 := hhit_ev hz₂ hδ₂ hz₂_e he₂_0 hcb₂_t hcb₂_K (by simpa [hΦeq] using hsph₂_ne) he₂_ism he₂_ic he₂_sub
    obtain ⟨n, ⟨ζ₁, hζ₁, h1eq⟩, ⟨ζ₂, hζ₂, h2eq⟩, hKn⟩ := (hh1.and (hh2.and hK_ev_max)).exists
    have hm1 : e₁.symm ζ₁ ∈ Ω_n n := hKn (Set.image_mono (hK_mono (le_max_left k₁ k₂)) (hcb₁_K ⟨ζ₁, ball_subset_closedBall hζ₁, rfl⟩))
    have hm2 : e₂.symm ζ₂ ∈ Ω_n n := hKn (Set.image_mono (hK_mono (le_max_right k₁ k₂)) (hcb₂_K ⟨ζ₂, ball_subset_closedBall hζ₂, rfl⟩))
    have heq_e := (hΦn_bij n).1.injOn hm1 hm2 (h1eq.trans (hΦeq.trans h2eq.symm))
    exact Set.disjoint_left.mp hdisj ⟨ζ₁, ball_subset_closedBall hζ₁, rfl⟩ ⟨ζ₂, ball_subset_closedBall hζ₂, heq_e.symm⟩
  -- Surjectivity Φ '' ΩC = punctured (via outer cap comparison + inner capacity bound!)
  have hΦ_surj : SurjOn Φ ΩC punctured := by
    intro w₀ hw₀
    have hw0_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀.2
    have hw0_lt1 : ‖w₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw₀.1
    have hlog_pos : 0 < -Real.log ‖w₀‖ := by linarith [Real.log_neg hw0_pos hw0_lt1]
    -- Inner bound: choose k_in with 2 * F_seq k_in < ‖w₀‖
    obtain ⟨k_in, hk_in⟩ := (hF_lim.eventually (Iio_mem_nhds (by linarith : 0 < ‖w₀‖ / 2))).exists
    have hε_kin_pos : 0 < ε_seq k_in := (hε_mem k_in).1
    have hε_kin_lt : ε_seq k_in < r₀ := (hε_mem k_in).2.trans (by norm_num [r₁, r₀])
    -- Outer bound: compare v_n n with (M_bd + 1) * g_seq 0 on annulusOpen (ε_seq 0) r₀
    have hε0_pos : 0 < ε_seq 0 := (hε_mem 0).1
    have hε0_lt : ε_seq 0 < r₀ := (hε_mem 0).2.trans (by norm_num [r₁, r₀])
    obtain ⟨k_bd, _, _, hcb_bd⟩ := hmem_K_int (ε_seq 0 • p2E0) (p2_mem_annulusOpen.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg hε0_pos.le,
        show ‖p2E0‖ = 1 by have : ‖p2E0‖ ^ 2 = 1 := by rw [p2_norm_sq_eq']; simp
                           nlinarith [norm_nonneg p2E0], mul_one]
      exact ⟨hε0_pos, hε0_lt⟩)
    -- Better: pick k_bd large enough that ALL of sphere 0 (ε_seq 0) lies inside K k_bd
    have hsph0_K : ∃ k_bd : ℕ, Metric.sphere (0 : P2) (ε_seq 0) ⊆ K k_bd := by
      have h1 : Tendsto (fun k : ℕ ↦ r₁ / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa [div_eq_mul_inv] using (ht.congr fun k ↦ by dsimp [Function.comp_def]; push_cast; ring_nf).const_mul r₁
      obtain ⟨k_bd, hk_bd⟩ := (h1.eventually (Iio_mem_nhds hε0_pos)).exists
      refine ⟨k_bd, fun x hx ↦ ?_⟩
      have hnx : ‖x‖ = ε_seq 0 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      have h2 : ε_seq 0 ≤ r₀ - r₁ / ((k_bd : ℝ) + 4) := by
        have : r₁ / ((k_bd : ℝ) + 4) ≤ r₁ / 4 := div_le_div_of_nonneg_left (by norm_num [r₁]) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k_bd])
        have hlt1 := (hε_mem 0).2
        dsimp [r₁, r₀] at *; linarith
      exact ⟨by rw [mem_closedBall, dist_zero_right, hnx]; exact h2,
        by rw [mem_ball, dist_zero_right, hnx, not_lt]; exact hk_bd.le⟩
    obtain ⟨k_bd, hsph0_K⟩ := hsph0_K
    have hK_bd_0 : K k_bd ⊆ (annulusOpen 0 r₀ : Set P2) := fun x hx ↦
      p2_mem_annulusOpen.mpr
        ⟨lt_of_lt_of_le (div_pos (by norm_num [r₁]) (by positivity) : 0 < r₁ / ((k_bd : ℝ) + 2)) (not_lt.mp (by simpa [mem_ball, dist_zero_right] using hx.2)),
         (by simpa [mem_closedBall, dist_zero_right] using hx.1 : ‖x‖ ≤ r₀ - r₁ / ((k_bd : ℝ) + 4)).trans_lt
           (sub_lt_self r₀ (by dsimp [r₁]; positivity))⟩
    obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : P2) (ε_seq 0)).exists_bound_of_continuousOn
      (hv_cd.continuousOn.mono (hsph0_K.trans hK_bd_0))
    let C_out : ℝ := max M₀ 0 + 1
    have hCout_pos : 0 < C_out := by dsimp [C_out]; positivity
    -- Pick δ_out > 0 so that on annulusOpen (ε_seq 0) r₀ with ‖x‖ ≥ r₀ - δ_out, C_out * g_seq 0 x < -Real.log ‖w₀‖
    have hδ_out_ex : ∃ s_out : ℝ, ε_seq 0 < s_out ∧ s_out < r₀ ∧
        ∀ x ∈ (annulusOpen (ε_seq 0) r₀ : Set P2), s_out ≤ ‖x‖ → C_out * g_seq 0 x < -Real.log ‖w₀‖ := by
      by_contra hnot; push Not at hnot
      have hseq : ∀ m : ℕ, ∃ x ∈ (annulusOpen (ε_seq 0) r₀ : Set P2),
          r₀ - (r₀ - ε_seq 0) / ((m : ℝ) + 2) ≤ ‖x‖ ∧ -Real.log ‖w₀‖ ≤ C_out * g_seq 0 x := fun m ↦
        hnot (r₀ - (r₀ - ε_seq 0) / ((m : ℝ) + 2))
          (by have : (r₀ - ε_seq 0) / ((m : ℝ) + 2) < r₀ - ε_seq 0 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
              linarith)
          (by linarith [div_pos (sub_pos.mpr hε0_lt) (by positivity : (0 : ℝ) < (m : ℝ) + 2)])
      choose seq hseqΩ hseqn hseqg using hseq
      obtain ⟨x_lim, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : P2) r₀).tendsto_subseq
        fun m ↦ mem_closedBall_zero_iff.mpr (p2_mem_annulusOpen.mp (hseqΩ m)).2.le
      have hx_sph : x_lim ∈ Metric.sphere (0 : P2) r₀ := by
        rw [Metric.mem_sphere, dist_zero_right]
        have h2 : Tendsto (fun m ↦ r₀ - (r₀ - ε_seq 0) / ((φ m : ℝ) + 2)) atTop (𝓝 r₀) := by
          have ht := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).comp hφ_mono.tendsto_atTop
          have ht' : Tendsto (fun m ↦ (1 : ℝ) / ((φ m : ℝ) + 2)) atTop (𝓝 0) :=
            ht.congr fun m ↦ by dsimp [Function.comp_def]; push_cast; ring_nf
          simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (ht'.const_mul (r₀ - ε_seq 0))
        exact le_antisymm (le_of_tendsto hφ_lim.norm (Filter.Eventually.of_forall fun m ↦ (p2_mem_annulusOpen.mp (hseqΩ (φ m))).2.le))
          (le_of_tendsto_of_tendsto h2 hφ_lim.norm (Filter.Eventually.of_forall fun m ↦ hseqn (φ m)))
      have hg_l := ((hg_out 0 x_lim hx_sph).const_mul C_out).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim (Filter.Eventually.of_forall fun m ↦ hseqΩ (φ m)))
      rw [mul_zero] at hg_l
      linarith [ge_of_tendsto hg_l (Filter.Eventually.of_forall fun m ↦ hseqg (φ m))]
    obtain ⟨s_out, hs_out_gt, hs_out_lt, hs_out_g⟩ := hδ_out_ex
    -- Pick a fixed compact K k* containing {x | ε_seq k_in ≤ ‖x‖ ≤ s_out}
    have hk_star_ex : ∃ k_star : ℕ,
        ∀ x : P2, ε_seq k_in ≤ ‖x‖ → ‖x‖ ≤ s_out → x ∈ K k_star := by
      have h1 : Tendsto (fun k : ℕ ↦ r₁ / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa [div_eq_mul_inv] using (ht.congr fun k ↦ by dsimp [Function.comp_def]; push_cast; ring_nf).const_mul r₁
      have h2 : Tendsto (fun k : ℕ ↦ r₀ - r₁ / ((k : ℝ) + 4)) atTop (𝓝 r₀) := by
        have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)
        simpa [div_eq_mul_inv] using tendsto_const_nhds.sub
          ((ht.congr fun k ↦ by dsimp [Function.comp_def]; push_cast; ring_nf).const_mul r₁)
      obtain ⟨k_star, hk1, hk2⟩ := ((h1.eventually (Iio_mem_nhds hε_kin_pos)).and (h2.eventually (Ioi_mem_nhds hs_out_lt))).exists
      exact ⟨k_star, fun x hge hle ↦ ⟨by rw [mem_closedBall, dist_zero_right]; linarith,
        by rw [mem_ball, dist_zero_right, not_lt]; linarith⟩⟩
    obtain ⟨k_star, hk_star⟩ := hk_star_ex
    -- For uniform ellipticity on annulusOpen (ε_seq 0 / 2) ((r₀ + 1) / 2)
    let V_ell : Set P2 := annulusOpen (ε_seq 0 / 2) ((r₀ + 1) / 2)
    have hV_open : IsOpen V_ell := (annulusOpen _ _).isOpen
    have hcl_V : closedBall (0 : P2) r₀ \ ball (0 : P2) (ε_seq 0) ⊆ V_ell := fun x hx ↦
      p2_mem_annulusOpen.mpr
        ⟨by have : ε_seq 0 ≤ ‖x‖ := not_lt.mp (by simpa [mem_ball, dist_zero_right] using hx.2); linarith,
         by have hle : ‖x‖ ≤ r₀ := by simpa [mem_closedBall, dist_zero_right] using hx.1
            dsimp only [r₀] at hle ⊢; linarith⟩
    have hK_ell_sub : closedBall (0 : P2) ((r₀ + 1) / 2) \ ball (0 : P2) (ε_seq 0 / 2) ⊆ U := fun x hx ↦
      ⟨by rw [mem_ball, dist_zero_right]
          have : ‖x‖ ≤ (r₀ + 1) / 2 := by simpa [mem_closedBall, dist_zero_right] using hx.1
          dsimp [r₀] at *; linarith,
       fun h0 ↦ by
         have := hx.2; rw [h0, mem_ball, dist_zero_right, norm_zero] at this; exact this (half_pos hε0_pos)⟩
    obtain ⟨lam, Lam, hell_cl⟩ := exists_uniformlyEllipticOn_hodgeMatrix_of_isCompact
      hU_open hf_smooth hf_imm ((isCompact_closedBall (0 : P2) ((r₀ + 1) / 2)).diff isOpen_ball) hK_ell_sub
    have hell_V : UniformlyEllipticOn V_ell a lam Lam :=
      hell_cl.mono_set fun x hx ↦
        ⟨mem_closedBall_zero_iff.mpr (p2_mem_annulusOpen.mp hx).2.le,
         by simp [mem_ball, dist_zero_right, not_lt.mpr (p2_mem_annulusOpen.mp hx).1.le]⟩
    -- Preimages x_n eventually exist and stay inside K k_star
    have hpre_ev : ∀ᶠ n in atTop, ∃ x_n ∈ K k_star, Φ_n n (p2ToComplex x_n) = w₀ := by
      filter_upwards [hexpM_lim.eventually (Iio_mem_nhds hw0_pos),
        hε_lim.eventually (Iio_mem_nhds hε_kin_pos),
        hε_lim.eventually (Iio_mem_nhds hε0_pos),
        Metric.tendstoUniformlyOn_iff.mp (hconv k_bd).1 1 one_pos] with n hMn hεk hε0 hvc
      have hw0_A : w₀ ∈ A_n n := ⟨hMn, hw0_lt1⟩
      obtain ⟨z_n, hz_n, hzn_eq⟩ := (hΦn_bij n).1.surjOn hw0_A
      let x_n := p2ToComplex.symm z_n
      have hxn : x_n ∈ (annulusOpen (ε_seq n) r₀ : Set P2) := by
        obtain ⟨x, hx, rfl⟩ := hz_n; simpa [x_n] using hx
      have hxn_eq : Φ_n n (p2ToComplex x_n) = w₀ := by simpa [x_n] using hzn_eq
      -- Inner bound: ε_seq k_in ≤ ‖x_n‖
      have hge_in : ε_seq k_in ≤ ‖x_n‖ := by
        by_contra hlt; push Not at hlt
        have hgk_lint : ∫⁻ x in (annulusOpen (ε_seq k_in) r₀ : Set P2),
            ENNReal.ofReal (matrixBilinearForm (a x) (∇ (g_seq k_in) x) (∇ (g_seq k_in) x)) =
            ENNReal.ofReal (F_seq k_in) := by
          have hnn : ∀ x ∈ (annulusOpen (ε_seq k_in) r₀ : Set P2),
              0 ≤ matrixBilinearForm (a x) (∇ (g_seq k_in) x) (∇ (g_seq k_in) x) := fun x hx ↦ by
            by_cases h0 : ∇ (g_seq k_in) x = 0
            · rw [h0]; simp
            · rw [matrixBilinearForm_apply]
              exact (hodgeMatrix_quad_pos (hf_imm x (hsub_n k_in hx)) h0).le
          have hmeas_g : IntegrableOn (fun x ↦ matrixBilinearForm (a x) (∇ (g_seq k_in) x) (∇ (g_seq k_in) x))
              (annulusOpen (ε_seq k_in) r₀ : Set P2) := by
            by_contra hnot_i
            have h0 : ∫ x in (annulusOpen (ε_seq k_in) r₀ : Set P2),
                matrixBilinearForm (a x) (∇ (g_seq k_in) x) (∇ (g_seq k_in) x) = 0 := integral_undef hnot_i
            linarith [hg_en k_in, hF_pos k_in]
          rw [← ofReal_integral_eq_lintegral_ofReal hmeas_g
            (ae_restrict_of_forall_mem (annulusOpen (ε_seq k_in) r₀).isOpen.measurableSet hnn), hg_en k_in]
        have hcap := norm_le_two_mul_flux_of_le_inner hU_open hf_smooth hf_imm
          (hε_mem n).1 hεk hε_kin_lt (hrmid_n n) (hM_pos n) Subset.rfl (by norm_num [r₀])
          (hvn_props n).1 (hvn_props n).2.1 (hvn_props n).2.2.2.2.2 (hvn_props n).2.2.2.1 (hvn_props n).2.2.2.2.1
          (hΦn_bij n).1 (hΦn_bij n).2 (hg_cd k_in) (hg_in k_in) (hg_out k_in) hgk_lint hxn hlt.le
        change ‖Φ_n n (p2ToComplex x_n)‖ ≤ _ at hcap; rw [hxn_eq] at hcap; linarith
      -- Outer bound: ‖x_n‖ ≤ s_out
      have hle_out : ‖x_n‖ ≤ s_out := by
        by_contra hgt; push Not at hgt
        have hxn_0 : x_n ∈ (annulusOpen (ε_seq 0) r₀ : Set P2) :=
          p2_mem_annulusOpen.mpr ⟨hs_out_gt.trans hgt, (p2_mem_annulusOpen.mp hxn).2⟩
        have hle_v : v_n n x_n - C_out * g_seq 0 x_n ≤ 0 := by
          refine divGrad_le_zero_of_frontier_le_zero hε0_pos hε0_lt hV_open hcl_V hell_V
            (fun x _ ↦ hodgeMatrix_isSymm f x)
            (fun i j ↦ (((contDiffOn_pb_and_hodgeMatrix hU_open hf_smooth hf_imm).2.2.2.2.2 i j).mono
              (fun x hx ↦ hK_ell_sub ⟨mem_closedBall_zero_iff.mpr (p2_mem_annulusOpen.mp hx).2.le,
                by simp [mem_ball, dist_zero_right, not_lt.mpr (p2_mem_annulusOpen.mp hx).1.le]⟩)).of_le (by simp))
            (((hvn_props n).1.mono fun x hx ↦ p2_mem_annulusOpen.mpr ⟨hε0.trans (p2_mem_annulusOpen.mp hx).1, (p2_mem_annulusOpen.mp hx).2⟩).sub
              (contDiffOn_const.mul (hg_cd 0)) |>.of_le (by simp))
            (fun x hx ↦ by
              have hx_n : x ∈ (annulusOpen (ε_seq n) r₀ : Set P2) :=
                p2_mem_annulusOpen.mpr ⟨hε0.trans (p2_mem_annulusOpen.mp hx).1, (p2_mem_annulusOpen.mp hx).2⟩
              have ha_d : ∀ i j, DifferentiableAt ℝ (fun y ↦ a y i j) x := fun i j ↦
                (((contDiffOn_pb_and_hodgeMatrix hU_open hf_smooth hf_imm).2.2.2.2.2 i j).contDiffAt
                  (hU_open.mem_nhds (hsub_n 0 hx))).differentiableAt (by simp)
              have hu2 : ContDiffAt ℝ 2 (v_n n) x :=
                ((hvn_props n).1.contDiffAt ((annulusOpen (ε_seq n) r₀).isOpen.mem_nhds hx_n)).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
              have hv2 : ContDiffAt ℝ 2 (fun y ↦ -(C_out * g_seq 0 y)) x :=
                (((contDiffOn_const.mul (hg_cd 0)).contDiffAt ((annulusOpen (ε_seq 0) r₀).isOpen.mem_nhds hx)).neg).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
              have hd_sub := varDivGrad_add ha_d hu2 hv2
              have h0_v := (hvn_props n).2.1 x hx_n
              have h0_g : varDivGrad a (fun y ↦ -(C_out * g_seq 0 y)) x = 0 := by
                have hcomp (k : Fin 2) : (fun y ↦ (a y *ᵥ (∇ (fun z ↦ -(C_out * g_seq 0 z)) y).ofLp) k) =ᶠ[𝓝 x]
                    fun y ↦ (-C_out) * (a y *ᵥ (∇ (g_seq 0) y).ofLp) k := by
                  filter_upwards [(annulusOpen (ε_seq 0) r₀).isOpen.mem_nhds hx] with y hy
                  have hdy : DifferentiableAt ℝ (g_seq 0) y :=
                    ((hg_cd 0).contDiffAt ((annulusOpen (ε_seq 0) r₀).isOpen.mem_nhds hy)).differentiableAt (by simp)
                  have hgr : ∇ (fun z ↦ -(C_out * g_seq 0 z)) y = (-C_out) • ∇ (g_seq 0) y := by
                    ext i; fin_cases i
                    · change (∇ (fun z ↦ -(C_out * g_seq 0 z)) y).ofLp 0 = (-C_out • ∇ (g_seq 0) y).ofLp 0
                      rw [p2_gradient_apply_0', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, p2_gradient_apply_0',
                        show (fun z ↦ -(C_out * g_seq 0 z)) = fun z ↦ (-C_out) * g_seq 0 z by ext z; ring,
                        fderiv_const_mul hdy]; simp
                    · change (∇ (fun z ↦ -(C_out * g_seq 0 z)) y).ofLp 1 = (-C_out • ∇ (g_seq 0) y).ofLp 1
                      rw [p2_gradient_apply_1', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, p2_gradient_apply_1',
                        show (fun z ↦ -(C_out * g_seq 0 z)) = fun z ↦ (-C_out) * g_seq 0 z by ext z; ring,
                        fderiv_const_mul hdy]; simp
                  rw [hgr]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
                have hd (k : Fin 2) : DifferentiableAt ℝ (fun y ↦ (a y *ᵥ (∇ (g_seq 0) y).ofLp) k) x := by
                  have ha_c := (contDiffOn_pb_and_hodgeMatrix hU_open hf_smooth hf_imm).2.2.2.2.2
                  have hfd := (((hg_cd 0).contDiffAt ((annulusOpen (ε_seq 0) r₀).isOpen.mem_nhds hx)).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).fderiv_right
                    (m := (1 : ℕ∞ω)) (by norm_num) |>.differentiableAt (by simp)
                  have heq : (fun y ↦ (a y *ᵥ (∇ (g_seq 0) y).ofLp) k) =
                      fun y ↦ a y k 0 * fderiv ℝ (g_seq 0) y p2E0 + a y k 1 * fderiv ℝ (g_seq 0) y p2E1 := by
                    ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p2_gradient_apply_0', p2_gradient_apply_1']
                  rw [heq]
                  exact (((ha_c k 0).contDiffAt (hU_open.mem_nhds (hsub_n 0 hx))).differentiableAt (by simp) |>.mul
                    ((ContinuousLinearMap.apply ℝ ℝ p2E0).differentiableAt.comp x hfd)).add
                    (((ha_c k 1).contDiffAt (hU_open.mem_nhds (hsub_n 0 hx))).differentiableAt (by simp) |>.mul
                    ((ContinuousLinearMap.apply ℝ ℝ p2E1).differentiableAt.comp x hfd))
                have hfd0 := (hcomp 0).fderiv_eq.trans (fderiv_const_mul (hd 0) (-C_out))
                have hfd1 := (hcomp 1).fderiv_eq.trans (fderiv_const_mul (hd 1) (-C_out))
                rw [varDivGrad, hfd0, hfd1]
                have hg0 := (hg_props 0 x hx).1; rw [varDivGrad] at hg0
                change (fderiv ℝ (fun y ↦ (a y *ᵥ (∇ (g_seq 0) y).ofLp) 0) x) p2E0 +
                    (fderiv ℝ (fun y ↦ (a y *ᵥ (∇ (g_seq 0) y).ofLp) 1) x) p2E1 = 0 at hg0
                simp only [smul_apply, smul_eq_mul]
                rw [← mul_add, hg0, mul_zero]
              rw [show (fun y ↦ v_n n y - C_out * g_seq 0 y) = fun y ↦ v_n n y + -(C_out * g_seq 0 y) by ext y; ring,
                hd_sub, h0_v, h0_g, add_zero])
            (fun x hx ↦ by
              rcases p2_frontier_annulusOpen_subset hx with hin | hout
              · have hx_n : x ∈ (annulusOpen (ε_seq n) r₀ : Set P2) :=
                  p2_mem_annulusOpen.mpr ⟨by rw [mem_sphere, dist_zero_right] at hin; linarith,
                    by rw [mem_sphere, dist_zero_right] at hin; linarith⟩
                have hvn_c := ((hvn_props n).1.continuousOn.continuousAt ((annulusOpen (ε_seq n) r₀).isOpen.mem_nhds hx_n)).tendsto.mono_left
                  (nhdsWithin_le_nhds (s := (annulusOpen (ε_seq 0) r₀ : Set P2)))
                have hvn_bd : v_n n x ≤ C_out := by
                  have hd := hvc x (hsph0_K hin)
                  have hv0 := hM₀ x hin
                  rw [Real.dist_eq] at hd; rw [Real.norm_eq_abs] at hv0
                  have h1 : -1 < v x - v_n n x := (abs_lt.mp hd).1
                  have h2 : v x ≤ M₀ := (le_abs_self _).trans hv0
                  dsimp only [C_out]; linarith [le_max_left M₀ 0]
                exact ⟨v_n n x - C_out, by linarith, by simpa using hvn_c.sub ((hg_in 0 x hin).const_mul C_out)⟩
              · refine ⟨0, le_rfl, ?_⟩
                have hvn_l := ((hvn_props n).2.2.2.2.1 x hout).mono_left (nhdsWithin_mono x fun y hy ↦
                  p2_mem_annulusOpen.mpr ⟨hε0.trans (p2_mem_annulusOpen.mp hy).1, (p2_mem_annulusOpen.mp hy).2⟩)
                simpa using hvn_l.sub ((hg_out 0 x hout).const_mul C_out))
            x_n hxn_0
        have hv_val : v_n n x_n = -Real.log ‖w₀‖ := by
          have hn := congrArg (fun u : ℂ ↦ -Real.log ‖u‖) hxn_eq
          dsimp only [Φ_n] at hn
          rw [norm_harmonicConjExp, p2ToComplex.symm_apply_apply, Real.log_exp] at hn
          linarith
        linarith [hs_out_g x_n hxn_0 hgt.le]
      exact ⟨x_n, hk_star x_n hge_in hle_out, hxn_eq⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hpre_ev
    choose x_seq hx_mem hx_eq using fun m : ℕ ↦ hN (m + N) (Nat.le_add_left N m)
    have hK_cpt : IsCompact (K k_star) := (isCompact_closedBall (0 : P2) _).diff isOpen_ball
    obtain ⟨x_lim, hx_lim_K, φ, hφ_mono, hφ_lim⟩ := hK_cpt.tendsto_subseq hx_mem
    have hx_lim_0 : x_lim ∈ (annulusOpen 0 r₀ : Set P2) :=
      p2_mem_annulusOpen.mpr
        ⟨lt_of_lt_of_le (div_pos (by norm_num [r₁]) (by positivity) : 0 < r₁ / ((k_star : ℝ) + 2)) (not_lt.mp (by simpa [mem_ball, dist_zero_right] using hx_lim_K.2)),
         (by simpa [mem_closedBall, dist_zero_right] using hx_lim_K.1 : ‖x_lim‖ ≤ r₀ - r₁ / ((k_star : ℝ) + 4)).trans_lt
           (sub_lt_self r₀ (by dsimp [r₁]; positivity))⟩
    refine ⟨p2ToComplex x_lim, ⟨x_lim, hx_lim_0, rfl⟩, ?_⟩
    have hlim_seq : Tendsto (fun m ↦ Φ_n (φ m + N) (p2ToComplex (x_seq (φ m)))) atTop (𝓝 (Φ (p2ToComplex x_lim))) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have h1 := (Metric.tendstoUniformlyOn_iff.mp (hΦ_unif k_star)) (η / 2) (half_pos hη)
      have h2 := Metric.tendsto_atTop.mp
        ((hΦ_sm.continuousOn.continuousAt (hΩC_open.mem_nhds ⟨x_lim, hx_lim_0, rfl⟩)).tendsto.comp
          (p2ToComplex.continuous.continuousAt.tendsto.comp hφ_lim)) (η / 2) (half_pos hη)
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop).eventually h1)
      obtain ⟨M₂, hM₂⟩ := h2
      refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
      calc dist (Φ_n (φ m + N) (p2ToComplex (x_seq (φ m)))) (Φ (p2ToComplex x_lim))
          ≤ dist (Φ_n (φ m + N) (p2ToComplex (x_seq (φ m)))) (Φ (p2ToComplex (x_seq (φ m)))) +
            dist (Φ (p2ToComplex (x_seq (φ m)))) (Φ (p2ToComplex x_lim)) := dist_triangle _ _ _
        _ < η / 2 + η / 2 := add_lt_add
            (by rw [dist_comm]; exact hM₁ m ((le_max_left _ _).trans hm) _ ⟨x_seq (φ m), hx_mem (φ m), rfl⟩)
            (hM₂ m ((le_max_right _ _).trans hm))
        _ = η := add_halves η
    exact tendsto_nhds_unique hlim_seq (by simp_rw [hx_eq]; exact tendsto_const_nhds)
  have hΦ_bij : BijOn Φ ΩC punctured := ⟨hΦ_maps, hΦ_inj, hΦ_surj⟩
  -- Define Ψ : ℂ → P2 := p2ToComplex.symm ∘ invFunOn Φ ΩC
  let ΨC : ℂ → ℂ := Function.invFunOn Φ ΩC
  let Ψ : ℂ → P2 := fun w ↦ p2ToComplex.symm (ΨC w)
  have hΨC_right : ∀ w ∈ punctured, Φ (ΨC w) = w := fun w hw ↦
    Function.invFunOn_eq (hΦ_surj hw)
  have hΨC_mem : ∀ w ∈ punctured, ΨC w ∈ ΩC := fun w hw ↦
    Function.invFunOn_mem (hΦ_surj hw)
  have hΨC_left : ∀ z ∈ ΩC, ΨC (Φ z) = z := fun z hz ↦
    hΦ_inj (hΨC_mem _ (hΦ_maps hz)) hz (hΨC_right _ (hΦ_maps hz))
  have hΨ_bij : BijOn Ψ punctured (annulusOpen 0 r₀ : Set P2) := by
    refine ⟨fun w hw ↦ by obtain ⟨x, hx, hxe⟩ := hΨC_mem w hw; dsimp only [Ψ]; rwa [← hxe, p2ToComplex.symm_apply_apply],
      fun w₁ hw₁ w₂ hw₂ heq ↦ by
        have h1 : ΨC w₁ = ΨC w₂ := p2ToComplex.symm.injective heq
        rw [← hΨC_right w₁ hw₁, ← hΨC_right w₂ hw₂, h1],
      fun x hx ↦ ⟨Φ (p2ToComplex x), hΦ_maps ⟨x, hx, rfl⟩, by
        dsimp only [Ψ]; rw [hΨC_left _ ⟨x, hx, rfl⟩, p2ToComplex.symm_apply_apply]⟩⟩
  have hΨC_sm : ContDiffOn ℝ ∞ ΨC punctured := by
    intro w hw
    have hzΩ : ΨC w ∈ ΩC := hΨC_mem w hw
    have hbij := (hΦ_chart_inj_df (ΨC w) hzΩ).2
    let L : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
    have hΦ_at : ContDiffAt ℝ ∞ Φ (ΨC w) := hΦ_sm.contDiffAt (hΩC_open.mem_nhds hzΩ)
    have hstrict := hΦ_at.hasStrictFDerivAt (f' := (L : ℂ →L[ℝ] ℂ))
      ((hΦ_at.differentiableAt (by simp)).hasFDerivAt) (by simp)
    have hinv_cd : ContDiffAt ℝ ∞ (hstrict.localInverse Φ L (ΨC w)) (Φ (ΨC w)) :=
      hΦ_at.to_localInverse (f' := L) ((hΦ_at.differentiableAt (by simp)).hasFDerivAt) (by simp)
    rw [hΨC_right w hw] at hinv_cd
    have heq_ev : ΨC =ᶠ[𝓝 w] hstrict.localInverse Φ L (ΨC w) := by
      have hmem_t : ∀ᶠ y in 𝓝 w, hstrict.localInverse Φ L (ΨC w) y ∈ ΩC :=
        hinv_cd.continuousAt.tendsto.eventually (by
          have h0 : hstrict.localInverse Φ L (ΨC w) (Φ (ΨC w)) = ΨC w :=
            hstrict.localInverse_apply_image
          rw [hΨC_right w hw] at h0
          rw [h0]
          exact hΩC_open.mem_nhds hzΩ)
      have hri := hstrict.eventually_right_inverse
      rw [hΨC_right w hw] at hri
      filter_upwards [hri, hmem_t,
        (isOpen_ball.sdiff isClosed_singleton).mem_nhds hw] with y hyr hyΩ hyP
      exact hΦ_inj (hΨC_mem y hyP) hyΩ ((hΨC_right y hyP).trans hyr.symm)
    exact (hinv_cd.congr_of_eventuallyEq heq_ev).contDiffWithinAt
  have hΨ_sm : ContDiffOn ℝ ∞ Ψ punctured :=
    p2ToComplex.symm.contDiff.contDiffOn.comp hΨC_sm (fun _ _ ↦ mem_univ _)
  have hΨ_bij_fd : ∀ w ∈ punctured, Bijective (fderiv ℝ Ψ w) := fun w hw ↦ by
    have hzΩ : ΨC w ∈ ΩC := hΨC_mem w hw
    have hbij_Φ := (hΦ_chart_inj_df (ΨC w) hzΩ).2
    have h1 := ((hΦ_sm.contDiffAt (hΩC_open.mem_nhds hzΩ)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hΨC_sm.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (h1.comp w h2).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hw) fun y hy ↦ (hΨC_right y hy).symm)
    have hlin := hcomp.unique (hasFDerivAt_id w)
    have hinj_C : Injective (fderiv ℝ ΨC w) := fun u₁ u₂ hu ↦ by
      calc u₁ = fderiv ℝ Φ (ΨC w) (fderiv ℝ ΨC w u₁) := (DFunLike.congr_fun hlin u₁).symm
        _ = fderiv ℝ Φ (ΨC w) (fderiv ℝ ΨC w u₂) := by rw [hu]
        _ = u₂ := DFunLike.congr_fun hlin u₂
    have hfd_Ψ : fderiv ℝ Ψ w = p2ToComplex.symm.toContinuousLinearMap.comp (fderiv ℝ ΨC w) :=
      (p2ToComplex.symm.hasFDerivAt.comp w h2).fderiv
    rw [hfd_Ψ]
    exact ⟨p2ToComplex.symm.injective.comp hinj_C,
      p2ToComplex.symm.surjective.comp (LinearMap.injective_iff_surjective.mp hinj_C)⟩
  have hnorm_Ψ : ∀ w ∈ punctured, ‖w‖ = Real.exp (-v (Ψ w)) := fun w hw ↦ by
    have h1 : ‖Φ (ΨC w)‖ = Real.exp (-v (Ψ w)) := (hΦ_norm_ne (ΨC w) (hΨC_mem w hw)).1
    rwa [hΨC_right w hw] at h1
  have hF_sm : ContDiffOn ℝ ∞ (f ∘ Ψ) punctured :=
    hf_smooth.comp hΨ_sm fun w hw ↦ hsub_0 (hΨ_bij.mapsTo hw)
  have hF_conf_imm : ∀ w ∈ punctured,
      ‖fderiv ℝ (f ∘ Ψ) w 1‖ = ‖fderiv ℝ (f ∘ Ψ) w Complex.I‖ ∧
      ⟪fderiv ℝ (f ∘ Ψ) w 1, fderiv ℝ (f ∘ Ψ) w Complex.I⟫_ℝ = 0 ∧
      Injective (fderiv ℝ (f ∘ Ψ) w) := by
    intro w hw
    have hx := hΨ_bij.mapsTo hw
    have hzΩ : ΨC w ∈ ΩC := hΨC_mem w hw
    have hbij_Φ := (hΦ_chart_inj_df (ΨC w) hzΩ).2
    let L : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective _ hbij_Φ).toContinuousLinearEquiv
    have hL_J : ∀ u : ℂ, L (hodgeACS f (Ψ w) u) = Complex.I * L u := fun u ↦ hΦ_J (ΨC w) hzΩ u
    have hconf := conformal_of_intertwines_hodgeACS (hf_imm (Ψ w) (hsub_0 hx)) hL_J
    have hfd_ΨC : fderiv ℝ ΨC w = L.symm.toContinuousLinearMap := by
      have h1 := ((hΦ_sm.contDiffAt (hΩC_open.mem_nhds hzΩ)).differentiableAt (by simp)).hasFDerivAt
      have h2 := ((hΨC_sm.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
      have hcomp := (h1.comp w h2).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hw) fun y hy ↦ (hΨC_right y hy).symm)
      have hlin := hcomp.unique (hasFDerivAt_id w)
      ext u; apply L.injective
      change fderiv ℝ Φ (ΨC w) (fderiv ℝ ΨC w u) = L (L.symm u)
      rw [L.apply_symm_apply]; exact DFunLike.congr_fun hlin u
    have hfd_F : fderiv ℝ (f ∘ Ψ) w =
        (fderiv ℝ f (Ψ w)).comp (p2ToComplex.symm.toContinuousLinearMap.comp L.symm.toContinuousLinearMap) := by
      have h1 := (hf_smooth.contDiffAt (hU_open.mem_nhds (hsub_0 hx))).differentiableAt (by simp)
      have h2 := (hΨ_sm.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hw)).differentiableAt (by simp)
      have hfd_Ψ : fderiv ℝ Ψ w = p2ToComplex.symm.toContinuousLinearMap.comp L.symm.toContinuousLinearMap := by
        rw [← hfd_ΨC]
        exact (p2ToComplex.symm.hasFDerivAt.comp w ((hΨC_sm.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [(h1.hasFDerivAt.comp w h2.hasFDerivAt).fderiv, hfd_Ψ]
    rw [hfd_F]
    exact ⟨hconf.1, hconf.2, (hf_imm (Ψ w) (hsub_0 hx)).comp (p2ToComplex.symm.injective.comp L.symm.injective)⟩
  -- Finite Dirichlet energy on ball 0 (3 / 4)
  have hF_en : IntegrableOn (fun w : ℂ ↦ ‖fderiv ℝ (f ∘ Ψ) w‖ ^ 2) (ball (0 : ℂ) (3 / 4)) := by
    let B : Set ℂ := ball (0 : ℂ) (3 / 4) \ {0}
    have hB_open : IsOpen B := isOpen_ball.sdiff isClosed_singleton
    have hB_sub : B ⊆ punctured := fun w ⟨h1, h2⟩ ↦ ⟨ball_subset_ball (by norm_num) h1, h2⟩
    have hlint : ∫⁻ w in B, ENNReal.ofReal (‖fderiv ℝ (f ∘ Ψ) w‖ ^ 2) ≤ ENNReal.ofReal (A₀ * r₀ ^ 2) := by
      have hstep1 : ∫⁻ w in B, ENNReal.ofReal (‖fderiv ℝ (f ∘ Ψ) w‖ ^ 2) =
          ∫⁻ y in p2ToComplex.symm '' B,
            ENNReal.ofReal (pbAreaDensity f (Ψ (p2ToComplex y)) * |(fderiv ℝ (Ψ ∘ p2ToComplex) y).det|) := by
        have hmp := p2ToComplex.measurePreserving
        rw [← hmp.setLIntegral_comp_preimage_emb p2ToComplex.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun w : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ (f ∘ Ψ) w‖ ^ 2)) B]
        have hpre : p2ToComplex ⁻¹' B = p2ToComplex.symm '' B := by
          ext y; exact ⟨fun hy ↦ ⟨p2ToComplex y, hy, p2ToComplex.symm_apply_apply y⟩, fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx⟩
        rw [hpre]
        refine setLIntegral_congr_fun (show MeasurableSet (p2ToComplex.symm '' B) from
          (p2ToComplex.symm.toHomeomorph.isOpenMap _ hB_open).measurableSet) fun y hy ↦ ?_
        have hw : p2ToComplex y ∈ B := by obtain ⟨w, hw, rfl⟩ := hy; simpa using hw
        have hwP : p2ToComplex y ∈ punctured := hB_sub hw
        have ⟨hnorm, horth, _⟩ := hF_conf_imm (p2ToComplex y) hwP
        have hfd_comp : fderiv ℝ ((f ∘ Ψ) ∘ p2ToComplex) y =
            (fderiv ℝ (f ∘ Ψ) (p2ToComplex y)).comp p2ToComplex.toContinuousLinearMap :=
          (((hF_sm.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hwP)).differentiableAt (by simp)).hasFDerivAt.comp
            y p2ToComplex.hasFDerivAt).fderiv
        have hpb_eq : pbAreaDensity ((f ∘ Ψ) ∘ p2ToComplex) y = ‖fderiv ℝ (f ∘ Ψ) (p2ToComplex y)‖ ^ 2 := by
          rw [conformal_opNorm_sq_eq hnorm horth, pbAreaDensity, pbDet, pbG11, pbG12, pbG22, hfd_comp]
          change Real.sqrt (‖fderiv ℝ (f ∘ Ψ) (p2ToComplex y) (p2ToComplex p2E0)‖ ^ 2 *
              ‖fderiv ℝ (f ∘ Ψ) (p2ToComplex y) (p2ToComplex p2E1)‖ ^ 2 -
              ⟪fderiv ℝ (f ∘ Ψ) (p2ToComplex y) (p2ToComplex p2E0),
                fderiv ℝ (f ∘ Ψ) (p2ToComplex y) (p2ToComplex p2E1)⟫_ℝ ^ 2) = _
          rw [p2ToComplex_e0', p2ToComplex_e1', horth, zero_pow two_ne_zero, sub_zero, ← hnorm]
          rw [show ‖fderiv ℝ (f ∘ Ψ) (p2ToComplex y) 1‖ ^ 2 * ‖fderiv ℝ (f ∘ Ψ) (p2ToComplex y) 1‖ ^ 2 =
              (‖fderiv ℝ (f ∘ Ψ) (p2ToComplex y) 1‖ ^ 2) ^ 2 by ring,
            Real.sqrt_sq (sq_nonneg _)]
        have hch := pbAreaDensity_comp (f := f) (g := Ψ ∘ p2ToComplex) (y := y)
          ((hf_smooth.contDiffAt (hU_open.mem_nhds (hsub_0 (hΨ_bij.mapsTo hwP)))).differentiableAt (by simp))
          (((hΨ_sm.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hwP)).differentiableAt (by simp)).comp
            y p2ToComplex.differentiableAt)
        rw [← hpb_eq, show (f ∘ Ψ) ∘ p2ToComplex = f ∘ (Ψ ∘ p2ToComplex) from rfl, hch]; rfl
      rw [hstep1]
      have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        (p2ToComplex.symm.toHomeomorph.isOpenMap _ hB_open).measurableSet
        (fun y hy ↦ by
          have hwP : p2ToComplex y ∈ punctured := hB_sub (by obtain ⟨w, hw, rfl⟩ := hy; simpa using hw)
          exact (((hΨ_sm.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hwP)).differentiableAt (by simp)).hasFDerivAt.comp
            y p2ToComplex.hasFDerivAt).hasFDerivWithinAt)
        (fun y₁ hy₁ y₂ hy₂ heq ↦ by
          have h1 : p2ToComplex y₁ ∈ punctured := hB_sub (by obtain ⟨w, hw, rfl⟩ := hy₁; simpa using hw)
          have h2 : p2ToComplex y₂ ∈ punctured := hB_sub (by obtain ⟨w, hw, rfl⟩ := hy₂; simpa using hw)
          exact p2ToComplex.injective (hΨ_bij.injOn h1 h2 heq))
        (fun x ↦ ENNReal.ofReal (pbAreaDensity f x))
      have himg_eq : ∫⁻ y in p2ToComplex.symm '' B,
          ENNReal.ofReal (pbAreaDensity f (Ψ (p2ToComplex y)) * |(fderiv ℝ (Ψ ∘ p2ToComplex) y).det|) =
          ∫⁻ x in (Ψ ∘ p2ToComplex) '' (p2ToComplex.symm '' B), ENNReal.ofReal (pbAreaDensity f x) := by
        change ∫⁻ x in (Ψ ∘ p2ToComplex) '' (p2ToComplex.symm '' B), ENNReal.ofReal (pbAreaDensity f x) = _ at hjac
        rw [hjac]
        refine setLIntegral_congr_fun (show MeasurableSet (p2ToComplex.symm '' B) from
          (p2ToComplex.symm.toHomeomorph.isOpenMap _ hB_open).measurableSet) fun y hy ↦ ?_
        have hwP : p2ToComplex y ∈ punctured := hB_sub (by obtain ⟨w, hw, rfl⟩ := hy; simpa using hw)
        have hnn : 0 ≤ pbAreaDensity f (Ψ (p2ToComplex y)) := (pbAreaDensity_pos (hf_imm _ (hsub_0 (hΨ_bij.mapsTo hwP)))).le
        have hfd_eq : fderiv ℝ (Ψ ∘ p2ToComplex) y =
            (fderiv ℝ Ψ (p2ToComplex y)).comp p2ToComplex.toContinuousLinearMap :=
          (((hΨ_sm.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hwP)).differentiableAt (by simp)).hasFDerivAt.comp
            y p2ToComplex.hasFDerivAt).fderiv
        rw [ENNReal.ofReal_mul hnn, mul_comm, hfd_eq]
        congr 3
      rw [himg_eq]
      have hsub_img : (Ψ ∘ p2ToComplex) '' (p2ToComplex.symm '' B) ⊆ ball (0 : P2) r₀ \ {0} := by
        rintro _ ⟨y, hy, rfl⟩
        have hwP : p2ToComplex y ∈ punctured := hB_sub (by obtain ⟨w, hw, rfl⟩ := hy; simpa using hw)
        have hxy := p2_mem_annulusOpen.mp (hΨ_bij.mapsTo hwP)
        exact ⟨by simpa [mem_ball, dist_zero_right] using hxy.2,
          fun h0 ↦ by change Ψ (p2ToComplex y) = 0 at h0; rw [h0, norm_zero] at hxy; linarith [hxy.1]⟩
      exact (lintegral_mono_set hsub_img).trans (harea r₀ (by norm_num [r₀]))
    have hB_ae : B =ᵐ[volume] ball (0 : ℂ) (3 / 4) :=
      ae_eq_set.mpr ⟨by simp [B],
        by rw [show ball (0 : ℂ) (3 / 4) \ B = {0} by ext w; simp [B], measure_singleton]⟩
    have hmeas : AEStronglyMeasurable (fun w : ℂ ↦ ‖fderiv ℝ (f ∘ Ψ) w‖ ^ 2) (volume.restrict B) :=
      (((hF_sm.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).fderiv_of_isOpen (isOpen_ball.sdiff isClosed_singleton)
        (m := (0 : ℕ∞ω)) (by simp)).continuousOn.mono hB_sub |>.norm.pow 2).aestronglyMeasurable hB_open.measurableSet
    have hint_B : IntegrableOn (fun w : ℂ ↦ ‖fderiv ℝ (f ∘ Ψ) w‖ ^ 2) B := by
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact hlint.trans_lt ENNReal.ofReal_lt_top
    exact hint_B.congr_set_ae hB_ae.symm
  -- Tendsto Ψ (𝓝[≠] 0) (𝓝 0) (via norm_le_two_mul_flux_of_le_inner) and Tendsto (f ∘ Ψ) (𝓝[≠] 0) (𝓝 c)
  have hΨ_lim : Tendsto Ψ (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    let δ' := min δ r₀
    have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num [r₀])
    -- Bound v on closedBall 0 r₀ \ ball 0 δ' using continuity + v → 0 on sphere 0 r₀!
    have hMδ_ex : ∃ M_δ : ℝ, 0 ≤ M_δ ∧ ∀ x ∈ (annulusOpen 0 r₀ : Set P2), δ' ≤ ‖x‖ → v x ≤ M_δ := by
      rcases eq_or_lt_of_le (min_le_right δ r₀) with heq | hlt
      · refine ⟨0, le_rfl, fun x hx hge ↦ ?_⟩
        linarith [(p2_mem_annulusOpen.mp hx).2]
      · classical
        let v_ext : P2 → ℝ := fun x ↦ if x ∈ (annulusOpen 0 r₀ : Set P2) then v x else 0
        let Kδ : Set P2 := closedBall (0 : P2) r₀ \ ball (0 : P2) δ'
        have hv_ext_c : ContinuousOn v_ext Kδ := by
          intro x hx
          by_cases hxΩ : x ∈ (annulusOpen 0 r₀ : Set P2)
          · exact (ContinuousAt.congr (hv_cd.continuousOn.continuousAt ((annulusOpen 0 r₀).isOpen.mem_nhds hxΩ))
              (Filter.eventually_of_mem ((annulusOpen 0 r₀).isOpen.mem_nhds hxΩ) fun y hy ↦ by
                show v y = v_ext y; dsimp only [v_ext]; exact (ite_eq_left hy).symm)).continuousWithinAt
          · have hnorm_x : ‖x‖ = r₀ := by
              have hle : ‖x‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
              have hge : δ' ≤ ‖x‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx.2)
              by_contra hne; exact hxΩ (p2_mem_annulusOpen.mpr ⟨lt_of_lt_of_le hδ'_pos hge, lt_of_le_of_ne hle hne⟩)
            have ht := hv_out x (by rwa [Metric.mem_sphere, dist_zero_right])
            rw [ContinuousWithinAt, show v_ext x = 0 by dsimp only [v_ext]; exact ite_eq_right hxΩ,
              Metric.tendsto_nhdsWithin_nhds]
            intro ε hε
            obtain ⟨η, hη, hη_p⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht ε hε
            refine ⟨η, hη, fun y hy hdist ↦ ?_⟩
            by_cases hyΩ : y ∈ (annulusOpen 0 r₀ : Set P2)
            · rw [show v_ext y = v y by dsimp only [v_ext]; exact ite_eq_left hyΩ]; exact hη_p hyΩ hdist
            · rw [show v_ext y = 0 by dsimp only [v_ext]; exact ite_eq_right hyΩ, dist_self]; exact hε
        obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : P2) r₀).diff isOpen_ball).exists_bound_of_continuousOn hv_ext_c
        refine ⟨max M 0, le_max_right _ _, fun x hx hge ↦ ?_⟩
        have h1 := hM x ⟨mem_closedBall_zero_iff.mpr (p2_mem_annulusOpen.mp hx).2.le,
          by simp [Metric.mem_ball, dist_zero_right, not_lt.mpr hge]⟩
        rw [show v_ext x = v x by dsimp only [v_ext]; exact ite_eq_left hx, Real.norm_eq_abs] at h1
        exact (le_abs_self _).trans (h1.trans (le_max_left M 0))
    obtain ⟨M_δ, _, hM_δ⟩ := hMδ_ex
    refine ⟨min (Real.exp (-M_δ)) 1, lt_min (Real.exp_pos _) one_pos, fun w hw_ne hw_d ↦ ?_⟩
    have hw_lt : ‖w‖ < min (Real.exp (-M_δ)) 1 := by simpa [Complex.dist_eq] using hw_d
    have hwP : w ∈ punctured := ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hw_lt.trans_le (min_le_right _ _), hw_ne⟩
    have hx := hΨ_bij.mapsTo hwP
    have hnorm_w := hnorm_Ψ w hwP
    have hv_gt : M_δ < v (Ψ w) := by
      have : Real.exp (-v (Ψ w)) < Real.exp (-M_δ) := by rw [← hnorm_w]; exact hw_lt.trans_le (min_le_left _ _)
      linarith [Real.exp_lt_exp.mp this]
    rw [dist_zero_right]
    by_contra hge; push Not at hge
    exact hv_gt.not_ge (hM_δ (Ψ w) hx ((min_le_left δ r₀).trans hge))
  have hF_lim_c : Tendsto (f ∘ Ψ) (𝓝[≠] 0) (𝓝 c) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    obtain ⟨δ, hδ, hδ_p⟩ := Metric.tendsto_nhdsWithin_nhds.mp hΨ_lim (min (η / r_end) (1 / 2))
      (lt_min (div_pos hη hr_end) (by norm_num))
    refine ⟨min δ 1, lt_min hδ one_pos, fun w hw_ne hw_d ↦ ?_⟩
    have hwP : w ∈ punctured := ⟨by rw [Metric.mem_ball, dist_zero_right]; exact (by simpa [Complex.dist_eq] using hw_d : ‖w‖ < min δ 1).trans_le (min_le_right _ _), hw_ne⟩
    have hΨ_lt : ‖Ψ w‖ < min (η / r_end) (1 / 2) := by
      simpa [dist_zero_right] using hδ_p hw_ne (by
        rw [dist_zero_right]; exact (by simpa [Complex.dist_eq] using hw_d : ‖w‖ < min δ 1).trans_le (min_le_left _ _))
    rw [dist_eq_norm, Function.comp_apply, hf_rad (Ψ w) (hsub_0 (hΨ_bij.mapsTo hwP))]
    calc r_end * ‖Ψ w‖ < r_end * (η / r_end) := mul_lt_mul_of_pos_left (hΨ_lt.trans_le (min_le_left _ _)) hr_end
      _ = η := mul_div_cancel₀ η hr_end.ne'
  -- Uniform radial covering bound: ‖Ψ w‖ ≤ ρ_in ⇒ ‖w‖ ≤ ρ_out < 1 (via maximum principle on v_n).
  have hrad_cov : ∀ ρ_in ∈ Ioo (0 : ℝ) r₀, ∃ ρ_out ∈ Ioo (0 : ℝ) 1,
      ∀ w ∈ punctured, ‖Ψ w‖ ≤ ρ_in → ‖w‖ ≤ ρ_out := by
    intro ρ_in hρ_in
    have hsph_sub : sphere (0 : P2) ρ_in ⊆ (annulusOpen 0 r₀ : Set P2) := fun x hx ↦
      p2_mem_annulusOpen.mpr ⟨by rw [mem_sphere, dist_zero_right] at hx; linarith [hρ_in.1],
        by rw [mem_sphere, dist_zero_right] at hx; linarith [hρ_in.2]⟩
    have hsph_ne : (sphere (0 : P2) ρ_in).Nonempty :=
      ⟨ρ_in • p2E0, by
        rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hρ_in.1.le,
          show ‖p2E0‖ = 1 by have : ‖p2E0‖ ^ 2 = 1 := by rw [p2_norm_sq_eq']; simp
                             nlinarith [norm_nonneg p2E0], mul_one]⟩
    obtain ⟨x_m, hxm_s, hxm_min⟩ := (isCompact_sphere (0 : P2) ρ_in).exists_isMinOn hsph_ne
      (hv_cd.continuousOn.mono hsph_sub)
    let m₀ : ℝ := v x_m
    have hm₀_pos : 0 < m₀ := (hv_props x_m (hsph_sub hxm_s)).2
    have hmin_sph : ∀ y ∈ sphere (0 : P2) ρ_in, m₀ ≤ v y := fun y hy ↦ hxm_min hy
    -- Find k_s with sphere 0 ρ_in ⊆ K k_s
    obtain ⟨k_s, hks_sub⟩ : ∃ k_s : ℕ, sphere (0 : P2) ρ_in ⊆ K k_s := by
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt (r₁ / ρ_in)
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt (r₁ / (r₀ - ρ_in))
      refine ⟨max k₁ k₂, fun x hx ↦ ?_⟩
      have hxn : ‖x‖ = ρ_in := by simpa [mem_sphere, dist_zero_right] using hx
      have h1 : r₁ / ((max k₁ k₂ : ℝ) + 2) ≤ ρ_in := by
        have hpos_d : (0 : ℝ) < (max k₁ k₂ : ℝ) + 2 := by positivity
        rw [div_le_iff₀ hpos_d]
        have hk1' : r₁ / ρ_in < (k₁ : ℝ) := hk₁
        have hle : (k₁ : ℝ) ≤ (max k₁ k₂ : ℝ) := by exact_mod_cast le_max_left k₁ k₂
        have : r₁ < (k₁ : ℝ) * ρ_in := (div_lt_iff₀ hρ_in.1).mp hk1'
        nlinarith [hρ_in.1]
      have h2 : ρ_in ≤ r₀ - r₁ / ((max k₁ k₂ : ℝ) + 4) := by
        have hpos_d : (0 : ℝ) < (max k₁ k₂ : ℝ) + 4 := by positivity
        have hpos_r : 0 < r₀ - ρ_in := sub_pos.mpr hρ_in.2
        have : r₁ / ((max k₁ k₂ : ℝ) + 4) ≤ r₀ - ρ_in := by
          rw [div_le_iff₀ hpos_d]
          have hle : (k₂ : ℝ) ≤ (max k₁ k₂ : ℝ) := by exact_mod_cast le_max_right k₁ k₂
          have : r₁ < (k₂ : ℝ) * (r₀ - ρ_in) := (div_lt_iff₀ hpos_r).mp hk₂
          nlinarith [hpos_r]
        linarith
      have h2' : ρ_in ≤ r₀ - r₁ / ((max k₁ k₂ : ℕ) + 4 : ℝ) := by simpa only [Nat.cast_max] using h2
      exact ⟨mem_closedBall_zero_iff.mpr (hxn.trans_le h2'),
        by simp [mem_ball, dist_zero_right, not_lt.mpr (h1.trans_eq hxn.symm)]⟩
    have hv_ge : ∀ x ∈ (annulusOpen 0 r₀ : Set P2), ‖x‖ ≤ ρ_in → m₀ ≤ v x := by
      intro x hx hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact hmin_sph x (by rwa [mem_sphere, dist_zero_right])
      · refine le_of_forall_pos_le_add fun η hη ↦ ?_
        have hpos_x : 0 < ‖x‖ := (p2_mem_annulusOpen.mp hx).1
        obtain ⟨k_x, hkx_sub⟩ : ∃ k_x : ℕ, x ∈ K k_x := by
          obtain ⟨k_x, r_x, hr_x, hcb⟩ := hmem_K_int x hx
          exact ⟨k_x, hcb (mem_closedBall_self hr_x.le)⟩
        have hev1 : ∀ᶠ n in atTop, ε_seq n < ‖x‖ :=
          hε_lim.eventually (gt_mem_nhds hpos_x)
        have hev2 : ∀ᶠ n in atTop, m₀ - η / 2 ≤ M_n n :=
          hM_top.eventually (Filter.eventually_ge_atTop (m₀ - η / 2))
        have hev3 : ∀ᶠ n in atTop, ∀ y ∈ K k_s, dist (v y) (v_n n y) < η / 2 :=
          (Metric.tendstoUniformlyOn_iff.mp (hconv k_s).1) (η / 2) (half_pos hη)
        have hev4 : ∀ᶠ n in atTop, dist (v x) (v_n n x) < η / 2 :=
          ((Metric.tendstoUniformlyOn_iff.mp (hconv k_x).1) (η / 2) (half_pos hη)).mono fun n hn ↦ hn x hkx_sub
        obtain ⟨n, hεx, hMn_ge, hvs_close, hvx_close⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
        have hεn_pos : 0 < ε_seq n := (hε_mem n).1
        have hεn_lt : ε_seq n < ρ_in := hεx.trans hlt
        have hu_le : (m₀ - η / 2) - v_n n x ≤ 0 := by
          have hx_W : x ∈ (annulusOpen (ε_seq n) ρ_in : Set P2) := p2_mem_annulusOpen.mpr ⟨hεx, hlt⟩
          have hρ_half : ρ_in < 1 / 2 := hρ_in.2
          have hK_ell_n : closedBall (0 : P2) ((r₀ + ρ_in) / 2) \ ball (0 : P2) (ε_seq n / 2) ⊆ U :=
            fun y hy ↦ ⟨by rw [mem_ball, dist_zero_right]
                           have hyn : ‖y‖ ≤ (r₀ + ρ_in) / 2 := mem_closedBall_zero_iff.mp hy.1
                           dsimp only [r₀] at hyn
                           linarith,
              fun h0 ↦ by
                have : ε_seq n / 2 ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball, dist_zero_right] using hy.2)
                rw [h0, norm_zero] at this; linarith⟩
          obtain ⟨lam_n, Lam_n, hell_cl_n⟩ := exists_uniformlyEllipticOn_hodgeMatrix_of_isCompact
            hU_open hf_smooth hf_imm
            ((isCompact_closedBall (0 : P2) ((r₀ + ρ_in) / 2)).diff isOpen_ball) hK_ell_n
          have hV_sub_U : (annulusOpen (ε_seq n / 2) ((r₀ + ρ_in) / 2) : Set P2) ⊆ U := fun y hy ↦
            hK_ell_n ⟨mem_closedBall_zero_iff.mpr (p2_mem_annulusOpen.mp hy).2.le,
              by simp [mem_ball, dist_zero_right, not_lt.mpr (p2_mem_annulusOpen.mp hy).1.le]⟩
          have hell_Vn : UniformlyEllipticOn (annulusOpen (ε_seq n / 2) ((r₀ + ρ_in) / 2) : Set P2) a lam_n Lam_n :=
            hell_cl_n.mono_set fun y hy ↦ ⟨mem_closedBall_zero_iff.mpr (p2_mem_annulusOpen.mp hy).2.le,
              by simp [mem_ball, dist_zero_right, not_lt.mpr (p2_mem_annulusOpen.mp hy).1.le]⟩
          have hhalf_lt : ε_seq n / 2 < ε_seq n := by linarith
          have hρ_lt_mid : ρ_in < (r₀ + ρ_in) / 2 := by dsimp only [r₀]; linarith
          refine divGrad_le_zero_of_frontier_le_zero hεn_pos hεn_lt (annulusOpen _ _).isOpen
            (fun y hy ↦ p2_mem_annulusOpen.mpr
              ⟨lt_of_lt_of_le hhalf_lt (not_lt.mp (by simpa [mem_ball, dist_zero_right] using hy.2)),
               (mem_closedBall_zero_iff.mp hy.1).trans_lt hρ_lt_mid⟩)
            hell_Vn
            (fun y _ ↦ hodgeMatrix_isSymm f y)
            (fun i j ↦ (((contDiffOn_pb_and_hodgeMatrix hU_open hf_smooth hf_imm).2.2.2.2.2 i j).mono
              hV_sub_U).of_le (by simp))
            ((contDiffOn_const.sub ((hvn_props n).1.mono fun y hy ↦
              p2_mem_annulusOpen.mpr ⟨(p2_mem_annulusOpen.mp hy).1,
                (p2_mem_annulusOpen.mp hy).2.trans hρ_in.2⟩)).of_le (by simp))
            (fun y hy ↦ by
              have hy_n : y ∈ (annulusOpen (ε_seq n) r₀ : Set P2) :=
                p2_mem_annulusOpen.mpr ⟨(p2_mem_annulusOpen.mp hy).1, (p2_mem_annulusOpen.mp hy).2.trans hρ_in.2⟩
              have hcomp (k : Fin 2) : (fun z ↦ (a z *ᵥ (∇ (fun t ↦ (m₀ - η / 2) - v_n n t) z).ofLp) k) =ᶠ[𝓝 y]
                  fun z ↦ -((a z *ᵥ (∇ (v_n n) z).ofLp) k) := by
                filter_upwards [(annulusOpen (ε_seq n) r₀).isOpen.mem_nhds hy_n] with z _
                have hgr : ∇ (fun t ↦ (m₀ - η / 2) - v_n n t) z = -∇ (v_n n) z := by
                  ext i; fin_cases i
                  · change (∇ (fun t ↦ (m₀ - η / 2) - v_n n t) z).ofLp 0 = (-∇ (v_n n) z).ofLp 0
                    rw [p2_gradient_apply_0', WithLp.ofLp_neg, Pi.neg_apply, p2_gradient_apply_0',
                      fderiv_const_sub]; simp
                  · change (∇ (fun t ↦ (m₀ - η / 2) - v_n n t) z).ofLp 1 = (-∇ (v_n n) z).ofLp 1
                    rw [p2_gradient_apply_1', WithLp.ofLp_neg, Pi.neg_apply, p2_gradient_apply_1',
                      fderiv_const_sub]; simp
                rw [hgr]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
              rw [varDivGrad, (hcomp 0).fderiv_eq, (hcomp 1).fderiv_eq, fderiv_fun_neg, fderiv_fun_neg]
              have hv0 := (hvn_props n).2.1 y hy_n
              rw [varDivGrad] at hv0
              change -(fderiv ℝ (fun z ↦ (a z *ᵥ (∇ (v_n n) z).ofLp) 0) y p2E0) +
                  -(fderiv ℝ (fun z ↦ (a z *ᵥ (∇ (v_n n) z).ofLp) 1) y p2E1) = 0
              linarith)
            (fun y hy ↦ by
              rcases p2_frontier_annulusOpen_subset hy with hin | hout
              · exact ⟨(m₀ - η / 2) - M_n n, by linarith,
                  (tendsto_const_nhds.sub ((hvn_props n).2.2.2.1 y hin)).mono_left
                    (nhdsWithin_mono y fun z hz ↦ p2_mem_annulusOpen.mpr
                      ⟨(p2_mem_annulusOpen.mp hz).1, (p2_mem_annulusOpen.mp hz).2.trans hρ_in.2⟩)⟩
              · have hy_n : y ∈ (annulusOpen (ε_seq n) r₀ : Set P2) :=
                  p2_mem_annulusOpen.mpr ⟨by rw [mem_sphere, dist_zero_right] at hout; linarith,
                    by rw [mem_sphere, dist_zero_right] at hout; linarith [hρ_in.2]⟩
                have hbd_y : (m₀ - η / 2) - v_n n y ≤ 0 := by
                  have h1 := hvs_close y (hks_sub hout)
                  have h2 := hmin_sph y hout
                  rw [Real.dist_eq] at h1
                  linarith [(abs_lt.mp h1).2]
                exact ⟨(m₀ - η / 2) - v_n n y, hbd_y,
                  (tendsto_const_nhds.sub
                    (((hvn_props n).1.continuousOn.continuousAt
                      ((annulusOpen (ε_seq n) r₀).isOpen.mem_nhds hy_n)).tendsto)).mono_left nhdsWithin_le_nhds⟩)
            x hx_W
        rw [Real.dist_eq] at hvx_close
        linarith [(abs_lt.mp hvx_close).1]
    refine ⟨Real.exp (-m₀), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩, fun w hw hle ↦ ?_⟩
    rw [hnorm_Ψ w hw]
    exact Real.exp_le_exp.mpr (neg_le_neg (hv_ge (Ψ w) (hΨ_bij.mapsTo hw) hle))
  exact ⟨v, Ψ, hv_cd, fun x hx ↦ (hv_props x hx).2, hΨ_sm, hΨ_bij, hΨ_bij_fd, hnorm_Ψ,
    hF_sm, hF_conf_imm, hF_en, hF_lim_c, hΨ_lim, hrad_cov⟩

end Uniformization


/-! ## Section 6: Global conformal punctured-disc ends on the shrinker atlas -/

section ConformalEnds

private lemma chartTransition_contDiffAt_of_mem_maximalAtlas
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold IC ∞ X]
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (h₁ : e₁ ∈ IsManifold.maximalAtlas IC ∞ X) (h₂ : e₂ ∈ IsManifold.maximalAtlas IC ∞ X)
    {w : ℂ} (hw : w ∈ e₁.target) (hw₂ : e₁.symm w ∈ e₂.source) :
    ContDiffAt ℝ ∞ (e₂ ∘ e₁.symm) w := by
  have h1' : ContMDiffAt IC IC ∞ e₁.symm w :=
    contMDiffAt_symm_of_mem_maximalAtlas h₁ hw
  have h2' : ContMDiffAt IC IC ∞ e₂ (e₁.symm w) :=
    contMDiffAt_of_mem_maximalAtlas h₂ hw₂
  exact (h2'.comp w h1').contDiffAt

private lemma atlas_chartAt_complex_symm_immersion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) (y : A.manifold) :
    letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
    ∀ w ∈ (chartAt ℂ y).target,
      ∃ hw : complexToPlaneCLE w ∈ A.V (A.chosenIdx y),
        (chartAt ℂ y).symm w = A.ιMap (A.chosenIdx y) ⟨complexToPlaneCLE w, hw⟩ ∧
        A.immersion ((chartAt ℂ y).symm w) = A.G (A.chosenIdx y) (complexToPlaneCLE w) := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  intro w hw
  have hwV : complexToPlaneCLE w ∈ A.V (A.chosenIdx y) := by
    have h1 : complexToPlaneCLE w ∈ (A.sheetChart (A.chosenIdx y)).target := hw.2
    rwa [A.sheetChart_target] at h1
  refine ⟨hwV, ?_, ?_⟩
  · exact A.sheetChart_symm_apply (A.chosenIdx y) (complexToPlaneCLE w) hwV
  · change A.immersion ((A.sheetChart (A.chosenIdx y)).symm (complexToPlaneCLE w)) = _
    rw [A.sheetChart_symm_apply (A.chosenIdx y) (complexToPlaneCLE w) hwV]; rfl

/-- For a smooth real-valued `C^∞` map `F : ℂ → E` parametrizing a conformal punctured-disc end
of `A.manifold`, `F` satisfies the denominator-free conformal self-shrinker eq. (5) on `𝔻*`. -/
private lemma conformal_eq5_of_isothermal_atlas
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E)
    {ι : Type*} {φ : ι → 𝔻* → A.manifold} {i : ι}
    (hφ_emb : IsOpenEmbedding (φ i))
    (hφ_atlas :
      letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
      PunctureFilling.puncturedDiscChart hφ_emb ∈ IsManifold.maximalAtlas IC ∞ A.manifold)
    {F : ℂ → E}
    (hF_eq : ∀ z : 𝔻*, F z.1 = A.immersion (φ i z))
    (hF_sm : ContDiffOn ℝ ∞ F (ball (0 : ℂ) 1 \ {0}))
    (hF_conf : ∀ w ∈ ball (0 : ℂ) 1 \ {0},
      ‖fderiv ℝ F w 1‖ = ‖fderiv ℝ F w Complex.I‖ ∧
      ⟪fderiv ℝ F w 1, fderiv ℝ F w Complex.I⟫_ℝ = 0 ∧
      Injective (fderiv ℝ F w)) :
    ∀ w ∈ ball (0 : ℂ) 1 \ {0},
      Δ F w + (1 / 2 : ℝ) •
        (‖fderiv ℝ F w 1‖ ^ 2 • F w -
          ⟪F w, fderiv ℝ F w 1⟫_ℝ • fderiv ℝ F w 1 -
          ⟪F w, fderiv ℝ F w Complex.I⟫_ℝ • fderiv ℝ F w Complex.I) = 0 := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have _ : IsManifold IC ∞ A.manifold := atlasIsManifoldComplex A
  have hP_open : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  intro w hw
  classical
  let y : A.manifold := φ i ⟨w, hw⟩
  let j : A.ι := A.chosenIdx y
  let cj := chartAt ℂ y
  have hcj_max : cj ∈ IsManifold.maximalAtlas IC ∞ A.manifold :=
    IsManifold.chart_mem_maximalAtlas y
  let zP : Plane := complexToPlaneCLE w
  let ψ : Plane → A.manifold := fun p ↦
    if hp : complexToPlaneCLE.symm p ∈ ball (0 : ℂ) 1 \ {0}
    then φ i ⟨complexToPlaneCLE.symm p, hp⟩ else y
  let V₀ : Set Plane := complexToPlaneCLE '' (ball (0 : ℂ) 1 \ {0})
  have hV₀_open : IsOpen V₀ := complexToPlaneCLE.toHomeomorph.isOpenMap _ hP_open
  have hzP_mem : zP ∈ V₀ := ⟨w, hw, rfl⟩
  let e_φ := PunctureFilling.puncturedDiscChart hφ_emb
  have he_φ_t : w ∈ e_φ.target := by
    change w ∈ (PunctureFilling.puncturedDiscChart hφ_emb).target
    rw [PunctureFilling.puncturedDiscChart_target]; exact hw
  have hsymm_eq : ∀ᶠ ζ in 𝓝 w, e_φ.symm ζ = ψ (complexToPlaneCLE ζ) := by
    filter_upwards [hP_open.mem_nhds hw] with ζ hζ
    have h1 : complexToPlaneCLE.symm (complexToPlaneCLE ζ) = ζ :=
      complexToPlaneCLE.symm_apply_apply ζ
    change e_φ.symm ζ = if hp : complexToPlaneCLE.symm (complexToPlaneCLE ζ) ∈ ball (0 : ℂ) 1 \ {0}
      then φ i ⟨complexToPlaneCLE.symm (complexToPlaneCLE ζ), hp⟩ else y
    rw [dite_eq_left (by rwa [h1])]
    exact (PunctureFilling.puncturedDiscChart_symm_apply hφ_emb ⟨ζ, hζ⟩).trans (by congr 2)
  have hy_cj : e_φ.symm w ∈ cj.source := by
    rw [PunctureFilling.puncturedDiscChart_symm_apply hφ_emb ⟨w, hw⟩]
    exact mem_chart_source ℂ y
  have hopen_tr : IsOpen (e_φ.target ∩ e_φ.symm ⁻¹' cj.source) :=
    e_φ.continuousOn_invFun.isOpen_inter_preimage e_φ.open_target cj.open_source
  have htr_sm : ContDiffAt ℝ ∞ (cj ∘ e_φ.symm) w :=
    chartTransition_contDiffAt_of_mem_maximalAtlas hφ_atlas hcj_max he_φ_t hy_cj
  have hinv_sm : ContDiffAt ℝ ∞ (e_φ ∘ cj.symm) ((cj ∘ e_φ.symm) w) :=
    chartTransition_contDiffAt_of_mem_maximalAtlas hcj_max hφ_atlas
      (cj.map_source hy_cj) (by
        change cj.symm (cj (e_φ.symm w)) ∈ e_φ.source
        rw [cj.left_inv hy_cj]; exact e_φ.map_target he_φ_t)
  have htr_inj : Injective (fderiv ℝ (cj ∘ e_φ.symm) w) := by
    have hcomp := ((hinv_sm.differentiableAt (by simp)).hasFDerivAt.comp w
      (htr_sm.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen_tr.mem_nhds ⟨he_φ_t, hy_cj⟩) fun ζ hζ ↦ by
        show ζ = e_φ (cj.symm (cj (e_φ.symm ζ)))
        rw [cj.left_inv hζ.2, e_φ.right_inv hζ.1])
    have hlin := hcomp.unique (hasFDerivAt_id w)
    exact fun u₁ u₂ hu ↦ by
      calc u₁ = fderiv ℝ (e_φ ∘ cj.symm) _ (fderiv ℝ (cj ∘ e_φ.symm) w u₁) := (DFunLike.congr_fun hlin u₁).symm
        _ = fderiv ℝ (e_φ ∘ cj.symm) _ (fderiv ℝ (cj ∘ e_φ.symm) w u₂) := by rw [hu]
        _ = u₂ := DFunLike.congr_fun hlin u₂
  let φ_loc : Plane → Plane := fun p ↦ complexToPlaneCLE (cj (ψ p))
  have hct_zP : Tendsto (complexToPlaneCLE.symm : Plane → ℂ) (𝓝 zP) (𝓝 w) := by
    have h0 : Tendsto (complexToPlaneCLE.symm : Plane → ℂ) (𝓝 zP) (𝓝 (complexToPlaneCLE.symm zP)) :=
      complexToPlaneCLE.symm.continuous.continuousAt.tendsto
    rwa [show complexToPlaneCLE.symm zP = w from complexToPlaneCLE.symm_apply_apply w] at h0
  have hφ_ev : φ_loc =ᶠ[𝓝 zP]
      complexToPlaneCLE ∘ (cj ∘ e_φ.symm) ∘ complexToPlaneCLE.symm := by
    filter_upwards [hct_zP.eventually hsymm_eq] with p hp
    change complexToPlaneCLE (cj (ψ p)) = complexToPlaneCLE (cj (e_φ.symm (complexToPlaneCLE.symm p)))
    rw [hp, complexToPlaneCLE.apply_symm_apply]
  have hφ_cd : ContDiffAt ℝ 2 φ_loc zP := by
    have h0 : ContDiffAt ℝ ∞ (cj ∘ e_φ.symm) (complexToPlaneCLE.symm zP) := by
      simpa [zP, complexToPlaneCLE.symm_apply_apply] using htr_sm
    exact ((complexToPlaneCLE.toContinuousLinearMap.contDiff.contDiffAt.comp _
      (h0.comp zP complexToPlaneCLE.symm.toContinuousLinearMap.contDiff.contDiffAt)).congr_of_eventuallyEq hφ_ev).of_le (by simp)
  have hφ_inj : Injective (fderiv ℝ φ_loc zP) := by
    have h0 : DifferentiableAt ℝ (cj ∘ e_φ.symm) (complexToPlaneCLE.symm zP) := by
      simpa [zP, complexToPlaneCLE.symm_apply_apply] using htr_sm.differentiableAt (by simp)
    have hfd := (complexToPlaneCLE.toContinuousLinearMap.hasFDerivAt.comp zP
      (h0.hasFDerivAt.comp zP complexToPlaneCLE.symm.toContinuousLinearMap.hasFDerivAt)).fderiv
    rw [hφ_ev.fderiv_eq,
      show fderiv ℝ (complexToPlaneCLE ∘ (cj ∘ e_φ.symm) ∘ complexToPlaneCLE.symm) zP = _ from hfd]
    have heq_f : fderiv ℝ (cj ∘ e_φ.symm) (complexToPlaneCLE.symm zP) = fderiv ℝ (cj ∘ e_φ.symm) w := by
      rw [show complexToPlaneCLE.symm zP = w from complexToPlaneCLE.symm_apply_apply w]
    exact complexToPlaneCLE.injective.comp
      ((heq_f ▸ htr_inj).comp complexToPlaneCLE.symm.injective)
  have hψ_ev : ∀ᶠ p in 𝓝 zP, ∃ hp : φ_loc p ∈ A.V j, ψ p = A.ιMap j ⟨φ_loc p, hp⟩ := by
    filter_upwards [hct_zP.eventually (hopen_tr.mem_nhds ⟨he_φ_t, hy_cj⟩), hct_zP.eventually hsymm_eq] with p hp hps
    have hψ_eq_e : ψ p = e_φ.symm (complexToPlaneCLE.symm p) := by
      rw [hps, complexToPlaneCLE.apply_symm_apply]
    have hψ_src : ψ p ∈ cj.source := hψ_eq_e ▸ hp.2
    obtain ⟨hwV, hsymm_ι, _⟩ := atlas_chartAt_complex_symm_immersion A y (cj (ψ p)) (cj.map_source hψ_src)
    refine ⟨hwV, ?_⟩
    exact (cj.left_inv hψ_src).symm.trans hsymm_ι
  let fP : Plane → E := A.immersion ∘ ψ
  have hfP_eq : ∀ p ∈ V₀, fP p = F (complexToPlaneCLE.symm p) := fun p ⟨ζ, hζ, hζp⟩ ↦ by
    have h1 : complexToPlaneCLE.symm p = ζ := by rw [← hζp, complexToPlaneCLE.symm_apply_apply]
    change A.immersion (if hp : complexToPlaneCLE.symm p ∈ ball (0 : ℂ) 1 \ {0}
      then φ i ⟨complexToPlaneCLE.symm p, hp⟩ else y) = F (complexToPlaneCLE.symm p)
    rw [dite_eq_left (by rwa [h1]), ← hF_eq]
  have hfd_fP_ev : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0},
      fderiv ℝ fP (complexToPlaneCLE ζ) =
        (fderiv ℝ F ζ).comp complexToPlaneCLE.symm.toContinuousLinearMap := fun ζ hζ ↦ by
    have hev : fP =ᶠ[𝓝 (complexToPlaneCLE ζ)] (F ∘ complexToPlaneCLE.symm) :=
      Filter.eventually_of_mem (hV₀_open.mem_nhds ⟨ζ, hζ, rfl⟩) fun p hp ↦ hfP_eq p hp
    have hd : HasFDerivAt F (fderiv ℝ F (complexToPlaneCLE.symm (complexToPlaneCLE ζ)))
        (complexToPlaneCLE.symm (complexToPlaneCLE ζ)) := by
      rw [complexToPlaneCLE.symm_apply_apply]
      exact ((hF_sm.contDiffAt (hP_open.mem_nhds hζ)).differentiableAt (by simp)).hasFDerivAt
    have h0 := (hd.comp (complexToPlaneCLE ζ) complexToPlaneCLE.symm.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [hev.fderiv_eq, h0, complexToPlaneCLE.symm_apply_apply]
  have hpos_all : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, 0 < ‖fderiv ℝ F ζ 1‖ := fun ζ hζ ↦
    norm_pos_iff.mpr fun h0 ↦ one_ne_zero ((hF_conf ζ hζ).2.2 (by simpa using h0))
  have hcpl_1 : complexToPlaneCLE.symm (1, 0) = (1 : ℂ) := by
    apply complexToPlaneCLE.injective; simp [complexToPlaneCLE]
  have hcpl_I : complexToPlaneCLE.symm (0, 1) = Complex.I := by
    apply complexToPlaneCLE.injective; simp [complexToPlaneCLE]
  have hres := isConformalParamAt_of_isothermal_immersion A hV₀_open hzP_mem hφ_cd hφ_inj hψ_ev
    (fun p hp ↦ by
      obtain ⟨ζ, hζ, rfl⟩ := hp; rw [hfd_fP_ev ζ hζ]
      change ‖fderiv ℝ F ζ (complexToPlaneCLE.symm (1, 0))‖ = ‖fderiv ℝ F ζ (complexToPlaneCLE.symm (0, 1))‖
      rw [hcpl_1, hcpl_I]; exact (hF_conf ζ hζ).1)
    (fun p hp ↦ by
      obtain ⟨ζ, hζ, rfl⟩ := hp; rw [hfd_fP_ev ζ hζ]
      change 0 < ‖fderiv ℝ F ζ (complexToPlaneCLE.symm (1, 0))‖
      rw [hcpl_1]; exact hpos_all ζ hζ)
    (fun p hp ↦ by
      obtain ⟨ζ, hζ, rfl⟩ := hp; rw [hfd_fP_ev ζ hζ]
      change ⟪fderiv ℝ F ζ (complexToPlaneCLE.symm (1, 0)), fderiv ℝ F ζ (complexToPlaneCLE.symm (0, 1))⟫_ℝ = 0
      rw [hcpl_1, hcpl_I]; exact (hF_conf ζ hζ).2.1)
  have hD_F : DifferentiableAt ℝ (fderiv ℝ F) w :=
    ((hF_sm.contDiffAt (hP_open.mem_nhds hw)).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by norm_num)
  have hlap_eq : Δ F w =
      fderiv ℝ (fun p ↦ fderiv ℝ fP p (1, 0)) zP (1, 0) +
      fderiv ℝ (fun p ↦ fderiv ℝ fP p (0, 1)) zP (0, 1) := by
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hD_F]
    have h1_ev : (fun p : Plane ↦ fderiv ℝ fP p (1, 0)) =ᶠ[𝓝 zP]
        fun p ↦ fderiv ℝ F (complexToPlaneCLE.symm p) 1 := by
      filter_upwards [hV₀_open.mem_nhds hzP_mem] with p ⟨ζ, hζ, hζp⟩
      rw [← hζp, hfd_fP_ev ζ hζ]
      change fderiv ℝ F ζ (complexToPlaneCLE.symm (1, 0)) = fderiv ℝ F (complexToPlaneCLE.symm (complexToPlaneCLE ζ)) 1
      rw [hcpl_1, complexToPlaneCLE.symm_apply_apply]
    have h2_ev : (fun p : Plane ↦ fderiv ℝ fP p (0, 1)) =ᶠ[𝓝 zP]
        fun p ↦ fderiv ℝ F (complexToPlaneCLE.symm p) Complex.I := by
      filter_upwards [hV₀_open.mem_nhds hzP_mem] with p ⟨ζ, hζ, hζp⟩
      rw [← hζp, hfd_fP_ev ζ hζ]
      change fderiv ℝ F ζ (complexToPlaneCLE.symm (0, 1)) = fderiv ℝ F (complexToPlaneCLE.symm (complexToPlaneCLE ζ)) Complex.I
      rw [hcpl_I, complexToPlaneCLE.symm_apply_apply]
    have hd1 : DifferentiableAt ℝ (fun ζ : ℂ ↦ fderiv ℝ F ζ 1) w :=
      (ContinuousLinearMap.apply ℝ E (1 : ℂ)).differentiableAt.comp w hD_F
    have hd2 : DifferentiableAt ℝ (fun ζ : ℂ ↦ fderiv ℝ F ζ Complex.I) w :=
      (ContinuousLinearMap.apply ℝ E Complex.I).differentiableAt.comp w hD_F
    have hc1 : fderiv ℝ (fun p : Plane ↦ fderiv ℝ F (complexToPlaneCLE.symm p) 1) zP (1, 0) =
        fderiv ℝ (fun ζ : ℂ ↦ fderiv ℝ F ζ 1) w 1 := by
      have h0 := (show HasFDerivAt (fun ζ : ℂ ↦ fderiv ℝ F ζ 1)
          (fderiv ℝ (fun ζ : ℂ ↦ fderiv ℝ F ζ 1) w) (complexToPlaneCLE.symm zP) by
        rw [show complexToPlaneCLE.symm zP = w from complexToPlaneCLE.symm_apply_apply w]
        exact hd1.hasFDerivAt).comp
        zP complexToPlaneCLE.symm.toContinuousLinearMap.hasFDerivAt
      rw [show fderiv ℝ (fun p : Plane ↦ fderiv ℝ F (complexToPlaneCLE.symm p) 1) zP = _ from h0.fderiv]
      change fderiv ℝ (fun ζ : ℂ ↦ fderiv ℝ F ζ 1) w (complexToPlaneCLE.symm (1, 0)) = _
      rw [hcpl_1]
    have hc2 : fderiv ℝ (fun p : Plane ↦ fderiv ℝ F (complexToPlaneCLE.symm p) Complex.I) zP (0, 1) =
        fderiv ℝ (fun ζ : ℂ ↦ fderiv ℝ F ζ Complex.I) w Complex.I := by
      have h0 := (show HasFDerivAt (fun ζ : ℂ ↦ fderiv ℝ F ζ Complex.I)
          (fderiv ℝ (fun ζ : ℂ ↦ fderiv ℝ F ζ Complex.I) w) (complexToPlaneCLE.symm zP) by
        rw [show complexToPlaneCLE.symm zP = w from complexToPlaneCLE.symm_apply_apply w]
        exact hd2.hasFDerivAt).comp
        zP complexToPlaneCLE.symm.toContinuousLinearMap.hasFDerivAt
      rw [show fderiv ℝ (fun p : Plane ↦ fderiv ℝ F (complexToPlaneCLE.symm p) Complex.I) zP = _ from h0.fderiv]
      change fderiv ℝ (fun ζ : ℂ ↦ fderiv ℝ F ζ Complex.I) w (complexToPlaneCLE.symm (0, 1)) = _
      rw [hcpl_I]
    rw [h1_ev.fderiv_eq, h2_ev.fderiv_eq, hc1, hc2]
  have hpde := hres.2
  have hd1_eq : fderiv ℝ fP zP (1, 0) = fderiv ℝ F w 1 := by
    rw [hfd_fP_ev w hw]
    change fderiv ℝ F w (complexToPlaneCLE.symm (1, 0)) = _; rw [hcpl_1]
  have hd2_eq : fderiv ℝ fP zP (0, 1) = fderiv ℝ F w Complex.I := by
    rw [hfd_fP_ev w hw]
    change fderiv ℝ F w (complexToPlaneCLE.symm (0, 1)) = _; rw [hcpl_I]
  have hnorm_eq : ‖fderiv ℝ fP zP (1, 0)‖ = ‖fderiv ℝ F w 1‖ := by rw [hd1_eq]
  have hpos_w := hpos_all w hw
  have hcancel : ‖fderiv ℝ F w 1‖ ^ 2 * (‖fderiv ℝ fP zP (1, 0)‖ ^ 2)⁻¹ = 1 := by
    rw [hnorm_eq, mul_inv_cancel₀ (sq_pos_of_pos hpos_w).ne']
  change (‖fderiv ℝ fP zP (1, 0)‖ ^ 2)⁻¹ •
      (fderiv ℝ (fun p ↦ fderiv ℝ fP p (1, 0)) zP (1, 0) +
       fderiv ℝ (fun p ↦ fderiv ℝ fP p (0, 1)) zP (0, 1)) +
      (1 / 2 : ℝ) • chartNormalPosition fP frame 0 zP = 0 at hpde
  have hsc : ‖fderiv ℝ F w 1‖ ^ 2 •
      ((‖fderiv ℝ fP zP (1, 0)‖ ^ 2)⁻¹ •
        (fderiv ℝ (fun p ↦ fderiv ℝ fP p (1, 0)) zP (1, 0) +
         fderiv ℝ (fun p ↦ fderiv ℝ fP p (0, 1)) zP (0, 1)) +
       (1 / 2 : ℝ) • chartNormalPosition fP frame 0 zP) = 0 := by rw [hpde, smul_zero]
  simp only [smul_add, smul_smul, hcancel, one_smul] at hsc
  rw [← hlap_eq] at hsc
  have hperp_eq : ‖fderiv ℝ F w 1‖ ^ 2 • chartNormalPosition fP frame 0 zP =
      ‖fderiv ℝ F w 1‖ ^ 2 • F w -
        ⟪F w, fderiv ℝ F w 1⟫_ℝ • fderiv ℝ F w 1 -
        ⟪F w, fderiv ℝ F w Complex.I⟫_ℝ • fderiv ℝ F w Complex.I := by
    let d₁ := fderiv ℝ F w 1
    let d₂ := fderiv ℝ F w Complex.I
    let s := ‖d₁‖
    have hs2_ne : s ^ 2 ≠ 0 := (sq_pos_of_pos hpos_w).ne'
    have hsub_eq : Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ fP zP (frame i)) =
        Submodule.span ℝ {d₁, d₂} := by
      congr 1; ext v; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i
        · left; exact hd1_eq
        · right; exact hd2_eq
      · rintro (rfl | rfl)
        · exact ⟨0, hd1_eq⟩
        · exact ⟨1, hd2_eq⟩
    let v_tan : E := (⟪F w, d₁⟫_ℝ / s ^ 2) • d₁ + (⟪F w, d₂⟫_ℝ / s ^ 2) • d₂
    have htan_mem : v_tan ∈ Submodule.span ℝ {d₁, d₂} :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have horth_mem : F w - v_tan ∈ (Submodule.span ℝ {d₁, d₂})ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hu
      rintro a (rfl | rfl)
      · rw [inner_sub_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, (hF_conf w hw).2.1,
          mul_zero, add_zero, real_inner_comm d₁ (F w), div_mul_cancel₀ _ hs2_ne, sub_self]
      · rw [inner_sub_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_comm d₁ d₂, (hF_conf w hw).2.1,
          mul_zero, zero_add, real_inner_self_eq_norm_sq, ← (hF_conf w hw).1,
          real_inner_comm d₂ (F w), div_mul_cancel₀ _ hs2_ne, sub_self]
    have hproj : (Submodule.span ℝ {d₁, d₂})ᗮ.starProjection (F w) = F w - v_tan := by
      have hsum : F w = (F w - v_tan) + v_tan := by abel
      conv_lhs => rw [hsum]
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr horth_mem,
        Submodule.starProjection_orthogonal_apply_eq_zero htan_mem, add_zero]
    have hpos_eq : fP zP - 0 = F w := by
      rw [sub_zero, hfP_eq zP hzP_mem, show complexToPlaneCLE.symm zP = w from
        complexToPlaneCLE.symm_apply_apply w]
    change s ^ 2 • (Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ fP zP (frame i)))ᗮ.starProjection (fP zP - 0) = _
    rw [hsub_eq, hpos_eq, hproj]
    dsimp only [v_tan]
    rw [smul_sub, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ hs2_ne, mul_div_cancel₀ _ hs2_ne]
    abel
  rw [mul_comm, ← smul_smul, hperp_eq] at hsc
  exact hsc

/-- **Global conformal punctured-disc ends on the shrinker atlas** (Ilmanen 1995, Theorem 1). -/
public theorem exists_conformal_punctured_disc_ends.{uM, uE}
    {M : Type uM} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {m_bu : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ_tan : A_tan → SurfacePlane E}
    {P_tan : ℝ → E → SurfacePlane E} {d C : ℝ} {B_fn : ℝ → ℝ}
    {Q : Set E} {ε : ℝ}
    (h : HasIntegralGaussianBlowup m_bu y_bu T ν W A_tan θ τ_tan P_tan d)
    (hsel : HasGaussianBlowupSelection F μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    ∃ (ι : Type uE) (φ : ι → 𝔻* → D.atlas.manifold) (c : ι → E)
      (hφ_emb : ∀ i, IsOpenEmbedding (φ i)),
      Countable ι ∧
      Pairwise (fun i j ↦ Disjoint (range (φ i)) (range (φ j))) ∧
      (∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold) ∧
      (∀ i, c i ∈ Q) ∧
      (Q ⊆ range c) ∧
      (∀ q ∈ Q, {i : ι | c i = q}.Finite) ∧
      (∀ i, ∃ F_i : ℂ → E,
        (∀ z : 𝔻*, F_i z.1 = D.atlas.immersion (φ i z)) ∧
        F_i 0 = c i ∧
        ContinuousOn F_i (Metric.ball (0 : ℂ) 1) ∧
        ContDiffOn ℝ ∞ F_i (Metric.ball (0 : ℂ) 1 \ {0}) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
          ‖fderiv ℝ F_i z 1‖ = ‖fderiv ℝ F_i z Complex.I‖ ∧
          ⟪fderiv ℝ F_i z 1, fderiv ℝ F_i z Complex.I⟫_ℝ = 0 ∧
          Injective (fderiv ℝ F_i z) ∧
          Δ F_i z + (1 / 2 : ℝ) •
            (‖fderiv ℝ F_i z 1‖ ^ 2 • F_i z -
              ⟪F_i z, fderiv ℝ F_i z 1⟫_ℝ • fderiv ℝ F_i z 1 -
              ⟪F_i z, fderiv ℝ F_i z Complex.I⟫_ℝ • fderiv ℝ F_i z Complex.I) = 0) ∧
        IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ F_i z‖ ^ 2) (Metric.ball (0 : ℂ) (3 / 4)) ∧
        Tendsto (D.atlas.immersion ∘ φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 (c i))) ∧
      (∀ q ∈ Q, ∃ r_q : ℝ, 0 < r_q ∧ ∃ ρ : ι → ℝ,
        (∀ i, c i = q → 0 < ρ i ∧ ρ i < 1) ∧
        ∀ y : D.atlas.manifold, D.atlas.immersion y ∈ Metric.ball q r_q \ {q} →
          ∃ i : ι, c i = q ∧ ∃ w : 𝔻*, ‖(w : ℂ)‖ ≤ ρ i ∧ φ i w = y) ∧
      (∀ t < 0, (ν t).support = (Real.sqrt (-t) • ·) '' (ν (-1)).support) := by
  let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
  have _ : IsManifold IC ∞ D.atlas.manifold := atlasIsManifoldComplex D.atlas
  let _ : W.Regular := h.2.1
  let _ : IsFiniteMeasureOnCompacts W := inferInstance
  obtain ⟨ι, φ_rad, c, r_end, hφ_rad_emb, hr_pos, hrad, hc_mem, hc_surj, hc_fin,
    hφ_rad_atlas, hT2_rad, _, _, hθ_rad_cont, hθ_rad_range, hθ_rad_preQ,
    _, _, hθ_rad_cpt, hfib_mult, hscale_rad, _, _⟩ :=
    unconditional_theorem1_punctureFilling h hsel hQ D
  let X_rad := PunctureFilling φ_rad
  let _ : ChartedSpace ℂ X_rad := PunctureFilling.chartedSpace hφ_rad_emb
  let _ : T2Space X_rad := hT2_rad
  let θ_rad : X_rad → E := PunctureFilling.extend D.atlas.immersion c
  -- Countability of ι from discreteness of Q in finite-dimensional E and finite fibers over Q.
  have hQ_disc : IsDiscrete Q := hQ.2.2.2.2.1
  have hQ_count : Q.Countable := by
    have : DiscreteTopology ↥Q := isDiscrete_iff_discreteTopology.mp hQ_disc
    exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)
  have hCount : Countable ι := by
    have hcov : (univ : Set ι) = ⋃ q ∈ Q, {i : ι | c i = q} := by
      ext i; simp only [mem_univ, true_iff, mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨c i, hc_mem i, rfl⟩
    exact Set.countable_univ_iff.mp (hcov ▸ hQ_count.biUnion fun q hq ↦ (hc_fin q hq).countable)
  -- Negative-time support scaling
  have hscale : ∀ t < 0, (ν t).support = (Real.sqrt (-t) • ·) '' (ν (-1)).support := by
    intro t ht
    rw [hscale_rad t ht, ← hθ_rad_range]
    exact Set.range_comp (fun x : E ↦ Real.sqrt (-t) • x) θ_rad
  -- Pairwise-disjoint isolating radii δ_q > 0 for Q
  have hδQ_ex : ∀ q : E, q ∈ Q → ∃ δ > 0, ∀ q' ∈ Q, q' ≠ q → 2 * δ ≤ dist q q' := by
    intro q hq
    obtain ⟨U, hU, hUq⟩ := (isDiscrete_iff_forall_mem_exists_isOpen.mp hQ_disc) q hq
    rw [Set.inter_comm] at hUq
    have hqU : q ∈ U := by
      have : q ∈ Q ∩ U := by rw [hUq]; exact mem_singleton q
      exact this.2
    obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.mp hU q hqU
    refine ⟨η / 2, half_pos hη, fun q' hq' hne ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hmem : q' ∈ ball q η := by rw [mem_ball, dist_comm]; linarith
    have : q' ∈ Q ∩ U := ⟨hq', hηU hmem⟩
    rw [hUq] at this
    exact hne this
  classical
  let δQ : E → ℝ := fun q ↦ if hq : q ∈ Q then (hδQ_ex q hq).choose else 1
  have hδQ_pos : ∀ q ∈ Q, 0 < δQ q := fun q hq ↦ by
    dsimp only [δQ]; rw [dite_eq_left hq]; exact (hδQ_ex q hq).choose_spec.1
  have hδQ_sep : ∀ q ∈ Q, ∀ q' ∈ Q, q' ≠ q → 2 * δQ q ≤ dist q q' := fun q hq ↦ by
    dsimp only [δQ]; rw [dite_eq_left hq]; exact (hδQ_ex q hq).choose_spec.2
  -- Pairwise-disjoint shrinking radii s_i ∈ (0, 1) for each end i
  have hs_same_ex : ∀ i j : ι, i ≠ j → c i = c j →
      ∃ s ∈ Ioo (0 : ℝ) 1,
        Disjoint (φ_rad i '' {w : 𝔻* | ‖(w : ℂ)‖ < s})
                 (φ_rad j '' {w : 𝔻* | ‖(w : ℂ)‖ < s}) := by
    intro i j hij _
    have hne : PunctureFilling.center φ_rad i ≠ PunctureFilling.center φ_rad j :=
      fun h ↦ hij (PunctureFilling.center_injective h)
    obtain ⟨U, V, hU, hV, hiU, hjV, hUV⟩ := t2_separation hne
    have hU' : PunctureFilling.disc φ_rad i ⁻¹' U ∈ 𝓝 (0 : Set.Elem (ball (0 : ℂ) 1)) :=
      (PunctureFilling.continuous_disc i).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by rwa [PunctureFilling.disc_zero]))
    have hV' : PunctureFilling.disc φ_rad j ⁻¹' V ∈ 𝓝 (0 : Set.Elem (ball (0 : ℂ) 1)) :=
      (PunctureFilling.continuous_disc j).continuousAt.preimage_mem_nhds
        (hV.mem_nhds (by rwa [PunctureFilling.disc_zero]))
    obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.mem_nhds_iff.mp hU'
    obtain ⟨r₂, hr₂, hr₂V⟩ := Metric.mem_nhds_iff.mp hV'
    let s := min (min r₁ r₂) (1 / 2)
    refine ⟨s, ⟨lt_min (lt_min hr₁ hr₂) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    have h1 : PunctureFilling.disc φ_rad i (Set.inclusion sdiff_subset w₁) ∈ U :=
      hr₁U (by change dist w₁.1 0 < r₁; rw [dist_zero_right]; exact hw₁.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : PunctureFilling.disc φ_rad j (Set.inclusion sdiff_subset w₂) ∈ V :=
      hr₂V (by change dist w₂.1 0 < r₂; rw [dist_zero_right]; exact hw₂.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rw [PunctureFilling.disc_inclusion i w₁] at h1
    rw [PunctureFilling.disc_inclusion j w₂] at h2
    exact Set.disjoint_left.mp hUV h1 (heq ▸ h2)
  let s_pair : ι → ι → ℝ := fun i j ↦
    if h : i ≠ j ∧ c i = c j then (hs_same_ex i j h.1 h.2).choose else 1 / 2
  have hs_pair_pos : ∀ i j, 0 < s_pair i j := fun i j ↦ by
    dsimp only [s_pair]; split_ifs with h
    · exact (hs_same_ex i j h.1 h.2).choose_spec.1.1
    · norm_num
  have hs_pair_disj : ∀ i j, i ≠ j → c i = c j →
      Disjoint (φ_rad i '' {w : 𝔻* | ‖(w : ℂ)‖ < s_pair i j})
               (φ_rad j '' {w : 𝔻* | ‖(w : ℂ)‖ < s_pair i j}) := fun i j hij hc ↦ by
    dsimp only [s_pair]; rw [dite_eq_left ⟨hij, hc⟩]
    exact (hs_same_ex i j hij hc).choose_spec.2
  let s_end : ι → ℝ := fun i ↦
    let Fi := (hc_fin (c i) (hc_mem i)).toFinset
    min (min (1 / 2) (δQ (c i) / r_end i))
      (Fi.inf' ⟨i, (hc_fin (c i) (hc_mem i)).mem_toFinset.mpr rfl⟩ fun j ↦ min (s_pair i j) (s_pair j i))
  have hs_pos : ∀ i, 0 < s_end i := fun i ↦ by
    dsimp only [s_end]
    refine lt_min (lt_min (by norm_num) (div_pos (hδQ_pos (c i) (hc_mem i)) (hr_pos i))) ?_
    exact (Finset.lt_inf'_iff _).mpr fun j _ ↦ lt_min (hs_pair_pos i j) (hs_pair_pos j i)
  have hs_lt1 : ∀ i, s_end i < 1 := fun i ↦
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hs_le_δ : ∀ i, s_end i * r_end i ≤ δQ (c i) := fun i ↦ by
    have h1 : s_end i ≤ δQ (c i) / r_end i := (min_le_left _ _).trans (min_le_right _ _)
    exact (le_div_iff₀ (hr_pos i)).mp h1
  have hs_le_pair : ∀ i j, c i = c j → s_end i ≤ s_pair i j ∧ s_end j ≤ s_pair i j := fun i j hc ↦ by
    constructor
    · have hj : j ∈ (hc_fin (c i) (hc_mem i)).toFinset := (hc_fin (c i) (hc_mem i)).mem_toFinset.mpr hc.symm
      exact (min_le_right _ _).trans ((Finset.inf'_le _ hj).trans (min_le_left _ _))
    · have hi : i ∈ (hc_fin (c j) (hc_mem j)).toFinset := (hc_fin (c j) (hc_mem j)).mem_toFinset.mpr hc
      exact (min_le_right _ _).trans ((Finset.inf'_le _ hi).trans (min_le_right _ _))
  -- Shrunk radial embeddings φ_shrunk i : 𝔻* → D.atlas.manifold
  let φ_shrunk : ι → 𝔻* → D.atlas.manifold := fun i z ↦
    φ_rad i ⟨(s_end i : ℂ) * z.1,
      by rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos i).le]
         have hz : ‖z.1‖ < 1 := by simpa [mem_ball, dist_zero_right] using z.2.1
         nlinarith [hs_lt1 i, norm_nonneg z.1],
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (hs_pos i).ne') z.2.2⟩
  have hφ_shrunk_disj : Pairwise (fun i j ↦ Disjoint (range (φ_shrunk i)) (range (φ_shrunk j))) := by
    intro i j hij
    by_cases hceq : c i = c j
    · obtain ⟨hsi, hsj⟩ := hs_le_pair i j hceq
      refine (hs_pair_disj i j hij hceq).mono ?_ ?_
      · rintro _ ⟨z, rfl⟩
        refine ⟨⟨(s_end i : ℂ) * z.1,
          by rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos i).le]
             have hz : ‖z.1‖ < 1 := by simpa [mem_ball, dist_zero_right] using z.2.1
             nlinarith [hs_lt1 i, norm_nonneg z.1],
          mul_ne_zero (Complex.ofReal_ne_zero.mpr (hs_pos i).ne') z.2.2⟩, ?_, rfl⟩
        rw [Set.mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos i).le]
        have hz : ‖z.1‖ < 1 := by simpa [mem_ball, dist_zero_right] using z.2.1
        nlinarith [hs_pos i, hsi]
      · rintro _ ⟨z, rfl⟩
        refine ⟨⟨(s_end j : ℂ) * z.1,
          by rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos j).le]
             have hz : ‖z.1‖ < 1 := by simpa [mem_ball, dist_zero_right] using z.2.1
             nlinarith [hs_lt1 j, norm_nonneg z.1],
          mul_ne_zero (Complex.ofReal_ne_zero.mpr (hs_pos j).ne') z.2.2⟩, ?_, rfl⟩
        rw [Set.mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos j).le]
        have hz : ‖z.1‖ < 1 := by simpa [mem_ball, dist_zero_right] using z.2.1
        nlinarith [hs_pos j, hsj]
    · refine Set.disjoint_left.mpr ?_
      rintro _ ⟨z₁, rfl⟩ ⟨z₂, heq⟩
      have h1 : ‖D.atlas.immersion (φ_shrunk i z₁) - c i‖ < δQ (c i) := by
        rw [show D.atlas.immersion (φ_shrunk i z₁) = D.atlas.immersion (φ_rad i _) from rfl, hrad]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos i).le]
        have hz : ‖z₁.1‖ < 1 := by simpa [mem_ball, dist_zero_right] using z₁.2.1
        calc r_end i * (s_end i * ‖z₁.1‖) = (s_end i * r_end i) * ‖z₁.1‖ := by ring
          _ < (s_end i * r_end i) * 1 := mul_lt_mul_of_pos_left hz (mul_pos (hs_pos i) (hr_pos i))
          _ ≤ δQ (c i) := by linarith [hs_le_δ i]
      have h2 : ‖D.atlas.immersion (φ_shrunk j z₂) - c j‖ < δQ (c j) := by
        rw [show D.atlas.immersion (φ_shrunk j z₂) = D.atlas.immersion (φ_rad j _) from rfl, hrad]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos j).le]
        have hz : ‖z₂.1‖ < 1 := by simpa [mem_ball, dist_zero_right] using z₂.2.1
        calc r_end j * (s_end j * ‖z₂.1‖) = (s_end j * r_end j) * ‖z₂.1‖ := by ring
          _ < (s_end j * r_end j) * 1 := mul_lt_mul_of_pos_left hz (mul_pos (hs_pos j) (hr_pos j))
          _ ≤ δQ (c j) := by linarith [hs_le_δ j]
      have htri : dist (c i) (c j) < δQ (c i) + δQ (c j) := by
        calc dist (c i) (c j)
            ≤ dist (c i) (D.atlas.immersion (φ_shrunk i z₁)) +
              dist (D.atlas.immersion (φ_shrunk i z₁)) (c j) := dist_triangle _ _ _
          _ = ‖D.atlas.immersion (φ_shrunk i z₁) - c i‖ +
              ‖D.atlas.immersion (φ_shrunk j z₂) - c j‖ := by
                rw [heq, dist_comm (c i), dist_eq_norm, dist_eq_norm]
          _ < δQ (c i) + δQ (c j) := add_lt_add h1 h2
      rcases le_total (δQ (c j)) (δQ (c i)) with hle | hle
      · have hsep := hδQ_sep (c i) (hc_mem i) (c j) (hc_mem j) (Ne.symm hceq)
        linarith
      · have hsep := hδQ_sep (c j) (hc_mem j) (c i) (hc_mem i) hceq
        rw [dist_comm] at hsep; linarith
  -- Apply uniformization to each shrunk end i
  have hP_open : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  let f_end : ι → P2 → E := fun i x ↦
    if hx : p2ToComplex x ∈ ball (0 : ℂ) 1 \ {0}
    then D.atlas.immersion (φ_shrunk i ⟨p2ToComplex x, hx⟩) else c i
  have hunif_ex : ∀ i : ι,
      ∃ (v_i : P2 → ℝ) (Ψ_i : ℂ → P2),
        ContDiffOn ℝ ∞ v_i (annulusOpen 0 (1 / 2) : Set P2) ∧
        (∀ x ∈ (annulusOpen 0 (1 / 2) : Set P2), 0 < v_i x) ∧
        ContDiffOn ℝ ∞ Ψ_i (ball (0 : ℂ) 1 \ {0}) ∧
        BijOn Ψ_i (ball (0 : ℂ) 1 \ {0}) (annulusOpen 0 (1 / 2) : Set P2) ∧
        (∀ w ∈ ball (0 : ℂ) 1 \ {0}, Bijective (fderiv ℝ Ψ_i w)) ∧
        (∀ w ∈ ball (0 : ℂ) 1 \ {0}, ‖w‖ = Real.exp (-v_i (Ψ_i w))) ∧
        ContDiffOn ℝ ∞ (f_end i ∘ Ψ_i) (ball (0 : ℂ) 1 \ {0}) ∧
        (∀ w ∈ ball (0 : ℂ) 1 \ {0},
          ‖fderiv ℝ (f_end i ∘ Ψ_i) w 1‖ = ‖fderiv ℝ (f_end i ∘ Ψ_i) w Complex.I‖ ∧
          ⟪fderiv ℝ (f_end i ∘ Ψ_i) w 1, fderiv ℝ (f_end i ∘ Ψ_i) w Complex.I⟫_ℝ = 0 ∧
          Injective (fderiv ℝ (f_end i ∘ Ψ_i) w)) ∧
        IntegrableOn (fun w : ℂ ↦ ‖fderiv ℝ (f_end i ∘ Ψ_i) w‖ ^ 2) (ball (0 : ℂ) (3 / 4)) ∧
        Tendsto (f_end i ∘ Ψ_i) (𝓝[≠] 0) (𝓝 (c i)) ∧
        Tendsto Ψ_i (𝓝[≠] 0) (𝓝 0) ∧
        (∀ ρ_in ∈ Ioo (0 : ℝ) (1 / 2), ∃ ρ_out ∈ Ioo (0 : ℝ) 1,
          ∀ w ∈ ball (0 : ℂ) 1 \ {0}, ‖Ψ_i w‖ ≤ ρ_in → ‖w‖ ≤ ρ_out) := by
    intro i
    have hf_sm_imm : ContDiffOn ℝ ∞ (f_end i) (ball (0 : P2) 1 \ {0}) ∧
        ∀ x ∈ ball (0 : P2) 1 \ {0}, Injective (fderiv ℝ (f_end i) x) := by
      have hpoint : ∀ x ∈ ball (0 : P2) 1 \ {0},
          ContDiffAt ℝ ∞ (f_end i) x ∧ Injective (fderiv ℝ (f_end i) x) := by
        intro x hx
        have hzP : p2ToComplex x ∈ ball (0 : ℂ) 1 \ {0} :=
          ⟨by rw [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]; simpa [mem_ball, dist_zero_right] using hx.1,
           fun h0 ↦ hx.2 (p2ToComplex.injective (by simpa using h0))⟩
        have hszP : (s_end i : ℂ) * p2ToComplex x ∈ ball (0 : ℂ) 1 \ {0} :=
          ⟨by rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos i).le]
              have hz : ‖p2ToComplex x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hzP.1
              nlinarith [hs_lt1 i, norm_nonneg (p2ToComplex x)],
           mul_ne_zero (Complex.ofReal_ne_zero.mpr (hs_pos i).ne') hzP.2⟩
        let y := φ_shrunk i ⟨p2ToComplex x, hzP⟩
        let j := D.atlas.chosenIdx y
        let cj := chartAt ℂ y
        have hcj_max : cj ∈ IsManifold.maximalAtlas IC ∞ D.atlas.manifold :=
          IsManifold.chart_mem_maximalAtlas y
        let e_rad := PunctureFilling.puncturedDiscChart (hφ_rad_emb i)
        have hopen_tr : IsOpen (e_rad.target ∩ e_rad.symm ⁻¹' cj.source) :=
          e_rad.continuousOn_invFun.isOpen_inter_preimage e_rad.open_target cj.open_source
        have hmem_tr : (s_end i : ℂ) * p2ToComplex x ∈ e_rad.target ∩ e_rad.symm ⁻¹' cj.source := by
          refine ⟨by rw [PunctureFilling.puncturedDiscChart_target]; exact hszP, ?_⟩
          change e_rad.symm ((s_end i : ℂ) * p2ToComplex x) ∈ cj.source
          rw [PunctureFilling.puncturedDiscChart_symm_apply (hφ_rad_emb i) ⟨_, hszP⟩]
          exact mem_chart_source ℂ y
        let scaleCLM : P2 →L[ℝ] ℂ :=
          (ContinuousLinearMap.mul ℝ ℂ (s_end i : ℂ)).comp p2ToComplex.toContinuousLinearMap
        have htr_sm : ContDiffAt ℝ ∞ (cj ∘ e_rad.symm) ((s_end i : ℂ) * p2ToComplex x) :=
          chartTransition_contDiffAt_of_mem_maximalAtlas (hφ_rad_atlas i) hcj_max hmem_tr.1 hmem_tr.2
        have hinv_sm : ContDiffAt ℝ ∞ (e_rad ∘ cj.symm) ((cj ∘ e_rad.symm) ((s_end i : ℂ) * p2ToComplex x)) :=
          chartTransition_contDiffAt_of_mem_maximalAtlas hcj_max (hφ_rad_atlas i)
            (cj.map_source hmem_tr.2) (by
              change cj.symm (cj (e_rad.symm ((s_end i : ℂ) * p2ToComplex x))) ∈ e_rad.source
              rw [cj.left_inv hmem_tr.2]; exact e_rad.map_target hmem_tr.1)
        have htr_inj : Injective (fderiv ℝ (cj ∘ e_rad.symm) ((s_end i : ℂ) * p2ToComplex x)) := by
          have hcomp := (((hinv_sm.differentiableAt (by simp)).hasFDerivAt.comp _
            (htr_sm.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hopen_tr.mem_nhds hmem_tr) fun ζ hζ ↦ by
              show ζ = e_rad (cj.symm (cj (e_rad.symm ζ)))
              rw [cj.left_inv hζ.2, e_rad.right_inv hζ.1]))
          have hlin := hcomp.unique (hasFDerivAt_id _)
          exact fun u₁ u₂ hu ↦ by
            calc u₁ = fderiv ℝ (e_rad ∘ cj.symm) _ (fderiv ℝ (cj ∘ e_rad.symm) _ u₁) := (DFunLike.congr_fun hlin u₁).symm
              _ = fderiv ℝ (e_rad ∘ cj.symm) _ (fderiv ℝ (cj ∘ e_rad.symm) _ u₂) := by rw [hu]
              _ = u₂ := DFunLike.congr_fun hlin u₂
        have heq_f : f_end i =ᶠ[𝓝 x] (D.atlas.G j ∘ complexToPlaneCLE) ∘ (cj ∘ e_rad.symm) ∘ scaleCLM := by
          filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hx,
            scaleCLM.continuous.continuousAt.preimage_mem_nhds (hopen_tr.mem_nhds hmem_tr)] with t ht hst
          have htP : p2ToComplex t ∈ ball (0 : ℂ) 1 \ {0} :=
            ⟨by rw [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]; simpa [mem_ball, dist_zero_right] using ht.1,
             fun h0 ↦ ht.2 (p2ToComplex.injective (by simpa using h0))⟩
          change (if ht' : p2ToComplex t ∈ ball (0 : ℂ) 1 \ {0} then D.atlas.immersion (φ_shrunk i ⟨p2ToComplex t, ht'⟩) else c i) = _
          rw [dite_eq_left htP]
          have hφ_eq : φ_shrunk i ⟨p2ToComplex t, htP⟩ = e_rad.symm (scaleCLM t) :=
            (PunctureFilling.puncturedDiscChart_symm_apply (hφ_rad_emb i) ⟨scaleCLM t, by
              have := hst.1; rwa [PunctureFilling.puncturedDiscChart_target] at this⟩).symm
          obtain ⟨_, _, himm_eq⟩ := atlas_chartAt_complex_symm_immersion D.atlas y (cj (e_rad.symm (scaleCLM t))) (cj.map_source hst.2)
          rw [hφ_eq, ← cj.left_inv hst.2]
          exact himm_eq
        obtain ⟨hxV, _, _⟩ := atlas_chartAt_complex_symm_immersion D.atlas y (cj (e_rad.symm (scaleCLM x))) (cj.map_source hmem_tr.2)
        have hGj_at : ContDiffAt ℝ ∞ (D.atlas.G j) (complexToPlaneCLE (cj (e_rad.symm (scaleCLM x)))) :=
          (D.atlas.smooth j).contDiffAt ((D.atlas.isOpen_V j).mem_nhds hxV)
        have hsm_1 : ContDiffAt ℝ ∞ ((cj ∘ e_rad.symm) ∘ scaleCLM) x :=
          htr_sm.comp x scaleCLM.contDiff.contDiffAt
        have hsm_2 : ContDiffAt ℝ ∞ (complexToPlaneCLE ∘ (cj ∘ e_rad.symm) ∘ scaleCLM) x :=
          complexToPlaneCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x hsm_1
        have hsm_comp : ContDiffAt ℝ ∞ (D.atlas.G j ∘ complexToPlaneCLE ∘ (cj ∘ e_rad.symm) ∘ scaleCLM) x :=
          hGj_at.comp x hsm_2
        have hsm_f : ContDiffAt ℝ ∞ (f_end i) x :=
          hsm_comp.congr_of_eventuallyEq heq_f
        have hG_imm : Injective (fderiv ℝ (D.atlas.G j) (complexToPlaneCLE (cj (e_rad.symm (scaleCLM x))))) :=
          ((D.atlas.chart j).regular.2.2 _ hxV).2.2.1
        have hscale_inj : Injective scaleCLM := fun u₁ u₂ hu ↦
          p2ToComplex.injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hs_pos i).ne') hu)
        have hfd : fderiv ℝ ((D.atlas.G j ∘ complexToPlaneCLE) ∘ (cj ∘ e_rad.symm) ∘ scaleCLM) x =
            (fderiv ℝ (D.atlas.G j) (complexToPlaneCLE (cj (e_rad.symm (scaleCLM x))))).comp
              (complexToPlaneCLE.toContinuousLinearMap.comp
                ((fderiv ℝ (cj ∘ e_rad.symm) (scaleCLM x)).comp scaleCLM)) := by
          have hfd_1 := (htr_sm.differentiableAt (by simp)).hasFDerivAt.comp x scaleCLM.hasFDerivAt
          have hfd_2 := complexToPlaneCLE.toContinuousLinearMap.hasFDerivAt.comp x hfd_1
          have hfd_3 := (hGj_at.differentiableAt (by simp)).hasFDerivAt.comp x hfd_2
          exact hfd_3.fderiv
        have hinj_f : Injective (fderiv ℝ (f_end i) x) := by
          rw [heq_f.fderiv_eq, hfd]
          exact hG_imm.comp (complexToPlaneCLE.injective.comp (htr_inj.comp hscale_inj))
        exact ⟨hsm_f, hinj_f⟩
      exact ⟨fun x hx ↦ (hpoint x hx).1.contDiffWithinAt, fun x hx ↦ (hpoint x hx).2⟩
    have hf_rad : ∀ x ∈ ball (0 : P2) 1 \ {0}, ‖f_end i x - c i‖ = (s_end i * r_end i) * ‖x‖ := by
      intro x hx
      have hxP : p2ToComplex x ∈ ball (0 : ℂ) 1 \ {0} :=
        ⟨by rw [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]; simpa [mem_ball, dist_zero_right] using hx.1,
         fun h0 ↦ hx.2 (p2ToComplex.injective (by simpa using h0))⟩
      change ‖(if hp : p2ToComplex x ∈ ball (0 : ℂ) 1 \ {0} then D.atlas.immersion (φ_shrunk i ⟨p2ToComplex x, hp⟩) else c i) - c i‖ = _
      rw [dite_eq_left hxP, hrad]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos i).le,
        LinearIsometryEquiv.norm_map]; ring
    have hmult_le_fin :
        (∀ z ∈ f_end i '' (ball (0 : P2) 1 \ {0}),
          (Nat.card ({x : P2 | x ∈ ball (0 : P2) 1 \ {0} ∧ f_end i x = z}) : ℝ) ≤ θ z) ∧
        (∀ z ∈ f_end i '' (ball (0 : P2) 1 \ {0}),
          {x : P2 | x ∈ ball (0 : P2) 1 \ {0} ∧ f_end i x = z}.Finite) := by
      have hsub_fib : ∀ z ∈ f_end i '' (ball (0 : P2) 1 \ {0}),
          z ∈ (ν (-1)).support \ Q ∧
          (∃ g : ↥{x : P2 | x ∈ ball (0 : P2) 1 \ {0} ∧ f_end i x = z} → ↥(D.atlas.immersion ⁻¹' {z}),
            Injective g) := by
        rintro z ⟨x, hx, rfl⟩
        have hxP : p2ToComplex x ∈ ball (0 : ℂ) 1 \ {0} :=
          ⟨by rw [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]; simpa [mem_ball, dist_zero_right] using hx.1,
           fun h0 ↦ hx.2 (p2ToComplex.injective (by simpa using h0))⟩
        have hz_eq : f_end i x = D.atlas.immersion (φ_shrunk i ⟨p2ToComplex x, hxP⟩) := dite_eq_left hxP
        have hz_mem : f_end i x ∈ (ν (-1)).support \ Q := by
          rw [hz_eq, ← D.range_eq]; exact mem_range_self _
        have hmemP : ∀ {t : P2}, t ∈ ball (0 : P2) 1 \ {0} → p2ToComplex t ∈ ball (0 : ℂ) 1 \ {0} := fun ht ↦
          ⟨by rw [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]; simpa [mem_ball, dist_zero_right] using ht.1,
           fun h0 ↦ ht.2 (p2ToComplex.injective (by simpa using h0))⟩
        refine ⟨hz_mem, fun ⟨t, ht, htf⟩ ↦ ⟨φ_shrunk i ⟨p2ToComplex t, hmemP ht⟩, ?_⟩, ?_⟩
        · change D.atlas.immersion (φ_shrunk i ⟨p2ToComplex t, hmemP ht⟩) = f_end i x
          rw [← htf]; dsimp only [f_end]; rw [dite_eq_left (hmemP ht)]
        · intro ⟨t₁, ht₁, _⟩ ⟨t₂, ht₂, _⟩ heq
          apply Subtype.ext
          have heq_y := congrArg Subtype.val heq
          have heq_c := (hφ_rad_emb i).injective heq_y
          have heq_v := congrArg Subtype.val heq_c
          exact p2ToComplex.injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hs_pos i).ne') heq_v)
      constructor
      · intro z hz
        obtain ⟨hz_mem, g, hg_inj⟩ := hsub_fib z hz
        have : Finite {k : D.atlas.ι // z ∈ D.atlas.D k ∩ D.atlas.U k} :=
          (D.fiber_finite z hz_mem).to_subtype
        have : Finite (Quotient (D.atlas.fiberSetoid z)) := Quotient.finite _
        have : Finite ↥(D.atlas.immersion ⁻¹' {z}) := Finite.of_equiv _ (D.atlas.fiberEquiv z).symm
        have hle := Nat.card_le_card_of_injective g hg_inj
        have hle_R : (Nat.card {x : P2 | x ∈ ball (0 : P2) 1 \ {0} ∧ f_end i x = z} : ℝ) ≤
            (Nat.card (Quotient (D.atlas.fiberSetoid z)) : ℝ) := by
          rw [← Nat.card_congr (D.atlas.fiberEquiv z)]
          exact_mod_cast hle
        exact hle_R.trans_eq (hfib_mult z hz_mem)
      · intro z hz
        obtain ⟨hz_mem, g, hg_inj⟩ := hsub_fib z hz
        have : Finite {k : D.atlas.ι // z ∈ D.atlas.D k ∩ D.atlas.U k} :=
          (D.fiber_finite z hz_mem).to_subtype
        have : Finite (Quotient (D.atlas.fiberSetoid z)) := Quotient.finite _
        have : Finite ↥(D.atlas.immersion ⁻¹' {z}) := Finite.of_equiv _ (D.atlas.fiberEquiv z).symm
        have : Finite ↥{x : P2 | x ∈ ball (0 : P2) 1 \ {0} ∧ f_end i x = z} :=
          Finite.of_injective g hg_inj
        exact Set.toFinite _
    obtain ⟨A₀, hA₀, harea⟩ := setLIntegral_pbAreaDensity_le_mul_sq h.2.2.1 h.2.2.2.2.1
      (mul_pos (hs_pos i) (hr_pos i)) (hf_sm_imm.1.of_le (by simp)) hf_sm_imm.2 hf_rad
      (mult := fun _ ↦ 0) hmult_le_fin.1 hmult_le_fin.2
    exact exists_conformal_uniformization_on_punctured_disc (mul_pos (hs_pos i) (hr_pos i)) hA₀
      hf_sm_imm.1 hf_sm_imm.2 hf_rad harea
  choose v_i Ψ_i _ _ hΨ_sm hΨ_bij hΨ_bij_fd _ hF_sm hF_conf_imm hF_en hF_lim_c _ hrad_cov using hunif_ex
  -- Define the genuine conformal punctured-disc embeddings φ i : 𝔻* → D.atlas.manifold
  let φ : ι → 𝔻* → D.atlas.manifold := fun i z ↦
    let x := Ψ_i i z.1
    have hx := p2_mem_annulusOpen.mp ((hΨ_bij i).mapsTo z.2)
    φ_shrunk i ⟨p2ToComplex x,
      ⟨by rw [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]; linarith [hx.2],
       fun h0 ↦ by have : ‖x‖ = 0 := by rw [← LinearIsometryEquiv.norm_map p2ToComplex x, h0, norm_zero]
                   linarith [hx.1]⟩⟩
  have hg_mem_P : ∀ i w, w ∈ ball (0 : ℂ) 1 \ {0} → (s_end i : ℂ) * p2ToComplex (Ψ_i i w) ∈ ball (0 : ℂ) 1 \ {0} := by
    intro i w hw
    have hx := p2_mem_annulusOpen.mp ((hΨ_bij i).mapsTo hw)
    exact ⟨by rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos i).le,
                LinearIsometryEquiv.norm_map]; nlinarith [hs_lt1 i, hx.2],
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (hs_pos i).ne')
        (fun h0 ↦ by have : ‖Ψ_i i w‖ = 0 := by rw [← LinearIsometryEquiv.norm_map p2ToComplex _, h0, norm_zero]
                     linarith [hx.1])⟩
  have hφ_emb : ∀ i, IsOpenEmbedding (φ i) := by
    intro i
    have hΨ_sub_emb : IsOpenEmbedding (fun z : 𝔻* ↦
        (⟨(s_end i : ℂ) * p2ToComplex (Ψ_i i z.1), hg_mem_P i z.1 z.2⟩ : 𝔻*)) := by
      let g : ℂ → ℂ := fun w ↦ (s_end i : ℂ) * p2ToComplex (Ψ_i i w)
      have hg_inj : InjOn g (ball (0 : ℂ) 1 \ {0}) := fun w₁ hw₁ w₂ hw₂ heq ↦
        (hΨ_bij i).injOn hw₁ hw₂ (p2ToComplex.injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hs_pos i).ne') heq))
      have hg_cont : ContinuousOn g (ball (0 : ℂ) 1 \ {0}) :=
        continuousOn_const.mul (p2ToComplex.continuous.comp_continuousOn (hΨ_sm i).continuousOn)
      have hg_open : ∀ U : Set ℂ, IsOpen U → U ⊆ ball (0 : ℂ) 1 \ {0} → IsOpen (g '' U) := by
        intro U hUo hUs
        rw [isOpen_iff_mem_nhds]
        rintro _ ⟨w, hw, rfl⟩
        have hwP : w ∈ ball (0 : ℂ) 1 \ {0} := hUs hw
        have hbij_g : Bijective (fderiv ℝ g w) := by
          have h1 := ((hΨ_sm i).contDiffAt (hP_open.mem_nhds hwP)).differentiableAt (by simp)
          have h2 : HasFDerivAt g (((ContinuousLinearMap.mul ℝ ℂ (s_end i : ℂ)).comp
              p2ToComplex.toContinuousLinearMap).comp (fderiv ℝ (Ψ_i i) w)) w :=
            ((ContinuousLinearMap.mul ℝ ℂ (s_end i : ℂ)).hasFDerivAt.comp _
              (p2ToComplex.hasFDerivAt.comp w h1.hasFDerivAt))
          rw [h2.fderiv]
          have hinj : Injective (((ContinuousLinearMap.mul ℝ ℂ (s_end i : ℂ)).comp
              p2ToComplex.toContinuousLinearMap).comp (fderiv ℝ (Ψ_i i) w)) :=
            (mul_right_injective₀ (Complex.ofReal_ne_zero.mpr (hs_pos i).ne')).comp
              (p2ToComplex.injective.comp (hΨ_bij_fd i w hwP).1)
          exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
        let L : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective _ hbij_g).toContinuousLinearEquiv
        have hg_cd : ContDiffAt ℝ ∞ g w :=
          contDiffAt_const.mul (p2ToComplex.contDiff.contDiffAt.comp w ((hΨ_sm i).contDiffAt (hP_open.mem_nhds hwP)))
        have hstrict : HasStrictFDerivAt g (L : ℂ →L[ℝ] ℂ) w :=
          hg_cd.hasStrictFDerivAt (f' := (L : ℂ →L[ℝ] ℂ)) (hg_cd.differentiableAt (by simp)).hasFDerivAt (by simp)
        have hmem := hstrict.map_nhds_eq_of_equiv
        rw [← hmem]
        exact Filter.image_mem_map (hUo.mem_nhds hw)
      exact IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((hg_cont.comp_continuous continuous_subtype_val (fun z ↦ z.2)).subtype_mk _)
        (fun z₁ z₂ heq ↦ Subtype.ext (hg_inj z₁.2 z₂.2 (congrArg Subtype.val heq)))
        (fun V hV ↦ by
          obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hV
          refine isOpen_induced_iff.mpr ⟨g '' (U ∩ (ball (0 : ℂ) 1 \ {0})),
            hg_open _ (hUo.inter hP_open) inter_subset_right, ?_⟩
          ext z; simp only [mem_image, mem_preimage, mem_inter_iff]
          constructor
          · rintro ⟨w, ⟨hwU, hwP⟩, heq⟩; exact ⟨⟨w, hwP⟩, hwU, Subtype.ext heq⟩
          · rintro ⟨w, hwU, heq⟩; exact ⟨w.1, ⟨hwU, w.2⟩, congrArg Subtype.val heq⟩)
    exact (hφ_rad_emb i).comp hΨ_sub_emb
  have hφ_disj : Pairwise (fun i j ↦ Disjoint (range (φ i)) (range (φ j))) :=
    fun i j hij ↦ (hφ_shrunk_disj hij).mono
      (by rintro _ ⟨z, rfl⟩; exact ⟨_, rfl⟩)
      (by rintro _ ⟨z, rfl⟩; exact ⟨_, rfl⟩)
  -- Build F_i : ℂ → E and verify all 7 properties including eq. (5) on 𝔻*
  let F_ext : ι → ℂ → E := fun i z ↦ if z = 0 then c i else f_end i (Ψ_i i z)
  have hF_ext_eq : ∀ i (z : 𝔻*), F_ext i z.1 = D.atlas.immersion (φ i z) := fun i z ↦ by
    have hz_ne : z.1 ≠ 0 := z.2.2
    have hx := p2_mem_annulusOpen.mp ((hΨ_bij i).mapsTo z.2)
    have hxP : p2ToComplex (Ψ_i i z.1) ∈ ball (0 : ℂ) 1 \ {0} :=
      ⟨by rw [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]; linarith [hx.2],
       fun h0 ↦ by have : ‖Ψ_i i z.1‖ = 0 := by rw [← LinearIsometryEquiv.norm_map p2ToComplex _, h0, norm_zero]
                   linarith [hx.1]⟩
    change (if z.1 = 0 then c i
      else if hx' : p2ToComplex (Ψ_i i z.1) ∈ ball (0 : ℂ) 1 \ {0}
           then D.atlas.immersion (φ_shrunk i ⟨p2ToComplex (Ψ_i i z.1), hx'⟩) else c i) =
      D.atlas.immersion (φ_shrunk i ⟨p2ToComplex (Ψ_i i z.1), hxP⟩)
    rw [ite_eq_right hz_ne, dite_eq_left hxP]
  have hF_ext_sm : ∀ i, ContDiffOn ℝ ∞ (F_ext i) (ball (0 : ℂ) 1 \ {0}) := fun i ↦
    (hF_sm i).congr fun z hz ↦ ite_eq_right hz.2
  have hF_ext_conf : ∀ i, ∀ w ∈ ball (0 : ℂ) 1 \ {0},
      ‖fderiv ℝ (F_ext i) w 1‖ = ‖fderiv ℝ (F_ext i) w Complex.I‖ ∧
      ⟪fderiv ℝ (F_ext i) w 1, fderiv ℝ (F_ext i) w Complex.I⟫_ℝ = 0 ∧
      Injective (fderiv ℝ (F_ext i) w) := fun i w hw ↦ by
    have hev : F_ext i =ᶠ[𝓝 w] f_end i ∘ Ψ_i i :=
      Filter.eventually_of_mem (hP_open.mem_nhds hw) fun z hz ↦ ite_eq_right hz.2
    rw [hev.fderiv_eq]; exact hF_conf_imm i w hw
  have hφ_sm_pt : ∀ i (z : 𝔻*),
      ContMDiffAt IC IC ∞ (fun w : ℂ ↦ if hw : w ∈ ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z) z.1 := by
    intro i z
    let e_rad := PunctureFilling.puncturedDiscChart (hφ_rad_emb i)
    let g : ℂ → ℂ := fun w ↦ (s_end i : ℂ) * p2ToComplex (Ψ_i i w)
    have hszP : g z.1 ∈ e_rad.target := by
      rw [PunctureFilling.puncturedDiscChart_target]; exact hg_mem_P i z.1 z.2
    let cy := chartAt ℂ (φ i z)
    have hcy_max : cy ∈ IsManifold.maximalAtlas IC ∞ D.atlas.manifold :=
      IsManifold.chart_mem_maximalAtlas (φ i z)
    have hopen_tr : IsOpen (e_rad.target ∩ e_rad.symm ⁻¹' cy.source) :=
      e_rad.continuousOn_invFun.isOpen_inter_preimage e_rad.open_target cy.open_source
    have hmem_tr : g z.1 ∈ e_rad.target ∩ e_rad.symm ⁻¹' cy.source := by
      refine ⟨hszP, ?_⟩
      change e_rad.symm (g z.1) ∈ cy.source
      rw [PunctureFilling.puncturedDiscChart_symm_apply (hφ_rad_emb i) ⟨g z.1, hg_mem_P i z.1 z.2⟩]
      exact mem_chart_source ℂ (φ i z)
    have htr : ContDiffAt ℝ ∞ (cy ∘ e_rad.symm) (g z.1) :=
      chartTransition_contDiffAt_of_mem_maximalAtlas (hφ_rad_atlas i) hcy_max hmem_tr.1 hmem_tr.2
    have hg_cd : ContDiffAt ℝ ∞ g z.1 :=
      contDiffAt_const.mul (p2ToComplex.contDiff.contDiffAt.comp z.1 ((hΨ_sm i).contDiffAt (hP_open.mem_nhds z.2)))
    have heq_f : (fun w : ℂ ↦ if hw : w ∈ ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z) =ᶠ[𝓝 z.1]
        e_rad.symm ∘ g := by
      filter_upwards [hP_open.mem_nhds z.2] with w hw
      rw [dite_eq_left hw]
      exact (PunctureFilling.puncturedDiscChart_symm_apply (hφ_rad_emb i) ⟨g w, hg_mem_P i w hw⟩).symm
    rw [contMDiffAt_iff]
    refine ⟨((e_rad.continuousOn_invFun.continuousAt (e_rad.open_target.mem_nhds hszP)).comp hg_cd.continuousAt).congr heq_f.symm, ?_⟩
    have hval_z : (if hw : z.1 ∈ ball (0 : ℂ) 1 \ {0} then φ i ⟨z.1, hw⟩ else φ i z) = φ i z :=
      dite_eq_left z.2
    rw [hval_z]
    simp only [extChartAt, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
    exact (htr.comp z.1 hg_cd).congr_of_eventuallyEq (heq_f.fun_comp cy)
  have hφ_atlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
      IsManifold.maximalAtlas IC ∞ D.atlas.manifold := fun i ↦
    puncturedDiscChart_mem_maximalAtlas_of_contMDiff_immersion D.atlas (hφ_emb i) (hφ_sm_pt i)
      (fun z ↦ by
        have hval_z : (if hw : z.1 ∈ ball (0 : ℂ) 1 \ {0} then φ i ⟨z.1, hw⟩ else φ i z) = φ i z :=
          dite_eq_left z.2
        have himm_md : ContMDiffAt IC 𝓘(ℝ, E) ∞ D.atlas.immersion
            (if hw : z.1 ∈ ball (0 : ℂ) 1 \ {0} then φ i ⟨z.1, hw⟩ else φ i z) := by
          rw [hval_z]; exact atlas_immersion_contMDiff D.atlas (φ i z)
        have hcomp := mfderiv_comp z.1 (himm_md.mdifferentiableAt (by simp)) ((hφ_sm_pt i z).mdifferentiableAt (by simp))
        have heq_F : D.atlas.immersion ∘ (fun w : ℂ ↦ if hw : w ∈ ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z) =ᶠ[𝓝 z.1] F_ext i := by
          filter_upwards [hP_open.mem_nhds z.2] with w hw
          simp only [Function.comp_apply, dite_eq_left hw, hF_ext_eq i ⟨w, hw⟩]
        rw [heq_F.mfderiv_eq] at hcomp
        intro u₁ u₂ hu
        exact (hF_ext_conf i z.1 z.2).2.2 (by
          have h1 : tangentSpaceCast 𝓘(ℝ, E) (F_ext i z.1)
              ((D.atlas.immersion ∘ fun w ↦ if hw : w ∈ ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z) z.1)
              (mfderiv IC 𝓘(ℝ, E) (F_ext i) z.1 u₁) =
            tangentSpaceCast 𝓘(ℝ, E) (F_ext i z.1)
              ((D.atlas.immersion ∘ fun w ↦ if hw : w ∈ ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z) z.1)
              (mfderiv IC 𝓘(ℝ, E) (F_ext i) z.1 u₂) := by
            calc _ = (mfderiv IC 𝓘(ℝ, E) D.atlas.immersion
                    (if hw : z.1 ∈ ball (0 : ℂ) 1 \ {0} then φ i ⟨z.1, hw⟩ else φ i z) ∘SL
                  mfderiv IC IC (fun w ↦ if hw : w ∈ ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z) z.1) u₁ :=
                  DFunLike.congr_fun hcomp u₁
              _ = (mfderiv IC 𝓘(ℝ, E) D.atlas.immersion
                    (if hw : z.1 ∈ ball (0 : ℂ) 1 \ {0} then φ i ⟨z.1, hw⟩ else φ i z) ∘SL
                  mfderiv IC IC (fun w ↦ if hw : w ∈ ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z) z.1) u₂ := by
                  simp only [ContinuousLinearMap.comp_apply, hu]
              _ = _ := (DFunLike.congr_fun hcomp u₂).symm
          have h2 : mfderiv IC 𝓘(ℝ, E) (F_ext i) z.1 u₁ = mfderiv IC 𝓘(ℝ, E) (F_ext i) z.1 u₂ :=
            (tangentSpaceCast 𝓘(ℝ, E) _ _).injective h1
          have hfd_eq : mfderiv IC 𝓘(ℝ, E) (F_ext i) z.1 = fderiv ℝ (F_ext i) z.1 :=
            mfderiv_eq_fderiv
          rw [hfd_eq] at h2
          exact h2))
  -- Verify hF_data for every i
  have hF_data : ∀ i, ∃ F_i : ℂ → E,
      (∀ z : 𝔻*, F_i z.1 = D.atlas.immersion (φ i z)) ∧
      F_i 0 = c i ∧
      ContinuousOn F_i (Metric.ball (0 : ℂ) 1) ∧
      ContDiffOn ℝ ∞ F_i (Metric.ball (0 : ℂ) 1 \ {0}) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
        ‖fderiv ℝ F_i z 1‖ = ‖fderiv ℝ F_i z Complex.I‖ ∧
        ⟪fderiv ℝ F_i z 1, fderiv ℝ F_i z Complex.I⟫_ℝ = 0 ∧
        Injective (fderiv ℝ F_i z) ∧
        Δ F_i z + (1 / 2 : ℝ) •
          (‖fderiv ℝ F_i z 1‖ ^ 2 • F_i z -
            ⟪F_i z, fderiv ℝ F_i z 1⟫_ℝ • fderiv ℝ F_i z 1 -
            ⟪F_i z, fderiv ℝ F_i z Complex.I⟫_ℝ • fderiv ℝ F_i z Complex.I) = 0) ∧
      IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ F_i z‖ ^ 2) (Metric.ball (0 : ℂ) (3 / 4)) ∧
      Tendsto (D.atlas.immersion ∘ φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 (c i)) := by
    intro i
    have hcont : ContinuousOn (F_ext i) (ball (0 : ℂ) 1) := by
      intro w hw
      by_cases hw0 : w = 0
      · subst hw0
        rw [ContinuousWithinAt, show F_ext i 0 = c i from ite_eq_left rfl,
          Metric.tendsto_nhdsWithin_nhds]
        intro η hη
        obtain ⟨δ, hδ, hδ_p⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hF_lim_c i) η hη
        refine ⟨δ, hδ, fun z _ hdist ↦ ?_⟩
        by_cases hz0 : z = 0
        · subst hz0; simpa [F_ext] using hη
        · rw [show F_ext i z = (f_end i ∘ Ψ_i i) z from ite_eq_right hz0]
          exact hδ_p hz0 hdist
      · exact ((hF_ext_sm i).continuousOn.continuousAt (hP_open.mem_nhds ⟨hw, hw0⟩)).continuousWithinAt
    have heq5 := conformal_eq5_of_isothermal_atlas D.atlas (hφ_emb i) (hφ_atlas i)
      (hF_ext_eq i) (hF_ext_sm i) (hF_ext_conf i)
    have hB_ae : (ball (0 : ℂ) (3 / 4) \ {0} : Set ℂ) =ᵐ[volume] ball (0 : ℂ) (3 / 4) :=
      ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset]; simp,
        by rw [Set.sdiff_sdiff_right_self]; exact measure_mono_null inter_subset_right (measure_singleton 0)⟩
    have hEn : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (F_ext i) z‖ ^ 2) (ball (0 : ℂ) (3 / 4)) := by
      refine (((hF_en i).mono_set Set.sdiff_subset).congr_fun (fun z hz ↦ ?_) (isOpen_ball.sdiff isClosed_singleton).measurableSet).congr_set_ae hB_ae.symm
      have hev : F_ext i =ᶠ[𝓝 z] f_end i ∘ Ψ_i i :=
        Filter.eventually_of_mem (hP_open.mem_nhds ⟨ball_subset_ball (by norm_num) hz.1, hz.2⟩) fun w hw ↦ ite_eq_right hw.2
      rw [hev.fderiv_eq]
    have hLim : Tendsto (D.atlas.immersion ∘ φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 (c i)) := by
      have hmap : Tendsto ((↑) : 𝔻* → ℂ) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_comap
          (Filter.Eventually.of_forall fun z ↦ z.2.2)
      exact ((hF_lim_c i).comp hmap).congr fun z ↦ by
        change f_end i (Ψ_i i z.1) = D.atlas.immersion (φ i z)
        have h1 : F_ext i z.1 = f_end i (Ψ_i i z.1) := ite_eq_right z.2.2
        rw [← h1]; exact hF_ext_eq i z
    exact ⟨F_ext i, hF_ext_eq i, ite_eq_left rfl, hcont, hF_ext_sm i,
      fun z hz ↦ ⟨(hF_ext_conf i z hz).1, (hF_ext_conf i z hz).2.1, (hF_ext_conf i z hz).2.2, heq5 z hz⟩,
      hEn, hLim⟩
  -- Verify hend_cover using radial covering bound hrad_cov + compactness of X_rad
  have hend_cover : ∀ q ∈ Q, ∃ r_q : ℝ, 0 < r_q ∧ ∃ ρ : ι → ℝ,
      (∀ i, c i = q → 0 < ρ i ∧ ρ i < 1) ∧
      ∀ y : D.atlas.manifold, D.atlas.immersion y ∈ Metric.ball q r_q \ {q} →
        ∃ i : ι, c i = q ∧ ∃ w : 𝔻*, ‖(w : ℂ)‖ ≤ ρ i ∧ φ i w = y := by
    intro q hq
    let Fq := (hc_fin q hq).toFinset
    have hFq_ne : Fq.Nonempty := by
      obtain ⟨i, hi⟩ := hc_surj hq; exact ⟨i, (hc_fin q hq).mem_toFinset.mpr hi⟩
    have hρ_ex : ∀ i : ι, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ w ∈ ball (0 : ℂ) 1 \ {0}, ‖Ψ_i i w‖ ≤ 1 / 4 → ‖w‖ ≤ ρ :=
      fun i ↦ hrad_cov i (1 / 4) ⟨by norm_num, by norm_num⟩
    choose ρ hρ_mem hρ_bd using hρ_ex
    let r0q : ℝ := (1 / 4) * Fq.inf' hFq_ne (fun i ↦ s_end i * r_end i)
    have hr0q_pos : 0 < r0q := mul_pos (by norm_num)
      ((Finset.lt_inf'_iff hFq_ne).mpr fun i _ ↦ mul_pos (hs_pos i) (hr_pos i))
    let Uq : Set X_rad := ⋃ i ∈ Fq, PunctureFilling.disc φ_rad i '' {u : Set.Elem (ball (0 : ℂ) 1) | ‖u.1‖ < s_end i / 4}
    have hUq_open : IsOpen Uq := isOpen_biUnion fun i _ ↦
      (PunctureFilling.isOpenEmbedding_disc (fun k ↦ (hφ_rad_emb k).continuous) (hφ_rad_emb i)).isOpenMap _
        (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
    let Kq : Set X_rad := (θ_rad ⁻¹' closedBall q r0q) \ Uq
    have hKq_cpt : IsCompact Kq :=
      (hθ_rad_cpt (closedBall q r0q) (isCompact_closedBall q r0q)).diff hUq_open
    have hq_not_Kq : ∀ x ∈ Kq, θ_rad x ≠ q := by
      intro x hx hxq
      have hxQ : x ∈ θ_rad ⁻¹' Q := by change θ_rad x ∈ Q; rwa [hxq]
      rw [hθ_rad_preQ] at hxQ
      obtain ⟨i, rfl⟩ := hxQ
      have hci : c i = q := by simpa [θ_rad, PunctureFilling.extend_center] using hxq
      apply hx.2
      refine Set.mem_iUnion₂.mpr ⟨i, (hc_fin q hq).mem_toFinset.mpr hci,
        ⟨0, by simp [div_pos (hs_pos i) (by norm_num : (0 : ℝ) < 4)],
         PunctureFilling.disc_zero i⟩⟩
    have hrq_ex : ∃ r_q : ℝ, 0 < r_q ∧ r_q ≤ r0q ∧
        ∀ x : X_rad, θ_rad x ∈ closedBall q r0q → ‖θ_rad x - q‖ < r_q → x ∈ Uq := by
      rcases Kq.eq_empty_or_nonempty with hemp | hne
      · exact ⟨r0q, hr0q_pos, le_rfl, fun x hx _ ↦ by
          by_contra hnot; have : x ∈ Kq := ⟨hx, hnot⟩; rw [hemp] at this; exact this⟩
      · obtain ⟨xm, hxm, hmin⟩ := hKq_cpt.exists_isMinOn hne
          ((hθ_rad_cont.sub continuous_const).norm.continuousOn)
        have hm_pos : 0 < ‖θ_rad xm - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq_not_Kq xm hxm))
        refine ⟨min r0q ‖θ_rad xm - q‖, lt_min hr0q_pos hm_pos, min_le_left _ _, fun x hx hlt ↦ ?_⟩
        by_contra hnot
        exact hlt.not_ge ((min_le_right _ _).trans (hmin ⟨hx, hnot⟩))
    obtain ⟨r_q, hrq_pos, hrq_le, hrq_cov⟩ := hrq_ex
    refine ⟨r_q, hrq_pos, ρ, fun i _ ↦ hρ_mem i, fun y hy ↦ ?_⟩
    have hlt : ‖D.atlas.immersion y - q‖ < r_q := by simpa [mem_ball, dist_eq_norm] using hy.1
    have hmem_Uq := hrq_cov (PunctureFilling.incl φ_rad y)
      (by dsimp only [θ_rad]; rw [PunctureFilling.extend_incl, mem_closedBall, dist_eq_norm]; exact hlt.le.trans hrq_le)
      (by dsimp only [θ_rad]; rwa [PunctureFilling.extend_incl])
    obtain ⟨i, hiFq, u, hu_lt, hu_eq⟩ := Set.mem_iUnion₂.mp hmem_Uq
    have hci : c i = q := (hc_fin q hq).mem_toFinset.mp hiFq
    have hu_ne : u.1 ≠ 0 := fun h0 ↦ by
      have : u = 0 := Subtype.ext h0
      rw [this, PunctureFilling.disc_zero] at hu_eq
      exact PunctureFilling.center_ne_incl i y hu_eq
    have hzP : ((s_end i : ℂ)⁻¹ * u.1) ∈ ball (0 : ℂ) 1 \ {0} := by
      refine ⟨?_, mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hs_pos i).ne')) hu_ne⟩
      rw [mem_ball, dist_zero_right, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hs_pos i).le]
      have hu_lt' : ‖u.1‖ < s_end i / 4 := hu_lt
      calc (s_end i)⁻¹ * ‖u.1‖ < (s_end i)⁻¹ * (s_end i / 4) :=
            mul_lt_mul_of_pos_left hu_lt' (inv_pos.mpr (hs_pos i))
        _ = 1 / 4 := by field_simp [(hs_pos i).ne']
        _ < 1 := by norm_num
    let x_u : P2 := p2ToComplex.symm ((s_end i : ℂ)⁻¹ * u.1)
    have hxu_norm : ‖x_u‖ < 1 / 4 := by
      rw [LinearIsometryEquiv.norm_map, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hs_pos i).le]
      have hu_lt' : ‖u.1‖ < s_end i / 4 := hu_lt
      calc (s_end i)⁻¹ * ‖u.1‖ < (s_end i)⁻¹ * (s_end i / 4) :=
            mul_lt_mul_of_pos_left hu_lt' (inv_pos.mpr (hs_pos i))
        _ = 1 / 4 := by field_simp [(hs_pos i).ne']
    have hxu_ann : x_u ∈ (annulusOpen 0 (1 / 2) : Set P2) :=
      p2_mem_annulusOpen.mpr ⟨norm_pos_iff.mpr (fun h0 ↦ hzP.2 (by
        have := congrArg p2ToComplex h0; simpa [x_u] using this)), by linarith⟩
    obtain ⟨w, hwP, hw_eq⟩ := (hΨ_bij i).surjOn hxu_ann
    refine ⟨i, hci, ⟨w, hwP⟩, hρ_bd i w hwP (by rw [hw_eq]; exact hxu_norm.le), ?_⟩
    apply PunctureFilling.incl_injective
    have h1 : PunctureFilling.incl φ_rad (φ i ⟨w, hwP⟩) = PunctureFilling.disc φ_rad i u := by
      rw [← PunctureFilling.disc_inclusion]
      congr 1; apply Subtype.ext
      change (s_end i : ℂ) * p2ToComplex (Ψ_i i w) = u.1
      rw [hw_eq, p2ToComplex.apply_symm_apply]
      field_simp [Complex.ofReal_ne_zero.mpr (hs_pos i).ne']
    exact h1.trans hu_eq
  exact ⟨ι, φ, c, hφ_emb, hCount, hφ_disj, hφ_atlas, hc_mem, hc_surj, hc_fin,
    hF_data, hend_cover, hscale⟩

end ConformalEnds

end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.Ilmanen1995.BlowupAtlasUnconditionalEnds
public import LeanGeometry.Ilmanen1995.ImmersedChartAreaFormula
public import LeanGeometry.Ilmanen1995.MaterialFiberCounting
public import TauCeti.Analysis.Complex.Beltrami.Chart
public import TauCeti.Analysis.Complex.Beltrami.Transition
public import TauCeti.Analysis.Complex.Conformal.ArgumentPrinciple
public import TauCeti.Analysis.Complex.Conformal.Hurwitz
public import TauCeti.Analysis.PDE.Caccioppoli.Basic
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder
public import TauCeti.Analysis.PDE.Regularity.Harnack
public import TauCeti.Analysis.PDE.Regularity.Smooth
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Harmonic annular potentials and smooth local conformal charts

Toward the conformal uniformization of annular self-shrinker ends from
`BlowupAtlasUnconditionalEnds.lean` (`unconditional_theorem1_punctureFilling`), this module
proves (Sections 1–5b):

1. Pullback metric, Hodge star operator `hodgeACS`, and divergence-form Hodge matrix
   `hodgeMatrix` for smooth immersions `f : EuclideanSpace ℝ (Fin 2) → E`.
2. Quadratic area growth (`setLIntegral_pbAreaDensity_le_mul_sq`) and vanishing logarithmic
   capacity (`dyadic_log_capacity_le`) on punctured-disc ends.
3. Annular flux invariance, radial barriers, Dirichlet potentials, Harnack estimates, and
   compact `C¹` convergence machinery on annuli.
4. Existence of a positive smooth `hodgeMatrix`-harmonic potential `v_lim` on the punctured
   half-disc `annulusOpen 0 (1 / 2)` with constant flux `2 * π`, vanishing on `|x| = 1 / 2`,
   obtained as a locally `C¹`-uniform limit of rescaled Dirichlet potentials
   (`exists_harmonic_potential_on_punctured_disc`).
5. Local `C¹` isothermal coordinate charts via the Beltrami solver
   `TauCeti.Beltrami.exists_isComplexLinear_chart`, upgraded to `C^∞` via weak
   `hodgeMatrix`-harmonicity and interior elliptic smoothness
   (`exists_smooth_isothermal_chart_at`, `exists_smooth_conformal_chart_at`).

Global uniformization `Φ = exp(-v_lim - i ṽ_lim) : A(0, r₀) → 𝔻*` and puncture filling via
`gulliver_removable_puncture` remain for the follow-up stage (`ConformalPunctureFilling.lean`).
-/

namespace LeanGeometry.Ilmanen1995

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti TauCeti.PDE
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix NNReal
  Topology

local notation "Plane" => ℝ × ℝ
local notation "P2" => EuclideanSpace ℝ (Fin 2)
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

/-! ## Section 1: Euclidean plane coordinates, pullback metric, Hodge star, and `J_g` -/

section PullbackMetric

/-- Standard linear isometry equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`. -/
@[expose] public noncomputable def p2ToComplex : P2 ≃ₗᵢ[ℝ] ℂ :=
  LinearIsometryEquiv.symm Complex.orthonormalBasisOneI.repr

/-- Standard continuous linear equivalence `EuclideanSpace ℝ (Fin 2) ≃L[ℝ] Plane`. -/
@[expose] public noncomputable def p2ToPlane : P2 ≃L[ℝ] Plane :=
  p2ToComplex.toContinuousLinearEquiv.trans complexToPlaneCLE

/-- Standard basis vector `e₀ = (1, 0)` in `P2`. -/
@[expose] public noncomputable def p2E0 : P2 := EuclideanSpace.single 0 1

/-- Standard basis vector `e₁ = (0, 1)` in `P2`. -/
@[expose] public noncomputable def p2E1 : P2 := EuclideanSpace.single 1 1

@[simp] private lemma p2ToComplex_apply (x : P2) :
    p2ToComplex x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
  simp [p2ToComplex, Fin.sum_univ_two, Complex.orthonormalBasisOneI, Complex.real_smul]

@[simp] private lemma p2ToComplex_symm_apply_0 (z : ℂ) : (p2ToComplex.symm z) 0 = z.re := by
  simp [p2ToComplex, Complex.orthonormalBasisOneI]

@[simp] private lemma p2ToComplex_symm_apply_1 (z : ℂ) : (p2ToComplex.symm z) 1 = z.im := by
  simp [p2ToComplex, Complex.orthonormalBasisOneI]

@[simp] private lemma p2ToComplex_e0 : p2ToComplex p2E0 = 1 := by
  simp [p2E0]

@[simp] private lemma p2ToComplex_e1 : p2ToComplex p2E1 = Complex.I := by
  simp [p2E1]

@[simp] private lemma p2E0_apply_0 : p2E0 0 = 1 := by simp [p2E0]
@[simp] private lemma p2E0_apply_1 : p2E0 1 = 0 := by simp [p2E0]
@[simp] private lemma p2E1_apply_0 : p2E1 0 = 0 := by simp [p2E1]
@[simp] private lemma p2E1_apply_1 : p2E1 1 = 1 := by simp [p2E1]

private lemma p2_eq_lin_comb (v : P2) : v = v 0 • p2E0 + v 1 • p2E1 := by
  ext i; fin_cases i <;> simp

private lemma p2_inner_eq (v w : P2) : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma p2_norm_sq_eq (v : P2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, p2_inner_eq]; ring

private lemma p2_norm_e0 : ‖p2E0‖ = 1 := by
  have h : ‖p2E0‖ ^ 2 = 1 := by rw [p2_norm_sq_eq]; norm_num
  nlinarith [norm_nonneg p2E0]

private lemma p2_gradient_apply_0 (ψ : P2 → ℝ) (x : P2) :
    (∇ ψ x) 0 = fderiv ℝ ψ x p2E0 := by
  have h : ⟪p2E0, ∇ ψ x⟫_ℝ = fderiv ℝ ψ x p2E0 := inner_gradient_right
  rw [p2_inner_eq, p2E0_apply_0, p2E0_apply_1, one_mul, zero_mul, add_zero] at h
  exact h

private lemma p2_gradient_apply_1 (ψ : P2 → ℝ) (x : P2) :
    (∇ ψ x) 1 = fderiv ℝ ψ x p2E1 := by
  have h : ⟪p2E1, ∇ ψ x⟫_ℝ = fderiv ℝ ψ x p2E1 := inner_gradient_right
  rw [p2_inner_eq, p2E1_apply_0, p2E1_apply_1, zero_mul, one_mul, zero_add] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First pullback metric coefficient `g₁₁(x) = ‖∂₀ f(x)‖²`. -/
@[expose] public noncomputable def pbG11 (f : P2 → E) (x : P2) : ℝ :=
  ‖fderiv ℝ f x p2E0‖ ^ 2

/-- Off-diagonal pullback metric coefficient `g₁₂(x) = ⟪∂₀ f(x), ∂₁ f(x)⟫_ℝ`. -/
@[expose] public noncomputable def pbG12 (f : P2 → E) (x : P2) : ℝ :=
  ⟪fderiv ℝ f x p2E0, fderiv ℝ f x p2E1⟫_ℝ

/-- Second pullback metric coefficient `g₂₂(x) = ‖∂₁ f(x)‖²`. -/
@[expose] public noncomputable def pbG22 (f : P2 → E) (x : P2) : ℝ :=
  ‖fderiv ℝ f x p2E1‖ ^ 2

/-- Determinant of the pullback metric `g₁₁ g₂₂ - g₁₂²`. -/
@[expose] public noncomputable def pbDet (f : P2 → E) (x : P2) : ℝ :=
  pbG11 f x * pbG22 f x - pbG12 f x ^ 2

/-- Area density `√(g₁₁ g₂₂ - g₁₂²)` of the pullback metric. -/
@[expose] public noncomputable def pbAreaDensity (f : P2 → E) (x : P2) : ℝ :=
  Real.sqrt (pbDet f x)

/-- Hodge star / Laplace–Beltrami coefficient matrix
`a = (√det g)⁻¹ [[g₂₂, -g₁₂], [-g₁₂, g₁₁]]`. -/
@[expose] public noncomputable def hodgeMatrix (f : P2 → E) (x : P2) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := pbAreaDensity f x
  ![![pbG22 f x / s, -pbG12 f x / s], ![-pbG12 f x / s, pbG11 f x / s]]

/-- Pullback metric quadratic form equals `‖df(x) v‖²`. -/
private lemma pb_quad_eq_norm_sq (f : P2 → E) (x v : P2) :
    pbG11 f x * v 0 ^ 2 + 2 * pbG12 f x * v 0 * v 1 + pbG22 f x * v 1 ^ 2 =
      ‖fderiv ℝ f x v‖ ^ 2 := by
  have hv : fderiv ℝ f x v = v 0 • fderiv ℝ f x p2E0 + v 1 • fderiv ℝ f x p2E1 := by
    conv_lhs => rw [p2_eq_lin_comb v]
    simp [map_add, map_smul]
  rw [hv, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  simp only [pbG11, pbG12, pbG22]
  ring

private lemma pbDet_pos {f : P2 → E} {x : P2} (hinj : Injective (fderiv ℝ f x)) :
    0 < pbDet f x := by
  have h0_ne : fderiv ℝ f x p2E0 ≠ 0 := by
    intro h0
    have := congrArg (fun v : P2 ↦ v 0) (hinj (h0.trans (map_zero _).symm))
    simp at this
  have h1_ne : fderiv ℝ f x p2E1 ≠ 0 := by
    intro h0
    have := congrArg (fun v : P2 ↦ v 1) (hinj (h0.trans (map_zero _).symm))
    simp at this
  have hli : LinearIndependent ℝ ![fderiv ℝ f x p2E0, fderiv ℝ f x p2E1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : fderiv ℝ f x (c 0 • p2E0 + c 1 • p2E1) = 0 := by
      simpa [Fin.sum_univ_two, map_add, map_smul] using hc
    have hv : c 0 • p2E0 + c 1 • p2E1 = 0 := hinj (hsum.trans (map_zero _).symm)
    intro i; fin_cases i
    · simpa using congrArg (fun v : P2 ↦ v 0) hv
    · simpa using congrArg (fun v : P2 ↦ v 1) hv
  have hcs : pbG12 f x ^ 2 < pbG11 f x * pbG22 f x := by
    simp only [pbG11, pbG12, pbG22]
    have hle := abs_real_inner_le_norm (fderiv ℝ f x p2E0) (fderiv ℝ f x p2E1)
    have hsq : ⟪fderiv ℝ f x p2E0, fderiv ℝ f x p2E1⟫_ℝ ^ 2 ≤
        ‖fderiv ℝ f x p2E0‖ ^ 2 * ‖fderiv ℝ f x p2E1‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hle 2
      simpa [sq_abs, mul_pow] using this
    refine lt_of_le_of_ne hsq fun heq ↦ ?_
    let t : ℝ := ⟪fderiv ℝ f x p2E0, fderiv ℝ f x p2E1⟫_ℝ / ‖fderiv ℝ f x p2E0‖ ^ 2
    have hnorm0 : ‖fderiv ℝ f x p2E1 - t • fderiv ℝ f x p2E0‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
        real_inner_comm (fderiv ℝ f x p2E0) (fderiv ℝ f x p2E1)]
      have hpos : ‖fderiv ℝ f x p2E0‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr h0_ne)).ne'
      dsimp only [t]
      field_simp [hpos]
      linarith
    have hzero : fderiv ℝ f x p2E1 - t • fderiv ℝ f x p2E0 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    have hcomb : (-t) • fderiv ℝ f x p2E0 + (1 : ℝ) • fderiv ℝ f x p2E1 = 0 := by
      rw [neg_smul, one_smul, add_comm, ← sub_eq_add_neg, hzero]
    have h1 := Fintype.linearIndependent_iff.mp hli ![-t, 1] (by simpa [Fin.sum_univ_two] using hcomb) 1
    norm_num at h1
  exact sub_pos.mpr hcs

public lemma pbAreaDensity_pos {f : P2 → E} {x : P2} (hinj : Injective (fderiv ℝ f x)) :
    0 < pbAreaDensity f x :=
  Real.sqrt_pos.mpr (pbDet_pos hinj)

private lemma pbG11_pos {f : P2 → E} {x : P2} (hinj : Injective (fderiv ℝ f x)) :
    0 < pbG11 f x := by
  have h0 : fderiv ℝ f x p2E0 ≠ 0 := fun h ↦ by
    have := congrArg (fun v : P2 ↦ v 0) (hinj (h.trans (map_zero _).symm)); simp at this
  exact sq_pos_of_pos (norm_pos_iff.mpr h0)

private lemma pbG22_pos {f : P2 → E} {x : P2} (hinj : Injective (fderiv ℝ f x)) :
    0 < pbG22 f x := by
  have h1 : fderiv ℝ f x p2E1 ≠ 0 := fun h ↦ by
    have := congrArg (fun v : P2 ↦ v 1) (hinj (h.trans (map_zero _).symm)); simp at this
  exact sq_pos_of_pos (norm_pos_iff.mpr h1)

public lemma hodgeMatrix_isSymm (f : P2 → E) (x : P2) : (hodgeMatrix f x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

public lemma hodgeMatrix_det_eq_one {f : P2 → E} {x : P2} (hinj : Injective (fderiv ℝ f x)) :
    (hodgeMatrix f x).det = 1 := by
  have hdet : 0 < pbDet f x := pbDet_pos hinj
  have hs : pbAreaDensity f x ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  rw [Matrix.det_fin_two]
  simp only [hodgeMatrix, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : pbAreaDensity f x ^ 2 = pbDet f x := Real.sq_sqrt hdet.le
  field_simp [hs]
  rw [hsq]
  simp only [pbDet]; ring

public lemma hodgeMatrix_quad_eq (f : P2 → E) (x : P2) (ξ : P2) :
    dotProduct ξ.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) =
      (pbG22 f x * ξ 0 ^ 2 - 2 * pbG12 f x * ξ 0 * ξ 1 + pbG11 f x * ξ 1 ^ 2) /
        pbAreaDensity f x := by
  simp only [dotProduct, Matrix.mulVec, hodgeMatrix, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

public lemma hodgeMatrix_quad_pos {f : P2 → E} {x : P2} (hinj : Injective (fderiv ℝ f x))
    {ξ : P2} (hξ : ξ ≠ 0) :
    0 < dotProduct ξ.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) := by
  rw [hodgeMatrix_quad_eq]
  refine div_pos ?_ (pbAreaDensity_pos hinj)
  have heq : pbG22 f x * ξ 0 ^ 2 - 2 * pbG12 f x * ξ 0 * ξ 1 + pbG11 f x * ξ 1 ^ 2 =
      ‖fderiv ℝ f x (ξ 1 • p2E0 - ξ 0 • p2E1)‖ ^ 2 := by
    have h1 := pb_quad_eq_norm_sq f x (ξ 1 • p2E0 - ξ 0 • p2E1)
    have hc0 : (ξ 1 • p2E0 - ξ 0 • p2E1) 0 = ξ 1 := by simp
    have hc1 : (ξ 1 • p2E0 - ξ 0 • p2E1) 1 = -ξ 0 := by simp
    rw [hc0, hc1] at h1
    linarith
  rw [heq]
  have hne : ξ 1 • p2E0 - ξ 0 • p2E1 ≠ 0 := by
    intro h0
    apply hξ; ext i; fin_cases i
    · have := congrArg (fun v : P2 ↦ v 1) h0; simp at this; exact this
    · have := congrArg (fun v : P2 ↦ v 0) h0; simp at this; exact this
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hne (hinj (h.trans (map_zero _).symm)))

/-- Smoothness of the pullback metric coefficients and Hodge star matrix on an open set where
`f` is a `C^∞` immersion. -/
public lemma contDiffOn_pb_and_hodgeMatrix {f : P2 → E} {U : Set P2}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (himm : ∀ x ∈ U, Injective (fderiv ℝ f x)) :
    ContDiffOn ℝ ∞ (pbG11 f) U ∧
    ContDiffOn ℝ ∞ (pbG12 f) U ∧
    ContDiffOn ℝ ∞ (pbG22 f) U ∧
    ContDiffOn ℝ ∞ (pbDet f) U ∧
    ContDiffOn ℝ ∞ (pbAreaDensity f) U ∧
    (∀ i j, ContDiffOn ℝ ∞ (fun x ↦ hodgeMatrix f x i j) U) := by
  have hDf : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hd0 : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ f x p2E0) U :=
    (ContinuousLinearMap.apply ℝ E p2E0).contDiff.comp_contDiffOn hDf
  have hd1 : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ f x p2E1) U :=
    (ContinuousLinearMap.apply ℝ E p2E1).contDiff.comp_contDiffOn hDf
  have hg11 : ContDiffOn ℝ ∞ (pbG11 f) U :=
    (hd0.inner ℝ hd0).congr fun x _ ↦ (real_inner_self_eq_norm_sq _).symm
  have hg12 : ContDiffOn ℝ ∞ (pbG12 f) U := hd0.inner ℝ hd1
  have hg22 : ContDiffOn ℝ ∞ (pbG22 f) U :=
    (hd1.inner ℝ hd1).congr fun x _ ↦ (real_inner_self_eq_norm_sq _).symm
  have hdet : ContDiffOn ℝ ∞ (pbDet f) U := (hg11.mul hg22).sub (hg12.pow 2)
  have hsqrt : ContDiffOn ℝ ∞ (pbAreaDensity f) U :=
    fun x hx ↦ (Real.contDiffAt_sqrt (pbDet_pos (himm x hx)).ne').comp_contDiffWithinAt x (hdet x hx)
  have hne : ∀ x ∈ U, pbAreaDensity f x ≠ 0 := fun x hx ↦ (pbAreaDensity_pos (himm x hx)).ne'
  refine ⟨hg11, hg12, hg22, hdet, hsqrt, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [hodgeMatrix]
  · exact hg22.div hsqrt hne
  · exact hg12.neg.div hsqrt hne
  · exact hg12.neg.div hsqrt hne
  · exact hg11.div hsqrt hne

/-- Uniform ellipticity of `hodgeMatrix f` on any compact subset `K ⊆ U` of a `C^∞` immersion. -/
public lemma exists_uniformlyEllipticOn_hodgeMatrix_of_isCompact
    {f : P2 → E} {U K : Set P2} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (himm : ∀ x ∈ U, Injective (fderiv ℝ f x)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ lam Lam : ℝ, UniformlyEllipticOn K (hodgeMatrix f) lam Lam := by
  by_cases hKne : K.Nonempty
  · have hsm := (contDiffOn_pb_and_hodgeMatrix hU hf himm).2.2.2.2.2
    let φ : P2 × P2 → ℝ := fun p ↦ dotProduct p.2.ofLp (hodgeMatrix f p.1 *ᵥ p.2.ofLp)
    have hφ_cont : ContinuousOn φ (K ×ˢ Metric.sphere (0 : P2) 1) := by
      have hterm (i j : Fin 2) :
          ContinuousOn (fun p : P2 × P2 ↦ p.2 i * hodgeMatrix f p.1 i j * p.2 j)
            (K ×ˢ Metric.sphere (0 : P2) 1) :=
        (((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn.mul
          (((hsm i j).continuousOn.mono hKU).comp continuous_fst.continuousOn
            (fun (p : P2 × P2) (hp : p ∈ K ×ˢ Metric.sphere (0 : P2) 1) ↦ hp.1))).mul
          ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
      have hsum : ContinuousOn (fun p : P2 × P2 ↦
          (p.2 0 * hodgeMatrix f p.1 0 0 * p.2 0 + p.2 0 * hodgeMatrix f p.1 0 1 * p.2 1) +
          (p.2 1 * hodgeMatrix f p.1 1 0 * p.2 0 + p.2 1 * hodgeMatrix f p.1 1 1 * p.2 1))
          (K ×ˢ Metric.sphere (0 : P2) 1) :=
        ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
      refine hsum.congr fun p _ ↦ ?_
      simp [φ, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    have hS_ne : (Metric.sphere (0 : P2) 1).Nonempty := ⟨p2E0, by simp [p2_norm_e0]⟩
    have hKS_comp : IsCompact (K ×ˢ Metric.sphere (0 : P2) 1) :=
      hK.prod (isCompact_sphere 0 1)
    obtain ⟨pmin, hpmin, hmin⟩ := hKS_comp.exists_isMinOn (hKne.prod hS_ne) hφ_cont
    obtain ⟨pmax, hpmax, hmax⟩ := hKS_comp.exists_isMaxOn (hKne.prod hS_ne) hφ_cont
    have hξmin_ne : pmin.2 ≠ 0 := by
      intro h0; have := hpmin.2; simp [h0] at this
    have hlam_pos : 0 < φ pmin := hodgeMatrix_quad_pos (himm pmin.1 (hKU hpmin.1)) hξmin_ne
    have hlam_le_Lam : φ pmin ≤ φ pmax := hmin hpmax
    have hnorm_hom : ∀ x ∈ K, ∀ ξ : P2,
        φ pmin * ‖ξ‖ ^ 2 ≤ dotProduct ξ.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) ∧
        dotProduct ξ.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) ≤ φ pmax * ‖ξ‖ ^ 2 := by
      intro x hx ξ
      by_cases hξ : ξ = 0
      · simp [hξ]
      · have hn_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        let u : P2 := ‖ξ‖⁻¹ • ξ
        have hu_mem : (x, u) ∈ K ×ˢ Metric.sphere (0 : P2) 1 :=
          ⟨hx, by simp [u, norm_smul, inv_mul_cancel₀ hn_pos.ne']⟩
        have hlo : φ pmin ≤ φ (x, u) := hmin hu_mem
        have hhi : φ (x, u) ≤ φ pmax := hmax hu_mem
        have hscale : dotProduct ξ.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) = ‖ξ‖ ^ 2 * φ (x, u) := by
          change dotProduct ξ.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) =
            ‖ξ‖ ^ 2 * dotProduct (‖ξ‖⁻¹ • ξ.ofLp) (hodgeMatrix f x *ᵥ (‖ξ‖⁻¹ • ξ.ofLp))
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          field_simp [hn_pos.ne']
        rw [hscale]
        exact ⟨by nlinarith, by nlinarith⟩
    refine ⟨φ pmin, φ pmax, (uniformlyEllipticOn_iff).mpr ⟨hlam_pos, hlam_le_Lam, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩
    · simpa [Matrix.toQuadraticForm'_apply] using (hnorm_hom x hx ξ).1
    · have hsym := hodgeMatrix_isSymm f x
      have hQ (v : P2) : 0 ≤ dotProduct v.ofLp (hodgeMatrix f x *ᵥ v.ofLp) :=
        (by positivity : 0 ≤ φ pmin * ‖v‖ ^ 2).trans (hnorm_hom x hx v).1
      have hcs : |dotProduct η.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp)| ≤
          Real.sqrt (dotProduct η.ofLp (hodgeMatrix f x *ᵥ η.ofLp)) *
            Real.sqrt (dotProduct ξ.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp)) := by
        have hsym_eq : dotProduct ξ.ofLp (hodgeMatrix f x *ᵥ η.ofLp) =
            dotProduct η.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) := by
          calc dotProduct ξ.ofLp (hodgeMatrix f x *ᵥ η.ofLp)
              = dotProduct (ξ.ofLp ᵥ* hodgeMatrix f x) η.ofLp := by
                rw [Matrix.dotProduct_mulVec]
            _ = dotProduct ((hodgeMatrix f x)ᵀ *ᵥ ξ.ofLp) η.ofLp := by
                rw [Matrix.mulVec_transpose]
            _ = dotProduct (hodgeMatrix f x *ᵥ ξ.ofLp) η.ofLp := by rw [hsym.eq]
            _ = dotProduct η.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) := dotProduct_comm _ _
        by_cases hA : dotProduct ξ.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) = 0
        · have h0 : ∀ t : ℝ, 0 ≤ dotProduct η.ofLp (hodgeMatrix f x *ᵥ η.ofLp) +
              2 * t * dotProduct η.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) := fun t ↦ by
            have h := hQ (η + t • ξ)
            change 0 ≤ dotProduct (η.ofLp + t • ξ.ofLp) (hodgeMatrix f x *ᵥ (η.ofLp + t • ξ.ofLp)) at h
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
              dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym_eq, hA] at h
            linarith
          have hb0 : dotProduct η.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) = 0 := by
            by_contra hb
            have h := h0 (-(dotProduct η.ofLp (hodgeMatrix f x *ᵥ η.ofLp) + 1) /
              (2 * dotProduct η.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp)))
            field_simp [hb] at h
            linarith
          rw [hb0, abs_zero]; positivity
        · have hAp : 0 < dotProduct ξ.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) :=
            lt_of_le_of_ne (hQ ξ) (Ne.symm hA)
          let t : ℝ := -dotProduct η.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) /
            dotProduct ξ.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp)
          have hdisc := hQ (η + t • ξ)
          change 0 ≤ dotProduct (η.ofLp + t • ξ.ofLp) (hodgeMatrix f x *ᵥ (η.ofLp + t • ξ.ofLp)) at hdisc
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym_eq] at hdisc
          dsimp only [t] at hdisc
          have hsq : dotProduct η.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) ^ 2 ≤
              dotProduct η.ofLp (hodgeMatrix f x *ᵥ η.ofLp) *
                dotProduct ξ.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp) := by
            have hmul := mul_le_mul_of_nonneg_right hdisc hAp.le
            field_simp [hAp.ne'] at hmul
            linarith
          rw [← Real.sqrt_mul (hQ η)]
          exact (Real.le_sqrt (abs_nonneg _) (mul_nonneg (hQ η) (hQ ξ))).mpr
            (by simpa [sq_abs] using hsq)
      have h1 := (Real.sqrt_le_sqrt (hnorm_hom x hx η).2).trans_eq
        (by rw [Real.sqrt_mul (hlam_pos.le.trans hlam_le_Lam), Real.sqrt_sq (norm_nonneg η)])
      have h2 := (Real.sqrt_le_sqrt (hnorm_hom x hx ξ).2).trans_eq
        (by rw [Real.sqrt_mul (hlam_pos.le.trans hlam_le_Lam), Real.sqrt_sq (norm_nonneg ξ)])
      exact hcs.trans (by
        calc Real.sqrt (dotProduct η.ofLp (hodgeMatrix f x *ᵥ η.ofLp)) *
                Real.sqrt (dotProduct ξ.ofLp (hodgeMatrix f x *ᵥ ξ.ofLp))
            ≤ (Real.sqrt (φ pmax) * ‖η‖) * (Real.sqrt (φ pmax) * ‖ξ‖) := by gcongr
          _ = (Real.sqrt (φ pmax) * Real.sqrt (φ pmax)) * ‖η‖ * ‖ξ‖ := by ring
          _ = φ pmax * ‖η‖ * ‖ξ‖ := by
              rw [Real.mul_self_sqrt (hlam_pos.le.trans hlam_le_Lam)])
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨1, 1, (uniformlyEllipticOn_iff).mpr ⟨by norm_num, le_rfl, fun _ h ↦ h.elim⟩⟩

/-- **Isometric-immersion energy bound for radial functions**:
If `f : P2 → E` is differentiable with injective differential at `x`, `f x ≠ c`, and
`ψ = h ∘ (fun y ↦ ‖f y - c‖)` with `h : ℝ → ℝ` differentiable at `‖f x - c‖`, then
`⟪∇ ψ x, (hodgeMatrix f x) *ᵥ (∇ ψ x)⟫ ≤ (deriv h ‖f x - c‖)² * √det g(x)`. -/
private lemma hodgeMatrix_quad_radial_le {f : P2 → E} {c : E} {h : ℝ → ℝ} {x : P2}
    (hf : DifferentiableAt ℝ f x) (hinj : Injective (fderiv ℝ f x))
    (hne : f x ≠ c) (hh : DifferentiableAt ℝ h ‖f x - c‖) :
    let gψ : P2 := ∇ (fun y : P2 ↦ h ‖f y - c‖) x
    dotProduct gψ.ofLp (hodgeMatrix f x *ᵥ gψ.ofLp) ≤
      deriv h ‖f x - c‖ ^ 2 * pbAreaDensity f x := by
  intro gψ
  have hρ_pos : 0 < ‖f x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let n : E := ‖f x - c‖⁻¹ • (f x - c)
  have hn_norm : ‖n‖ = 1 := by
    simp [n, norm_smul, inv_mul_cancel₀ hρ_pos.ne']
  have hnorm_at : HasFDerivAt (fun w : E ↦ ‖w‖) (‖f x - c‖⁻¹ • innerSL ℝ (f x - c)) (f x - c) := by
    have hsq := (hasFDerivAt_id (f x - c)).inner ℝ (hasFDerivAt_id (f x - c))
    have hsqrt : HasFDerivAt (fun w : E ↦ Real.sqrt ⟪id w, id w⟫_ℝ) _ (f x - c) :=
      (Real.hasDerivAt_sqrt (by simpa [real_inner_self_eq_norm_sq] using (sq_pos_of_pos hρ_pos).ne')).comp_hasFDerivAt
        (f x - c) hsq
    have heq : (fun w : E ↦ Real.sqrt ⟪id w, id w⟫_ℝ) = fun w : E ↦ ‖w‖ := by
      ext w; simp [Real.sqrt_sq (norm_nonneg w)]
    rw [heq] at hsqrt
    convert hsqrt using 1
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, innerSL_apply_apply, fderivInnerCLM_apply,
      smul_eq_mul, id_eq, real_inner_self_eq_norm_sq, Real.sqrt_sq hρ_pos.le,
      real_inner_comm w (f x - c), ContinuousLinearMap.id_apply]
    ring
  have hρ_has : HasFDerivAt (fun y : P2 ↦ ‖f y - c‖)
      ((‖f x - c‖⁻¹ • innerSL ℝ (f x - c)).comp (fderiv ℝ f x)) x :=
    hnorm_at.comp x (hf.hasFDerivAt.sub_const c)
  have hψ_fd : ∀ v : P2, fderiv ℝ (fun y : P2 ↦ h ‖f y - c‖) x v =
      deriv h ‖f x - c‖ * ⟪n, fderiv ℝ f x v⟫_ℝ := by
    intro v
    have hcomp : HasFDerivAt (fun y : P2 ↦ h ‖f y - c‖)
        (deriv h ‖f x - c‖ • ((‖f x - c‖⁻¹ • innerSL ℝ (f x - c)).comp (fderiv ℝ f x))) x :=
      hh.hasDerivAt.comp_hasFDerivAt x hρ_has
    rw [hcomp.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, n, real_inner_smul_left]
  let α0 : ℝ := ⟪n, fderiv ℝ f x p2E0⟫_ℝ
  let α1 : ℝ := ⟪n, fderiv ℝ f x p2E1⟫_ℝ
  have hg0 : gψ 0 = deriv h ‖f x - c‖ * α0 := by
    change (∇ (fun y : P2 ↦ h ‖f y - c‖) x) 0 = _
    rw [p2_gradient_apply_0, hψ_fd]
  have hg1 : gψ 1 = deriv h ‖f x - c‖ * α1 := by
    change (∇ (fun y : P2 ↦ h ‖f y - c‖) x) 1 = _
    rw [p2_gradient_apply_1, hψ_fd]
  have hdet : 0 < pbDet f x := pbDet_pos hinj
  have hs : 0 < pbAreaDensity f x := Real.sqrt_pos.mpr hdet
  have hproj : pbG22 f x * α0 ^ 2 - 2 * pbG12 f x * α0 * α1 + pbG11 f x * α1 ^ 2 ≤ pbDet f x := by
    let Q := pbG22 f x * α0 ^ 2 - 2 * pbG12 f x * α0 * α1 + pbG11 f x * α1 ^ 2
    let w : P2 := (pbG22 f x * α0 - pbG12 f x * α1) • p2E0 +
      (-pbG12 f x * α0 + pbG11 f x * α1) • p2E1
    have hinner_w : ⟪n, fderiv ℝ f x w⟫_ℝ = Q := by
      dsimp only [w, Q]
      rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    have hnorm_w : ‖fderiv ℝ f x w‖ ^ 2 = pbDet f x * Q := by
      rw [← pb_quad_eq_norm_sq]
      have hw0 : w 0 = pbG22 f x * α0 - pbG12 f x * α1 := by simp [w]
      have hw1 : w 1 = -pbG12 f x * α0 + pbG11 f x * α1 := by simp [w]
      rw [hw0, hw1]; dsimp only [pbDet, Q]; ring
    have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm n (fderiv ℝ f x w)) 2
    rw [sq_abs, mul_pow, hn_norm, one_pow, one_mul, hinner_w, hnorm_w] at hcs
    have hQ_nn : 0 ≤ Q := by
      have : 0 ≤ pbDet f x * Q := hnorm_w ▸ sq_nonneg _
      nlinarith
    by_cases hQ0 : Q = 0
    · linarith
    · nlinarith [lt_of_le_of_ne hQ_nn (Ne.symm hQ0)]
  rw [hodgeMatrix_quad_eq, hg0, hg1]
  have hsq : pbDet f x / pbAreaDensity f x = pbAreaDensity f x := by
    rw [div_eq_iff hs.ne', ← sq, pbAreaDensity, Real.sq_sqrt hdet.le]
  calc (pbG22 f x * (deriv h ‖f x - c‖ * α0) ^ 2 -
          2 * pbG12 f x * (deriv h ‖f x - c‖ * α0) * (deriv h ‖f x - c‖ * α1) +
          pbG11 f x * (deriv h ‖f x - c‖ * α1) ^ 2) / pbAreaDensity f x
      = deriv h ‖f x - c‖ ^ 2 *
          ((pbG22 f x * α0 ^ 2 - 2 * pbG12 f x * α0 * α1 + pbG11 f x * α1 ^ 2) /
            pbAreaDensity f x) := by ring
    _ ≤ deriv h ‖f x - c‖ ^ 2 * (pbDet f x / pbAreaDensity f x) := by gcongr
    _ = deriv h ‖f x - c‖ ^ 2 * pbAreaDensity f x := by rw [hsq]

/-- The 90° positive rotation `J_g : ℂ →L[ℝ] ℂ` for the pullback metric `g = f* g_E`,
transported through `p2ToComplex`. In the standard basis `(1, I)`, its matrix is
`(√det g)⁻¹ [[-g₁₂, -g₂₂], [g₁₁, g₁₂]]`. -/
@[expose] public noncomputable def hodgeACS (f : P2 → E) (x : P2) : ℂ →L[ℝ] ℂ :=
  let s := pbAreaDensity f x
  let a11 := pbG22 f x / s
  let a12 := -pbG12 f x / s
  let a22 := pbG11 f x / s
  Complex.reCLM.smulRight ((a12 : ℂ) + (a22 : ℂ) * Complex.I) +
    Complex.imCLM.smulRight ((-a11 : ℂ) - (a12 : ℂ) * Complex.I)

public lemma hodgeACS_apply_one (f : P2 → E) (x : P2) :
    hodgeACS f x 1 = ((-pbG12 f x / pbAreaDensity f x : ℝ) : ℂ) +
      ((pbG11 f x / pbAreaDensity f x : ℝ) : ℂ) * Complex.I := by
  simp [hodgeACS]

public lemma hodgeACS_apply_I (f : P2 → E) (x : P2) :
    hodgeACS f x Complex.I = ((-pbG22 f x / pbAreaDensity f x : ℝ) : ℂ) +
      ((pbG12 f x / pbAreaDensity f x : ℝ) : ℂ) * Complex.I := by
  simp [hodgeACS]; ring

public lemma hodgeACS_sq {f : P2 → E} {x : P2} (hinj : Injective (fderiv ℝ f x)) (v : ℂ) :
    hodgeACS f x (hodgeACS f x v) = -v := by
  have hdet : 0 < pbDet f x := pbDet_pos hinj
  have hs : pbAreaDensity f x ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  have hsq : pbAreaDensity f x ^ 2 = pbG11 f x * pbG22 f x - pbG12 f x ^ 2 :=
    Real.sq_sqrt hdet.le
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  have h1 : hodgeACS f x (hodgeACS f x 1) = -1 := by
    rw [hodgeACS_apply_one,
      show ((-pbG12 f x / pbAreaDensity f x : ℝ) : ℂ) +
          ((pbG11 f x / pbAreaDensity f x : ℝ) : ℂ) * Complex.I =
        (-pbG12 f x / pbAreaDensity f x : ℝ) • (1 : ℂ) +
          (pbG11 f x / pbAreaDensity f x : ℝ) • Complex.I by simp [Complex.real_smul],
      map_add, map_smul, map_smul, hodgeACS_apply_one, hodgeACS_apply_I]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.one_re, mul_zero,
        sub_zero, mul_one, zero_mul, add_zero]
      field_simp [hs]; nlinarith [hsq]
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_im, Complex.one_im, mul_zero,
        add_zero, mul_one, zero_mul, neg_zero]
      field_simp [hs]; ring
  have hI : hodgeACS f x (hodgeACS f x Complex.I) = -Complex.I := by
    rw [hodgeACS_apply_I,
      show ((-pbG22 f x / pbAreaDensity f x : ℝ) : ℂ) +
          ((pbG12 f x / pbAreaDensity f x : ℝ) : ℂ) * Complex.I =
        (-pbG22 f x / pbAreaDensity f x : ℝ) • (1 : ℂ) +
          (pbG12 f x / pbAreaDensity f x : ℝ) • Complex.I by simp [Complex.real_smul],
      map_add, map_smul, map_smul, hodgeACS_apply_one, hodgeACS_apply_I]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, mul_zero, sub_zero,
        mul_one, zero_mul, add_zero, neg_zero]
      field_simp [hs]; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_im, mul_zero, add_zero,
        mul_one, zero_mul]
      field_simp [hs]; nlinarith [hsq]
  rw [hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, hI]; module

/-- **Conformality from `J_g`-complex-linearity**:
If `L : ℂ ≃L[ℝ] ℂ` satisfies `L (J_g v) = I * L v`,
then `df ∘ p2ToComplex.symm ∘ L.symm` is conformal. -/
public lemma conformal_of_intertwines_hodgeACS {f : P2 → E} {x : P2} {L : ℂ ≃L[ℝ] ℂ}
    (hinj : Injective (fderiv ℝ f x))
    (hJ : ∀ v : ℂ, L (hodgeACS f x v) = Complex.I * L v) :
    let df := (fderiv ℝ f x).comp (p2ToComplex.symm.toContinuousLinearMap.comp L.symm.toContinuousLinearMap)
    ‖df 1‖ = ‖df Complex.I‖ ∧ ⟪df 1, df Complex.I⟫_ℝ = 0 := by
  intro df
  have hLI : L.symm Complex.I = hodgeACS f x (L.symm 1) :=
    L.injective (by simp [hJ])
  have hdet : 0 < pbDet f x := pbDet_pos hinj
  have hs : pbAreaDensity f x ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  have hsq : pbAreaDensity f x ^ 2 = pbG11 f x * pbG22 f x - pbG12 f x ^ 2 :=
    Real.sq_sqrt hdet.le
  set u := L.symm 1
  have hu : u = (u.re : ℝ) • (1 : ℂ) + (u.im : ℝ) • Complex.I := by apply Complex.ext <;> simp
  have hJu : hodgeACS f x u =
      ((-pbG12 f x * u.re - pbG22 f x * u.im) / pbAreaDensity f x : ℝ) • (1 : ℂ) +
      ((pbG11 f x * u.re + pbG12 f x * u.im) / pbAreaDensity f x : ℝ) • Complex.I := by
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul, hodgeACS_apply_one, hodgeACS_apply_I]
    apply Complex.ext <;> simp [Complex.real_smul] <;> ring
  have hsym_p (z : ℂ) : p2ToComplex.symm z = z.re • p2E0 + z.im • p2E1 := by
    ext i; fin_cases i <;> simp
  have h1re : (hodgeACS f x u).re = (-pbG12 f x * u.re - pbG22 f x * u.im) / pbAreaDensity f x := by
    rw [hJu]; simp [Complex.real_smul]
  have h1im : (hodgeACS f x u).im = (pbG11 f x * u.re + pbG12 f x * u.im) / pbAreaDensity f x := by
    rw [hJu]; simp [Complex.real_smul]
  have hnorm_eq : ‖df 1‖ ^ 2 = ‖df Complex.I‖ ^ 2 := by
    change ‖fderiv ℝ f x (p2ToComplex.symm u)‖ ^ 2 =
      ‖fderiv ℝ f x (p2ToComplex.symm (L.symm Complex.I))‖ ^ 2
    rw [hLI, ← pb_quad_eq_norm_sq, ← pb_quad_eq_norm_sq]
    simp only [p2ToComplex_symm_apply_0, p2ToComplex_symm_apply_1, h1re, h1im]
    field_simp [hs]
    have hdiff :
        (u.re * (pbG11 f x * u.re + 2 * pbG12 f x * u.im) + u.im ^ 2 * pbG22 f x) *
            pbAreaDensity f x ^ 2 -
          ((-(u.re * pbG12 f x) - u.im * pbG22 f x) *
              (pbG11 f x * (-(u.re * pbG12 f x) - u.im * pbG22 f x) +
                2 * pbG12 f x * (pbG11 f x * u.re + pbG12 f x * u.im)) +
            pbG22 f x * (pbG11 f x * u.re + pbG12 f x * u.im) ^ 2) = 0 := by
      rw [hsq]; ring
    linarith
  have horth : ⟪df 1, df Complex.I⟫_ℝ = 0 := by
    change ⟪fderiv ℝ f x (p2ToComplex.symm u), fderiv ℝ f x (p2ToComplex.symm (L.symm Complex.I))⟫_ℝ = 0
    rw [hLI, hsym_p u, hsym_p (hodgeACS f x u), h1re, h1im]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (fderiv ℝ f x p2E0) (fderiv ℝ f x p2E1)]
    change (-pbG12 f x * u.re - pbG22 f x * u.im) / pbAreaDensity f x * (u.re * pbG11 f x) +
        (-pbG12 f x * u.re - pbG22 f x * u.im) / pbAreaDensity f x * (u.im * pbG12 f x) +
      ((pbG11 f x * u.re + pbG12 f x * u.im) / pbAreaDensity f x * (u.re * pbG12 f x) +
        (pbG11 f x * u.re + pbG12 f x * u.im) / pbAreaDensity f x * (u.im * pbG22 f x)) = 0
    field_simp [hs]; ring
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_eq, horth⟩

/-- **Cauchy–Riemann equation for the harmonic conjugate 1-form**:
If `u, θ : P2 → ℝ` are differentiable at `x` with
`∂₀ θ = -(a ∇u)₁` and `∂₁ θ = (a ∇u)₀` (where `a = hodgeMatrix f x`),
then `w := fun z ↦ (u (p2ToComplex.symm z) : ℂ) + (θ (p2ToComplex.symm z) : ℂ) * I`
satisfies `dw(J_g v) = I * dw(v)` for all `v : ℂ`. -/
public lemma intertwines_hodgeACS_of_hodge_dual {f : P2 → E} {u θ : P2 → ℝ} {x : P2}
    (hinj : Injective (fderiv ℝ f x))
    (hu : DifferentiableAt ℝ u x) (hθ : DifferentiableAt ℝ θ x)
    (hd0 : fderiv ℝ θ x p2E0 = -(hodgeMatrix f x *ᵥ (∇ u x).ofLp) 1)
    (hd1 : fderiv ℝ θ x p2E1 = (hodgeMatrix f x *ᵥ (∇ u x).ofLp) 0) :
    let w : ℂ → ℂ := fun z ↦ (u (p2ToComplex.symm z) : ℂ) + (θ (p2ToComplex.symm z) : ℂ) * Complex.I
    ∀ v : ℂ, fderiv ℝ w (p2ToComplex x) (hodgeACS f x v) =
      Complex.I * fderiv ℝ w (p2ToComplex x) v := by
  intro w
  have hw_fd : ∀ v : ℂ, fderiv ℝ w (p2ToComplex x) v =
      (fderiv ℝ u x (p2ToComplex.symm v) : ℂ) +
        (fderiv ℝ θ x (p2ToComplex.symm v) : ℂ) * Complex.I := by
    intro v
    have hux : HasFDerivAt u (fderiv ℝ u x) (p2ToComplex.symm (p2ToComplex x)) := by
      rw [p2ToComplex.symm_apply_apply]; exact hu.hasFDerivAt
    have hθx : HasFDerivAt θ (fderiv ℝ θ x) (p2ToComplex.symm (p2ToComplex x)) := by
      rw [p2ToComplex.symm_apply_apply]; exact hθ.hasFDerivAt
    have hdu : HasFDerivAt (fun z : ℂ ↦ (u (p2ToComplex.symm z) : ℂ))
        (Complex.ofRealCLM.comp ((fderiv ℝ u x).comp p2ToComplex.symm.toContinuousLinearMap))
        (p2ToComplex x) :=
      Complex.ofRealCLM.hasFDerivAt.comp (p2ToComplex x)
        (hux.comp (p2ToComplex x) p2ToComplex.symm.toContinuousLinearMap.hasFDerivAt)
    have hdθ : HasFDerivAt (fun z : ℂ ↦ (θ (p2ToComplex.symm z) : ℝ) • Complex.I)
        (((fderiv ℝ θ x).comp p2ToComplex.symm.toContinuousLinearMap).smulRight Complex.I)
        (p2ToComplex x) :=
      (hθx.comp (p2ToComplex x) p2ToComplex.symm.toContinuousLinearMap.hasFDerivAt).smul_const Complex.I
    let Lsum : ℂ →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp ((fderiv ℝ u x).comp p2ToComplex.symm.toContinuousLinearMap) +
      ((fderiv ℝ θ x).comp p2ToComplex.symm.toContinuousLinearMap).smulRight Complex.I
    have hsum : HasFDerivAt w Lsum (p2ToComplex x) := by
      have heq : w = fun z ↦ (u (p2ToComplex.symm z) : ℂ) + (θ (p2ToComplex.symm z) : ℝ) • Complex.I := by
        ext z; simp [w, Complex.real_smul]
      rw [heq]
      exact hdu.add hdθ
    have := DFunLike.congr_fun hsum.fderiv v
    simpa [Lsum, Complex.real_smul] using this
  have hdet_a := hodgeMatrix_det_eq_one hinj
  have hsym : hodgeMatrix f x 1 0 = hodgeMatrix f x 0 1 := by
    simp [hodgeMatrix]
  have hdet_eq : hodgeMatrix f x 0 0 * hodgeMatrix f x 1 1 -
      hodgeMatrix f x 0 1 * hodgeMatrix f x 0 1 = 1 := by
    rw [Matrix.det_fin_two, hsym] at hdet_a; exact hdet_a
  have hJ0 : p2ToComplex.symm (hodgeACS f x 1) =
      hodgeMatrix f x 0 1 • p2E0 + hodgeMatrix f x 1 1 • p2E1 := by
    ext i; fin_cases i <;> simp [hodgeACS_apply_one, hodgeMatrix]
  have hJ1 : p2ToComplex.symm (hodgeACS f x Complex.I) =
      (-hodgeMatrix f x 0 0) • p2E0 + (-hodgeMatrix f x 0 1) • p2E1 := by
    ext i; fin_cases i <;> simp [hodgeACS_apply_I, hodgeMatrix] <;> ring
  have hcheck1 : fderiv ℝ w (p2ToComplex x) (hodgeACS f x 1) =
      Complex.I * fderiv ℝ w (p2ToComplex x) 1 := by
    rw [hw_fd, hw_fd, hJ0, show p2ToComplex.symm 1 = p2E0 by ext i; fin_cases i <;> simp]
    simp only [map_add, map_smul, smul_eq_mul, hd0, hd1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      p2_gradient_apply_0, p2_gradient_apply_1, hsym]
    apply Complex.ext
    · simp
    · simp; linear_combination fderiv ℝ u x p2E0 * hdet_eq
  have hcheckI : fderiv ℝ w (p2ToComplex x) (hodgeACS f x Complex.I) =
      Complex.I * fderiv ℝ w (p2ToComplex x) Complex.I := by
    rw [hw_fd, hw_fd, hJ1, show p2ToComplex.symm Complex.I = p2E1 by ext i; fin_cases i <;> simp]
    simp only [map_add, map_smul, smul_eq_mul, hd0, hd1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      p2_gradient_apply_0, p2_gradient_apply_1, hsym]
    apply Complex.ext
    · simp; ring
    · simp; linear_combination fderiv ℝ u x p2E1 * hdet_eq
  intro v
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by apply Complex.ext <;> simp
  rw [hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    map_add, map_smul, map_smul, hcheck1, hcheckI]
  simp only [Complex.real_smul]; ring

/-- Package `hodgeACS f x` as a `TauCeti.AlmostComplexStructure ℂ` when `df(x)` is injective. -/
private noncomputable def hodgeAlmostComplex (f : P2 → E) (x : P2)
    (hinj : Injective (fderiv ℝ f x)) : AlmostComplexStructure ℂ where
  toLinearMap := (hodgeACS f x).toLinearMap
  square_neg := LinearMap.ext fun v ↦ by
    change hodgeACS f x (hodgeACS f x v) = -v
    exact hodgeACS_sq hinj v

/-- `hodgeAlmostComplex f x` is tamed by `stdComplexSymplecticForm`. -/
private lemma hodgeAlmostComplex_tames {f : P2 → E} {x : P2}
    (hinj : Injective (fderiv ℝ f x)) :
    stdComplexSymplecticForm.Tames (hodgeAlmostComplex f x hinj) := by
  intro v hv
  have hs : 0 < pbAreaDensity f x := pbAreaDensity_pos hinj
  have hv_eq : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by apply Complex.ext <;> simp
  have hJv : hodgeACS f x v =
      ((-pbG12 f x * v.re - pbG22 f x * v.im) / pbAreaDensity f x : ℝ) • (1 : ℂ) +
      ((pbG11 f x * v.re + pbG12 f x * v.im) / pbAreaDensity f x : ℝ) • Complex.I := by
    conv_lhs => rw [hv_eq]
    rw [map_add, map_smul, map_smul, hodgeACS_apply_one, hodgeACS_apply_I]
    apply Complex.ext <;> simp [Complex.real_smul] <;> ring
  have hre : (hodgeACS f x v).re = (-pbG12 f x * v.re - pbG22 f x * v.im) / pbAreaDensity f x := by
    rw [hJv]; simp [Complex.real_smul]
  have him : (hodgeACS f x v).im = (pbG11 f x * v.re + pbG12 f x * v.im) / pbAreaDensity f x := by
    rw [hJv]; simp [Complex.real_smul]
  change 0 < stdComplexSymplecticForm v (hodgeACS f x v)
  rw [stdComplexSymplecticForm_apply, hre, him]
  have hval : v.re * ((pbG11 f x * v.re + pbG12 f x * v.im) / pbAreaDensity f x) -
      v.im * ((-pbG12 f x * v.re - pbG22 f x * v.im) / pbAreaDensity f x) =
      ‖fderiv ℝ f x (p2ToComplex.symm v)‖ ^ 2 / pbAreaDensity f x := by
    rw [← pb_quad_eq_norm_sq]
    simp only [p2ToComplex_symm_apply_0, p2ToComplex_symm_apply_1]
    field_simp [hs.ne']; ring
  rw [hval]
  have hpne : p2ToComplex.symm v ≠ 0 := fun h0 ↦ hv (by simpa using congrArg p2ToComplex h0)
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hpne (hinj (h.trans (map_zero _).symm)))) hs

end PullbackMetric

/-! ## Section 2: Quadratic area bound and vanishing logarithmic capacity -/

section AreaAndCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Measure preservation of `p2ToPlane : P2 ≃L[ℝ] Plane` for Lebesgue measure. -/
private lemma measurePreserving_p2ToPlane :
    MeasurePreserving p2ToPlane (volume : Measure P2) (volume : Measure Plane) := by
  have h1 : MeasurePreserving p2ToComplex (volume : Measure P2) (volume : Measure ℂ) :=
    p2ToComplex.measurePreserving
  have h2 : MeasurePreserving Complex.measurableEquivRealProd
      (volume : Measure ℂ) (volume : Measure Plane) :=
    Complex.volume_preserving_equiv_real_prod
  have heq : (p2ToPlane : P2 → Plane) = Complex.measurableEquivRealProd ∘ p2ToComplex := by
    ext x <;> simp [p2ToPlane, complexToPlaneCLE]
  rw [heq]
  exact h2.comp h1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Equivalence of `ENNReal.ofReal (pbAreaDensity f x)` and
`coareaAreaDensity (f ∘ p2ToPlane.symm) (p2ToPlane '' U) (p2ToPlane x)`. -/
private lemma ofReal_pbAreaDensity_eq_coareaAreaDensity {f : P2 → E} {U : Set P2}
    {x : P2} (hx : x ∈ U) (hf : DifferentiableAt ℝ f x) :
    ENNReal.ofReal (pbAreaDensity f x) =
      coareaAreaDensity (f ∘ p2ToPlane.symm) (p2ToPlane '' U) (p2ToPlane x) := by
  have hmem : p2ToPlane x ∈ p2ToPlane '' U := ⟨x, hx, rfl⟩
  have h0 : p2ToPlane.symm (frame 0) = p2E0 := by
    ext i; fin_cases i <;> simp [p2ToPlane, complexToPlaneCLE]
  have h1 : p2ToPlane.symm (frame 1) = p2E1 := by
    ext i; fin_cases i <;> simp [p2ToPlane, complexToPlaneCLE]
  have hfd : ∀ i : Fin 2,
      fderiv ℝ (f ∘ p2ToPlane.symm) (p2ToPlane x) (frame i) =
        fderiv ℝ f x (p2ToPlane.symm (frame i)) := by
    intro i
    have hfx : HasFDerivAt f (fderiv ℝ f x) (p2ToPlane.symm (p2ToPlane x)) := by
      rw [p2ToPlane.symm_apply_apply]; exact hf.hasFDerivAt
    have hc := hfx.comp (p2ToPlane x) p2ToPlane.symm.toContinuousLinearMap.hasFDerivAt
    rw [hc.fderiv]; rfl
  rw [coareaAreaDensity, indicator_of_mem hmem]
  congr 1
  unfold pbAreaDensity Huisken1990.surfaceDensity
  congr 1
  rw [Matrix.det_fin_two]
  simp only [Matrix.gram_apply, hfd, h0, h1, pbDet, pbG11, pbG12, pbG22,
    real_inner_self_eq_norm_sq, real_inner_comm (fderiv ℝ f x p2E0) (fderiv ℝ f x p2E1)]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- Local injectivity of a `C¹` immersion `f : P2 → E` on a closed ball inside `U`. -/
private lemma exists_injOn_closedBall_of_immersion {f : P2 → E} {U : Set P2}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {x : P2} (hx : x ∈ U)
    (hinj : Injective (fderiv ℝ f x)) :
    ∃ r > 0, closedBall x r ⊆ U ∧ InjOn f (closedBall x r) := by
  have hfx_at : ContDiffAt ℝ 1 f x := hf.contDiffAt (hU.mem_nhds hx)
  have hfx_s : HasStrictFDerivAt f (fderiv ℝ f x) x :=
    hfx_at.hasStrictFDerivAt (hfx_at.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  let S : Submodule ℝ E := LinearMap.range (fderiv ℝ f x).toLinearMap
  let e : S ≃ₗ[ℝ] P2 := (LinearEquiv.ofInjective (fderiv ℝ f x).toLinearMap hinj).symm
  let π_lin : E →ₗ[ℝ] P2 := e.toLinearMap.comp S.orthogonalProjectionOnto.toLinearMap
  let π : E →L[ℝ] P2 := π_lin.toContinuousLinearMap
  have hπ_comp : π.comp (fderiv ℝ f x) = (ContinuousLinearEquiv.refl ℝ P2 : P2 →L[ℝ] P2) := by
    apply ContinuousLinearMap.ext; intro v
    change e (S.orthogonalProjectionOnto (fderiv ℝ f x v)) = v
    have hmem : fderiv ℝ f x v ∈ S := ⟨v, rfl⟩
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨fderiv ℝ f x v, hmem⟩]
    exact (LinearEquiv.ofInjective (fderiv ℝ f x).toLinearMap hinj).symm_apply_apply v
  have hcomp_s : HasStrictFDerivAt (π ∘ f) (ContinuousLinearEquiv.refl ℝ P2 : P2 →L[ℝ] P2) x := by
    rw [← hπ_comp]; exact π.hasStrictFDerivAt.comp x hfx_s
  let φ_loc := hcomp_s.toOpenPartialHomeomorph (π ∘ f)
  have hx_src : x ∈ φ_loc.source := hcomp_s.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (φ_loc.open_source.inter hU) x ⟨hx_src, hx⟩
  refine ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans
    (hrsub.trans inter_subset_right), ?_⟩
  intro y hy z hz hyz
  have hy' : y ∈ φ_loc.source := (hrsub (closedBall_subset_ball (half_lt_self hr) hy)).1
  have hz' : z ∈ φ_loc.source := (hrsub (closedBall_subset_ball (half_lt_self hr) hz)).1
  have hφ : φ_loc y = φ_loc z := by
    change (π ∘ f) y = (π ∘ f) z
    simp [hyz]
  exact φ_loc.injOn hy' hz' hφ

/-- **Quadratic area bound** for a radial end `f = D.atlas.immersion ∘ φ_p2` on `ball 0 r \ {0}`.
Uses `monotoneOn_weakStaticShrinker_ball_area_ratio`, `HasSurfaceTangentGraph`, `D.fiber_mult`,
and the area formula (`euclideanHausdorffMeasure_image_eq_gramArea`). -/
public lemma setLIntegral_pbAreaDensity_le_mul_sq
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W)
    {A_g : Set E} {θ : E → ℝ} {τ : A_g → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A_g θ τ)
    {f : P2 → E} {c : E} {r_end : ℝ} (hr_end : 0 < r_end)
    (hf_smooth : ContDiffOn ℝ 1 f (ball (0 : P2) 1 \ {0}))
    (hf_imm : ∀ x ∈ ball (0 : P2) 1 \ {0}, Injective (fderiv ℝ f x))
    (hf_rad : ∀ x ∈ ball (0 : P2) 1 \ {0}, ‖f x - c‖ = r_end * ‖x‖)
    {mult : E → ℕ}
    (hmult_le : ∀ z ∈ f '' (ball (0 : P2) 1 \ {0}),
      (Nat.card ({x : P2 | x ∈ ball (0 : P2) 1 \ {0} ∧ f x = z}) : ℝ) ≤ θ z)
    (hmult_fin : ∀ z ∈ f '' (ball (0 : P2) 1 \ {0}),
      {x : P2 | x ∈ ball (0 : P2) 1 \ {0} ∧ f x = z}.Finite) :
    let _ := mult
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫⁻ x in ball (0 : P2) r \ {0}, ENNReal.ofReal (pbAreaDensity f x) ≤
        ENNReal.ofReal (A₀ * r ^ 2) := by
  let _ := mult
  let μ := surfaceVarifoldMass W
  let _ : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  let k_exp : ℝ := (‖c‖ + 2 * r_end) / 2
  let M₀ : ℝ := Real.exp (k_exp * r_end) * μ.real (ball c r_end) / r_end ^ 2
  have hM₀_nn : 0 ≤ M₀ := by positivity
  refine ⟨M₀ * r_end ^ 2, by positivity, fun r hr ↦ ?_⟩
  let U : Set P2 := ball (0 : P2) r \ {0}
  have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hU_sub : U ⊆ ball (0 : P2) 1 \ {0} :=
    fun x ⟨hx1, hx2⟩ ↦ ⟨ball_subset_ball hr.2.le hx1, hx2⟩
  have hcov_ex : ∀ x : U, ∃ ρ > 0, closedBall x.val ρ ⊆ U ∧ InjOn f (closedBall x.val ρ) :=
    fun x ↦ exists_injOn_closedBall_of_immersion hU_open (hf_smooth.mono hU_sub) x.property
      (hf_imm x.val (hU_sub x.property))
  choose ρ hρ_pos hρ_sub hρ_inj using hcov_ex
  have hcov_U : (⋃ x : U, ball x.val (ρ x)) = U := by
    refine iUnion_subset (fun x ↦ ball_subset_closedBall.trans (hρ_sub x)) |>.antisymm ?_
    intro x hx; exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hρ_pos ⟨x, hx⟩)⟩
  obtain ⟨T, hT_cnt, hT_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : U ↦ ball x.val (ρ x)) (fun _ ↦ isOpen_ball)
  rw [hcov_U] at hT_cov
  have hU_ne : U.Nonempty := ⟨(r / 2) • p2E0, by
    refine ⟨?_, fun h0 ↦ ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hr.1).le,
        p2_norm_e0, mul_one]; linarith [hr.1]
    · have := congrArg (fun v : P2 ↦ v 0) h0; simp at this; linarith [hr.1]⟩
  have hT_ne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hU_ne
    obtain ⟨t, ht⟩ := mem_iUnion.mp (hT_cov.symm ▸ hx)
    exact ⟨t, (mem_iUnion.mp ht).1⟩
  obtain ⟨e, he⟩ := hT_cnt.exists_eq_range hT_ne
  let B (n : ℕ) : Set P2 := ball (e n).val (ρ (e n))
  let CB (n : ℕ) : Set P2 := closedBall (e n).val (ρ (e n))
  let P (n : ℕ) : Set P2 := B n \ ⋃ m < n, B m
  have hP_meas (n : ℕ) : MeasurableSet (P n) :=
    isOpen_ball.measurableSet.diff
      (MeasurableSet.biUnion (to_countable _) fun _ _ ↦ isOpen_ball.measurableSet)
  have hP_sub_CB (n : ℕ) : P n ⊆ CB n := sdiff_subset.trans ball_subset_closedBall
  have hP_sub_U (n : ℕ) : P n ⊆ U := (hP_sub_CB n).trans (hρ_sub (e n))
  have hP_pair : Pairwise (Disjoint on P) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦ hxj.2 (mem_iUnion₂.mpr ⟨i, h, hxi.1⟩)
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦ hxi.2 (mem_iUnion₂.mpr ⟨j, h, hxj.1⟩)
  have hP_cov : (⋃ n, P n) = U := by
    refine iUnion_subset hP_sub_U |>.antisymm ?_
    intro x hx
    have hx' : x ∈ ⋃ n, B n := by
      have : x ∈ ⋃ t ∈ T, ball t.val (ρ t) := hT_cov.symm ▸ hx
      rw [he, biUnion_range] at this; exact this
    classical
    let n₀ := Nat.find (mem_iUnion.mp hx')
    refine mem_iUnion.mpr ⟨n₀, Nat.find_spec (mem_iUnion.mp hx'), ?_⟩
    simp only [mem_iUnion, not_exists]
    intro m hm; exact Nat.find_min (mem_iUnion.mp hx') hm
  have hP_img_meas (n : ℕ) : MeasurableSet (f '' P n) := by
    have hcont_cb : ContinuousOn f (CB n) := hf_smooth.continuousOn.mono ((hρ_sub (e n)).trans hU_sub)
    let g_cb : CB n → E := (CB n).domRestrict f
    have hg_cont : Continuous g_cb := continuousOn_iff_continuous_domRestrict.mp hcont_cb
    have hg_inj : Injective g_cb := fun a b hab ↦
      Subtype.ext (hρ_inj (e n) a.property b.property hab)
    have : CompactSpace (CB n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hg_emb : Topology.IsClosedEmbedding g_cb :=
      Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hg_cont hg_inj hg_cont.isClosedMap
    let Q_sub : Set (CB n) := Subtype.val ⁻¹' P n
    have hQ_meas : MeasurableSet Q_sub := (hP_meas n).preimage measurable_subtype_coe
    have heq : f '' P n = g_cb '' Q_sub := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hP_sub_CB n hx⟩, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.val, hx, rfl⟩
    rw [heq]
    exact hg_emb.measurableEmbedding.measurableSet_image.mpr hQ_meas
  have hP_area (n : ℕ) :
      ∫⁻ x in P n, ENNReal.ofReal (pbAreaDensity f x) = μHE[2] (f '' P n) := by
    let Fn : Plane → E := f ∘ p2ToPlane.symm
    let Vn : Set Plane := p2ToPlane '' B n
    have hVn_open : IsOpen Vn := p2ToPlane.toHomeomorph.isOpenMap _ isOpen_ball
    have hFn_cd : ContDiffOn ℝ 1 Fn Vn := by
      have h1 : ContDiffOn ℝ 1 f (B n) :=
        hf_smooth.mono (ball_subset_closedBall.trans ((hρ_sub (e n)).trans hU_sub))
      exact h1.comp p2ToPlane.symm.contDiff.contDiffOn (by
        rintro _ ⟨x, hx, rfl⟩; simpa [p2ToPlane.symm_apply_apply] using hx)
    have hFn_rank : ∀ p ∈ Vn, LinearIndependent ℝ (fun i ↦ fderiv ℝ Fn p (frame i)) := by
      rintro _ ⟨x, hx, rfl⟩
      have hxU := (ball_subset_closedBall.trans (hρ_sub (e n))) hx
      have hfd : ∀ i : Fin 2, fderiv ℝ Fn (p2ToPlane x) (frame i) =
          fderiv ℝ f x (p2ToPlane.symm (frame i)) := by
        intro i
        have hfx : HasFDerivAt f (fderiv ℝ f x) (p2ToPlane.symm (p2ToPlane x)) := by
          rw [p2ToPlane.symm_apply_apply]
          exact ((hf_smooth.mono hU_sub).contDiffAt (hU_open.mem_nhds hxU)).differentiableAt (by simp)
            |>.hasFDerivAt
        rw [(hfx.comp (p2ToPlane x) p2ToPlane.symm.toContinuousLinearMap.hasFDerivAt).fderiv]; rfl
      have h0 : p2ToPlane.symm (frame 0) = p2E0 := by
        ext i; fin_cases i <;> simp [p2ToPlane, complexToPlaneCLE]
      have h1 : p2ToPlane.symm (frame 1) = p2E1 := by
        ext i; fin_cases i <;> simp [p2ToPlane, complexToPlaneCLE]
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have hsum : fderiv ℝ f x (a 0 • p2E0 + a 1 • p2E1) = 0 := by
        rw [Fin.sum_univ_two, hfd 0, hfd 1, h0, h1] at ha
        simpa [map_add, map_smul] using ha
      have hv := hf_imm x (hU_sub hxU) (hsum.trans (map_zero _).symm)
      intro i; fin_cases i
      · simpa using congrArg (fun v : P2 ↦ v 0) hv
      · simpa using congrArg (fun v : P2 ↦ v 1) hv
    have hFn_inj : InjOn Fn Vn := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      change f (p2ToPlane.symm (p2ToPlane x)) = f (p2ToPlane.symm (p2ToPlane y)) at hxy
      rw [p2ToPlane.symm_apply_apply, p2ToPlane.symm_apply_apply] at hxy
      exact congrArg p2ToPlane (hρ_inj (e n) (ball_subset_closedBall hx) (ball_subset_closedBall hy) hxy)
    have hsn_sub : p2ToPlane '' P n ⊆ Vn := image_mono sdiff_subset
    have hsn_meas : MeasurableSet (p2ToPlane '' P n) :=
      p2ToPlane.toHomeomorph.measurableEmbedding.measurableSet_image.mpr (hP_meas n)
    have hform := euclideanHausdorffMeasure_image_eq_gramArea hVn_open hFn_cd hFn_rank hFn_inj
      hsn_sub hsn_meas
    have himg_eq : Fn '' (p2ToPlane '' P n) = f '' P n := by
      ext z; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by simp [Fn, p2ToPlane.symm_apply_apply]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨p2ToPlane x, ⟨x, hx, rfl⟩, by simp [Fn, p2ToPlane.symm_apply_apply]⟩
    rw [himg_eq, withDensity_apply _ hsn_meas] at hform
    rw [hform]
    have hmp := measurePreserving_p2ToPlane
    calc ∫⁻ x in P n, ENNReal.ofReal (pbAreaDensity f x)
        = ∫⁻ x in P n, coareaAreaDensity Fn Vn (p2ToPlane x) := by
          refine setLIntegral_congr_fun (hP_meas n) fun x hx ↦ ?_
          have hxB : x ∈ B n := hx.1
          have hxU : x ∈ U := hP_sub_U n hx
          exact ofReal_pbAreaDensity_eq_coareaAreaDensity hxB
            (((hf_smooth.mono hU_sub).contDiffAt (hU_open.mem_nhds hxU)).differentiableAt (by simp))
      _ = ∫⁻ p in p2ToPlane '' P n, coareaAreaDensity Fn Vn p :=
          (hmp.restrict_image_emb p2ToPlane.toHomeomorph.measurableEmbedding (P n)).lintegral_comp_emb
            p2ToPlane.toHomeomorph.measurableEmbedding (coareaAreaDensity Fn Vn)
  have hsum_eq : ∫⁻ x in U, ENNReal.ofReal (pbAreaDensity f x) =
      ∫⁻ z, (Nat.card ((f ∘ Subtype.val : U → E) ⁻¹' {z}) : ℝ≥0∞) ∂μHE[2] := by
    conv_lhs => rw [← hP_cov]
    rw [lintegral_iUnion hP_meas hP_pair]
    simp_rw [hP_area]
    let PU (n : ℕ) : Set U := Subtype.val ⁻¹' P n
    have hPU_pair : Pairwise (Disjoint on PU) := fun i j hij ↦
      Set.disjoint_left.mpr fun x hxi hxj ↦ Set.disjoint_left.mp (hP_pair hij) hxi hxj
    have hPU_cov : (⋃ n, PU n) = univ := by
      ext x; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true, PU]
      exact mem_iUnion.mp (hP_cov.symm ▸ x.property)
    have hPU_inj (n : ℕ) : InjOn (f ∘ Subtype.val : U → E) (PU n) := fun x hx y hy hxy ↦
      Subtype.ext (hρ_inj (e n) (hP_sub_CB n hx) (hP_sub_CB n hy) hxy)
    have hPU_img_eq (n : ℕ) : (f ∘ Subtype.val : U → E) '' PU n = f '' P n := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.val, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hP_sub_U n hx⟩, hx, rfl⟩
    have hPU_fin (z : E) : ((f ∘ Subtype.val : U → E) ⁻¹' {z}).Finite := by
      by_cases hz : z ∈ f '' (ball (0 : P2) 1 \ {0})
      · refine ((hmult_fin z hz).preimage Subtype.val_injective.injOn).subset ?_
        intro x hx; exact ⟨hU_sub x.property, hx⟩
      · have hemp : (f ∘ Subtype.val : U → E) ⁻¹' {z} = ∅ := by
          ext x; simp only [mem_preimage, Function.comp_apply, mem_singleton_iff,
            mem_empty_iff_false, iff_false]
          intro hxz; exact hz ⟨x.val, hU_sub x.property, hxz⟩
        rw [hemp]; exact Set.finite_empty
    have hmeas_sum := sum_hausdorffTwo_restrict_image_eq_withDensity_fiber_card
      (f ∘ Subtype.val : U → E) PU hPU_pair hPU_cov hPU_inj hPU_fin
      (fun n ↦ by rw [hPU_img_eq n]; exact hP_img_meas n)
    have htop := congrArg (fun m : Measure E ↦ m univ) hmeas_sum
    simp only [Measure.sum_apply_of_countable, Measure.restrict_apply_univ, hPU_img_eq,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at htop
    exact htop
  rw [hsum_eq]
  have hle_mu : ∫⁻ z, (Nat.card ((f ∘ Subtype.val : U → E) ⁻¹' {z}) : ℝ≥0∞) ∂μHE[2] ≤
      μ (ball c (r_end * r)) := by
    have hμ_eq : μ = ((μHE[2] : Measure E).restrict μ.support).withDensity
        (fun x ↦ ENNReal.ofReal (θ x)) := by
      have h1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 := hg.2.2.2.2.2.2.2.2.1
      simpa [μ, h2] using h1
    rw [hμ_eq, withDensity_apply _ isOpen_ball.measurableSet,
      Measure.restrict_restrict isOpen_ball.measurableSet]
    rw [← lintegral_indicator (isOpen_ball.measurableSet.inter (Measure.isClosed_support.measurableSet))]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz_mem : z ∈ f '' U
    · obtain ⟨x, hxU, rfl⟩ := hz_mem
      have hball_z : f x ∈ ball c (r_end * r) := by
        rw [Metric.mem_ball, dist_eq_norm, hf_rad x (hU_sub hxU)]
        have hx_lt : ‖x‖ < r := by simpa [Metric.mem_ball] using hxU.1
        nlinarith
      have hcard_le : (Nat.card ((f ∘ Subtype.val : U → E) ⁻¹' {f x}) : ℝ) ≤ θ (f x) := by
        have h1 : Nat.card ((f ∘ Subtype.val : U → E) ⁻¹' {f x}) ≤
            Nat.card {y : P2 | y ∈ ball (0 : P2) 1 \ {0} ∧ f y = f x} := by
          have : Finite {y : P2 | y ∈ ball (0 : P2) 1 \ {0} ∧ f y = f x} :=
            (hmult_fin (f x) ⟨x, hU_sub hxU, rfl⟩).to_subtype
          let incl : ((f ∘ Subtype.val : U → E) ⁻¹' {f x}) →
              {y : P2 | y ∈ ball (0 : P2) 1 \ {0} ∧ f y = f x} :=
            fun y ↦ ⟨y.val.val, hU_sub y.val.property, y.property⟩
          exact Nat.card_le_card_of_injective incl fun a b hab ↦
            Subtype.ext (Subtype.ext (congrArg (fun t ↦ t.val) hab))
        exact (Nat.cast_le.mpr h1).trans (hmult_le (f x) ⟨x, hU_sub hxU, rfl⟩)
      by_cases hsupp : f x ∈ μ.support
      · rw [indicator_of_mem (s := ball c (r_end * r) ∩ μ.support) ⟨hball_z, hsupp⟩]
        exact (ENNReal.ofReal_natCast _).symm.trans_le (ENNReal.ofReal_le_ofReal hcard_le)
      · have hθ0 : θ (f x) ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact hsupp ((hg.2.2.2.2.2.2.2.2.2.2.1 (f x)).2.1.mp hpos)
        have h1pos : (1 : ℝ) ≤ (Nat.card ((f ∘ Subtype.val : U → E) ⁻¹' {f x}) : ℝ) := by
          have : Finite ((f ∘ Subtype.val : U → E) ⁻¹' {f x}) :=
            ((hmult_fin (f x) ⟨x, hU_sub hxU, rfl⟩).preimage Subtype.val_injective.injOn |>.subset
              (fun y hy ↦ ⟨hU_sub y.property, hy⟩)).to_subtype
          have : Nonempty ((f ∘ Subtype.val : U → E) ⁻¹' {f x}) := ⟨⟨⟨x, hxU⟩, rfl⟩⟩
          exact_mod_cast Nat.card_pos
        linarith
    · have hemp : (f ∘ Subtype.val : U → E) ⁻¹' {z} = ∅ := by
        ext x; simp only [mem_preimage, Function.comp_apply, mem_singleton_iff,
          mem_empty_iff_false, iff_false]
        intro hxz; exact hz_mem ⟨x.val, x.property, hxz⟩
      rw [hemp]; simp
  have hmono := monotoneOn_weakStaticShrinker_ball_area_ratio W hW c (2 * r_end)
    ⟨mul_pos hr_end hr.1, by nlinarith [hr.2]⟩ ⟨hr_end, by linarith⟩ (by nlinarith [hr.2])
  dsimp only at hmono
  have hfin_re : μ (ball c r_end) ≠ ⊤ :=
    ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall c r_end).measure_lt_top).ne
  have hball_le : μ (ball c (r_end * r)) ≤ ENNReal.ofReal (M₀ * r_end ^ 2 * r ^ 2) := by
    have hs : 0 < r_end * r := mul_pos hr_end hr.1
    have hexp_ge : 1 ≤ Real.exp (k_exp * (r_end * r)) := Real.one_le_exp (by positivity)
    have h1 : ENNReal.ofReal (1 / (r_end * r) ^ 2) * μ (ball c (r_end * r)) ≤
        ENNReal.ofReal (Real.exp (k_exp * r_end) / r_end ^ 2) * μ (ball c r_end) :=
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hexp_ge (sq_nonneg _))) _).trans hmono
    have h2 : μ (ball c (r_end * r)) ≤
        ENNReal.ofReal ((r_end * r) ^ 2) *
          (ENNReal.ofReal (Real.exp (k_exp * r_end) / r_end ^ 2) * μ (ball c r_end)) := by
      have := mul_le_mul_right h1 (ENNReal.ofReal ((r_end * r) ^ 2))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
        show (r_end * r) ^ 2 * (1 / (r_end * r) ^ 2) = 1 by field_simp [hs.ne', hr_end.ne', hr.1.ne'],
        ENNReal.ofReal_one, one_mul] at this
      exact this
    refine h2.trans_eq ?_
    rw [show μ (ball c r_end) = ENNReal.ofReal (μ.real (ball c r_end)) by
      rw [Measure.real, ENNReal.ofReal_toReal hfin_re]]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    dsimp only [M₀]
    field_simp [hr_end.ne']
  exact hle_mu.trans hball_le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Vanishing logarithmic capacity on radial annuli** `A_ε = {ε < ‖x‖ < r₀}`:
If `∫_{ball 0 r \ {0}} √det g ≤ A₀ * r²` for all `r ∈ (0, 1)` and `‖f x - c‖ = r_end * ‖x‖`,
then for `ψ(x) = log(r₀ / ‖x‖) / log(r₀ / ε)` and `0 < ε ≤ r₀ / 2`, `r₀ < 1`,
`∫_{A_ε} ⟨∇ψ, a ∇ψ⟩ ≤ (8 * A₀ / (r_end² * log 2)) / log(r₀ / ε)`. -/
public lemma dyadic_log_capacity_le
    {f : P2 → E} {c : E} {r_end A₀ r₀ ε : ℝ}
    (hr_end : 0 < r_end) (hA₀ : 0 ≤ A₀) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ r₀ / 2)
    (hf_smooth : ContDiffOn ℝ ∞ f (ball (0 : P2) 1 \ {0}))
    (hf_imm : ∀ x ∈ ball (0 : P2) 1 \ {0}, Injective (fderiv ℝ f x))
    (hf_rad : ∀ x ∈ ball (0 : P2) 1 \ {0}, ‖f x - c‖ = r_end * ‖x‖)
    (harea : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫⁻ x in ball (0 : P2) r \ {0}, ENNReal.ofReal (pbAreaDensity f x) ≤
        ENNReal.ofReal (A₀ * r ^ 2)) :
    let A_ε : Set P2 := ball (0 : P2) r₀ \ closedBall (0 : P2) ε
    let ψ : P2 → ℝ := fun x ↦ Real.log (r₀ / ‖x‖) / Real.log (r₀ / ε)
    ∫ x in A_ε, dotProduct (∇ ψ x).ofLp (hodgeMatrix f x *ᵥ (∇ ψ x).ofLp) ≤
      (8 * A₀ / (r_end ^ 2 * Real.log 2)) / Real.log (r₀ / ε) := by
  intro A_ε ψ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio_ge : 2 ≤ r₀ / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
  have hL_ge : Real.log 2 ≤ Real.log (r₀ / ε) := Real.log_le_log (by norm_num) hratio_ge
  have hL_pos : 0 < Real.log (r₀ / ε) := hlog2.trans_le hL_ge
  let h : ℝ → ℝ := fun ρ ↦ Real.log (r_end * r₀ / ρ) / Real.log (r₀ / ε)
  have hψ_eq : ∀ x ∈ ball (0 : P2) 1 \ {0}, ψ x = h ‖f x - c‖ := by
    intro x hx; dsimp only [ψ, h]; rw [hf_rad x hx]
    congr 2; field_simp [hr_end.ne']
  have hA_open : IsOpen A_ε := isOpen_ball.sdiff isClosed_closedBall
  have hA_sub : A_ε ⊆ ball (0 : P2) 1 \ {0} := fun x ⟨hx1, hx2⟩ ↦
    ⟨ball_subset_ball hr₀_lt.le hx1, fun h0 ↦ by
      rw [mem_singleton_iff] at h0; subst h0
      exact hx2 (mem_closedBall_self hε_pos.le)⟩
  have hpt : ∀ x ∈ A_ε,
      dotProduct (∇ ψ x).ofLp (hodgeMatrix f x *ᵥ (∇ ψ x).ofLp) ≤
        (1 / (r_end * Real.log (r₀ / ε))) ^ 2 * (pbAreaDensity f x / ‖x‖ ^ 2) := by
    intro x hx
    have hxU := hA_sub hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hxU.2
    have hρ_pos : 0 < ‖f x - c‖ := by rw [hf_rad x hxU]; positivity
    have hne : f x ≠ c := sub_ne_zero.mp (norm_pos_iff.mp hρ_pos)
    have hψ_ev : ψ =ᶠ[𝓝 x] fun y ↦ h ‖f y - c‖ := by
      filter_upwards [hA_open.mem_nhds hx] with y hy; exact hψ_eq y (hA_sub hy)
    have hg_eq : ∇ ψ x = ∇ (fun y ↦ h ‖f y - c‖) x := by
      ext i; fin_cases i
      · change (∇ ψ x) 0 = (∇ (fun y ↦ h ‖f y - c‖) x) 0
        rw [p2_gradient_apply_0, p2_gradient_apply_0, hψ_ev.fderiv_eq]
      · change (∇ ψ x) 1 = (∇ (fun y ↦ h ‖f y - c‖) x) 1
        rw [p2_gradient_apply_1, p2_gradient_apply_1, hψ_ev.fderiv_eq]
    rw [hg_eq]
    have hh_d : HasDerivAt h (-1 / (‖f x - c‖ * Real.log (r₀ / ε))) ‖f x - c‖ := by
      have hdiv : HasDerivAt (fun ρ : ℝ ↦ r_end * r₀ / ρ) (-(r_end * r₀) / ‖f x - c‖ ^ 2) ‖f x - c‖ := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv hρ_pos.ne').const_mul (r_end * r₀)
      have hlog := (Real.hasDerivAt_log (div_pos (mul_pos hr_end hr₀_pos) hρ_pos).ne').comp ‖f x - c‖ hdiv
      have hres := hlog.div_const (Real.log (r₀ / ε))
      have hval : (r_end * r₀ / ‖f x - c‖)⁻¹ * (-(r_end * r₀) / ‖f x - c‖ ^ 2) / Real.log (r₀ / ε) =
          -1 / (‖f x - c‖ * Real.log (r₀ / ε)) := by
        field_simp [hρ_pos.ne', hr_end.ne', hr₀_pos.ne', hL_pos.ne']
      rw [hval] at hres
      exact hres
    have hbound := hodgeMatrix_quad_radial_le
      ((hf_smooth.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hxU)).differentiableAt (by simp))
      (hf_imm x hxU) hne hh_d.differentiableAt
    rw [hh_d.deriv, hf_rad x hxU] at hbound
    refine hbound.trans_eq ?_
    field_simp [hr_end.ne', hx_pos.ne', hL_pos.ne']
  -- Dyadic covering of `A_ε`.
  let N : ℕ := Nat.ceil (Real.log (r₀ / ε) / Real.log 2)
  have hN_pow : r₀ * (2⁻¹ : ℝ) ^ N ≤ ε := by
    have hN_ge : Real.log (r₀ / ε) / Real.log 2 ≤ (N : ℝ) := Nat.le_ceil _
    have hmul : Real.log (r₀ / ε) ≤ (N : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hN_ge
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (div_pos hr₀_pos hε_pos), mul_comm, Real.exp_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast] at hexp
    have h2p : (0 : ℝ) < 2 ^ N := by positivity
    rw [inv_pow]
    calc r₀ * (2 ^ N)⁻¹ ≤ (ε * 2 ^ N) * (2 ^ N)⁻¹ := by
          gcongr; linarith [(div_le_iff₀ hε_pos).mp hexp]
      _ = ε := by field_simp [h2p.ne']
  let D (k : ℕ) : Set P2 :=
    {x : P2 | r₀ * (2⁻¹ : ℝ) ^ (k + 1) < ‖x‖ ∧ ‖x‖ ≤ r₀ * (2⁻¹ : ℝ) ^ k}
  have hD_meas (k : ℕ) : MeasurableSet (D k) :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hA_cov : A_ε ⊆ ⋃ k ∈ Finset.range N, D k := by
    intro x hx
    have hx_gt : ε < ‖x‖ := by
      have := hx.2; simp only [Metric.mem_closedBall, dist_zero_right, not_le] at this; exact this
    have hx_lt : ‖x‖ < r₀ := by simpa [Metric.mem_ball] using hx.1
    have hx_gt_N : r₀ * (2⁻¹ : ℝ) ^ N < ‖x‖ := hN_pow.trans_lt hx_gt
    by_contra hnot
    have hstep : ∀ k ≤ N, ‖x‖ ≤ r₀ * (2⁻¹ : ℝ) ^ k := by
      intro k hk
      induction k with
      | zero => simpa using hx_lt.le
      | succ k ih =>
        have hkN : k ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_succ_le hk)
        by_contra hgt; push Not at hgt
        exact hnot (mem_biUnion hkN ⟨hgt, ih (Nat.le_of_succ_le hk)⟩)
    linarith [hstep N le_rfl]
  have hD_int (k : ℕ) : ∫⁻ x in D k, ENNReal.ofReal (pbAreaDensity f x / ‖x‖ ^ 2) ≤
      ENNReal.ofReal (4 * A₀) := by
    let rk : ℝ := r₀ * (2⁻¹ : ℝ) ^ k
    have hrk_pos : 0 < rk := by positivity
    have hrk_lt : rk < 1 := by
      have hpow_le : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc rk = r₀ * (2⁻¹ : ℝ) ^ k := rfl
        _ ≤ r₀ * 1 := by gcongr
        _ < 1 := by linarith
    have hbound_k : ∀ x ∈ D k, pbAreaDensity f x / ‖x‖ ^ 2 ≤
        4 / rk ^ 2 * pbAreaDensity f x := by
      intro x hx
      have hlo : rk / 2 < ‖x‖ := by
        simpa [rk, pow_succ, mul_assoc, div_eq_mul_inv, mul_comm, mul_left_comm] using hx.1
      have hx_pos : 0 < ‖x‖ := (half_pos hrk_pos).trans hlo
      have hsq : rk ^ 2 / 4 ≤ ‖x‖ ^ 2 := by nlinarith
      have hinv : 1 / ‖x‖ ^ 2 ≤ 4 / rk ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hx_pos) (sq_pos_of_pos hrk_pos)]; linarith
      calc pbAreaDensity f x / ‖x‖ ^ 2 = (1 / ‖x‖ ^ 2) * pbAreaDensity f x := by ring
        _ ≤ (4 / rk ^ 2) * pbAreaDensity f x :=
          mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _)
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hlim : Tendsto (fun t : ℝ ↦ 4 * A₀ * t ^ 2) (𝓝[>] 1) (𝓝 (4 * A₀)) := by
      have hc : Continuous (fun t : ℝ ↦ 4 * A₀ * t ^ 2) := by fun_prop
      have h1 := hc.tendsto (1 : ℝ)
      simp only [one_pow, mul_one] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hev1 : ∀ᶠ t : ℝ in 𝓝[>] 1, 4 * A₀ * t ^ 2 ≤ 4 * A₀ + (δ : ℝ) :=
      hlim.eventually (Iic_mem_nhds (by linarith [show (0 : ℝ) < δ from hδ]))
    have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 1, rk * t < 1 := by
      have hc : Continuous (fun t : ℝ ↦ rk * t) := by fun_prop
      have h1 := hc.tendsto (1 : ℝ)
      simp only [mul_one] at h1
      exact (h1.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hrk_lt)
    have hgt_ev : ∀ᶠ t : ℝ in 𝓝[>] 1, (1 : ℝ) < t := self_mem_nhdsWithin
    have hmem_t : ∀ᶠ t : ℝ in 𝓝[>] 1, (1 : ℝ) < t ∧ 4 * A₀ * t ^ 2 ≤ 4 * A₀ + (δ : ℝ) ∧ rk * t < 1 :=
      hgt_ev.and (hev1.and hev2)
    obtain ⟨t, ht_gt, ht_le, ht_lt1⟩ := hmem_t.exists
    have hD_sub_t : D k ⊆ ball (0 : P2) (rk * t) \ {0} := by
      intro x hx
      refine ⟨?_, fun h0 ↦ ?_⟩
      · simp only [Metric.mem_ball, dist_zero_right]
        have : rk < rk * t := by nlinarith
        exact hx.2.trans_lt this
      · rw [mem_singleton_iff] at h0
        have := hx.1; rw [h0, norm_zero] at this
        linarith [show 0 < r₀ * (2⁻¹ : ℝ) ^ (k + 1) by positivity]
    calc ∫⁻ x in D k, ENNReal.ofReal (pbAreaDensity f x / ‖x‖ ^ 2)
        ≤ ∫⁻ x in D k, ENNReal.ofReal (4 / rk ^ 2) * ENNReal.ofReal (pbAreaDensity f x) := by
          refine setLIntegral_mono' (hD_meas k) fun x hx ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hbound_k x hx)
      _ = ENNReal.ofReal (4 / rk ^ 2) * ∫⁻ x in D k, ENNReal.ofReal (pbAreaDensity f x) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (4 / rk ^ 2) *
            ∫⁻ x in ball (0 : P2) (rk * t) \ {0}, ENNReal.ofReal (pbAreaDensity f x) := by
          gcongr
      _ ≤ ENNReal.ofReal (4 / rk ^ 2) * ENNReal.ofReal (A₀ * (rk * t) ^ 2) := by
          gcongr; exact harea (rk * t) ⟨mul_pos hrk_pos (by linarith), ht_lt1⟩
      _ = ENNReal.ofReal (4 * A₀ * t ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hrk_pos.ne']
      _ ≤ ENNReal.ofReal (4 * A₀ + (δ : ℝ)) := ENNReal.ofReal_le_ofReal ht_le
      _ ≤ ENNReal.ofReal (4 * A₀) + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_coe_nnreal]
  -- Combine the dyadic bounds via `lintegral`.
  have hlint : ∫⁻ x in A_ε, ENNReal.ofReal (dotProduct (∇ ψ x).ofLp (hodgeMatrix f x *ᵥ (∇ ψ x).ofLp)) ≤
      ENNReal.ofReal ((8 * A₀ / (r_end ^ 2 * Real.log 2)) / Real.log (r₀ / ε)) := by
    have h1 : ∫⁻ x in A_ε, ENNReal.ofReal (dotProduct (∇ ψ x).ofLp (hodgeMatrix f x *ᵥ (∇ ψ x).ofLp)) ≤
        ENNReal.ofReal ((1 / (r_end * Real.log (r₀ / ε))) ^ 2) *
          ∫⁻ x in A_ε, ENNReal.ofReal (pbAreaDensity f x / ‖x‖ ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hA_open.measurableSet fun x hx ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hpt x hx)
    have hbiU : ∫⁻ x in ⋃ k ∈ Finset.range N, D k, ENNReal.ofReal (pbAreaDensity f x / ‖x‖ ^ 2) ≤
        ∑ k ∈ Finset.range N, ∫⁻ x in D k, ENNReal.ofReal (pbAreaDensity f x / ‖x‖ ^ 2) := by
      induction (Finset.range N) using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)
    have h2 : ∫⁻ x in A_ε, ENNReal.ofReal (pbAreaDensity f x / ‖x‖ ^ 2) ≤
        (N : ℝ≥0∞) * ENNReal.ofReal (4 * A₀) := by
      calc ∫⁻ x in A_ε, ENNReal.ofReal (pbAreaDensity f x / ‖x‖ ^ 2)
          ≤ ∫⁻ x in ⋃ k ∈ Finset.range N, D k, ENNReal.ofReal (pbAreaDensity f x / ‖x‖ ^ 2) :=
            lintegral_mono_set hA_cov
        _ ≤ ∑ k ∈ Finset.range N, ∫⁻ x in D k, ENNReal.ofReal (pbAreaDensity f x / ‖x‖ ^ 2) := hbiU
        _ ≤ ∑ _k ∈ Finset.range N, ENNReal.ofReal (4 * A₀) :=
            Finset.sum_le_sum fun k _ ↦ hD_int k
        _ = (N : ℝ≥0∞) * ENNReal.ofReal (4 * A₀) := by simp
    have hN_le : (N : ℝ) ≤ 2 * Real.log (r₀ / ε) / Real.log 2 := by
      have hceil : (N : ℝ) < Real.log (r₀ / ε) / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hL_pos.le hlog2.le)
      have h1_le : 1 ≤ Real.log (r₀ / ε) / Real.log 2 := (one_le_div hlog2).mpr hL_ge
      rw [mul_div_assoc]; linarith
    refine h1.trans ((mul_le_mul_right h2 _).trans ?_)
    rw [show (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) from (ENNReal.ofReal_natCast N).symm,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 / (r_end * Real.log (r₀ / ε))) ^ 2 * ((N : ℝ) * (4 * A₀))
        ≤ (1 / (r_end * Real.log (r₀ / ε))) ^ 2 * ((2 * Real.log (r₀ / ε) / Real.log 2) * (4 * A₀)) := by
          gcongr
      _ = (8 * A₀ / (r_end ^ 2 * Real.log 2)) / Real.log (r₀ / ε) := by
          field_simp [hr_end.ne', hlog2.ne', hL_pos.ne']; ring
  -- Convert Bochner integral to `lintegral` (integrand is nonnegative on `A_ε`).
  have hnn : ∀ x ∈ A_ε, 0 ≤ dotProduct (∇ ψ x).ofLp (hodgeMatrix f x *ᵥ (∇ ψ x).ofLp) := by
    intro x hx
    by_cases hg : ∇ ψ x = 0
    · simp [hg]
    · exact (hodgeMatrix_quad_pos (hf_imm x (hA_sub hx)) hg).le
  have hcont_int : ContinuousOn (fun x ↦ dotProduct (∇ ψ x).ofLp (hodgeMatrix f x *ᵥ (∇ ψ x).ofLp)) A_ε := by
    have hsm := (contDiffOn_pb_and_hodgeMatrix (isOpen_ball.sdiff isClosed_singleton) hf_smooth hf_imm).2.2.2.2.2
    have hψ_cd : ContDiffOn ℝ ∞ ψ A_ε := by
      have hn : ContDiffOn ℝ ∞ (fun x : P2 ↦ ‖x‖) A_ε := fun x hx ↦
        (contDiffAt_norm ℝ (hA_sub hx).2).contDiffWithinAt
      have hlog : ContDiffOn ℝ ∞ (fun x : P2 ↦ Real.log (r₀ / ‖x‖)) A_ε := fun x hx ↦
        ((contDiffWithinAt_const (c := r₀)).div (hn x hx) (norm_pos_iff.mpr (hA_sub hx).2).ne').log
          (div_pos hr₀_pos (norm_pos_iff.mpr (hA_sub hx).2)).ne'
      exact hlog.div_const _
    have hg_cont : ContinuousOn (∇ ψ) A_ε := by
      have hfd : ContinuousOn (fderiv ℝ ψ) A_ε := hψ_cd.continuousOn_fderiv_of_isOpen hA_open (by simp)
      refine ContinuousOn.congr (f := fun x ↦ (fderiv ℝ ψ x p2E0) • p2E0 + (fderiv ℝ ψ x p2E1) • p2E1)
        ((((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd).smul continuousOn_const).add
          (((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd).smul continuousOn_const))
        fun x _ ↦ ?_
      dsimp only
      rw [← p2_gradient_apply_0 ψ x, ← p2_gradient_apply_1 ψ x, ← p2_eq_lin_comb]
    have hterm (i j : Fin 2) :
        ContinuousOn (fun x : P2 ↦ (∇ ψ x) i * hodgeMatrix f x i j * (∇ ψ x) j) A_ε :=
      (((EuclideanSpace.proj i).continuous.comp_continuousOn hg_cont).mul
        ((hsm i j).continuousOn.mono hA_sub)).mul
        ((EuclideanSpace.proj j).continuous.comp_continuousOn hg_cont)
    exact (((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))).congr fun x _ ↦ by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have hboch : ∫ x in A_ε, dotProduct (∇ ψ x).ofLp (hodgeMatrix f x *ᵥ (∇ ψ x).ofLp) =
      (∫⁻ x in A_ε, ENNReal.ofReal (dotProduct (∇ ψ x).ofLp (hodgeMatrix f x *ᵥ (∇ ψ x).ofLp))).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem hA_open.measurableSet hnn)
      (hcont_int.aestronglyMeasurable hA_open.measurableSet)
  rw [hboch]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end AreaAndCapacity

/-! ## Section 3: Weak maximum principle, radial barriers, Dirichlet potentials, and flux -/

section DirichletPotential

/-- Open annulus `{x ∈ P2 | r₁ < ‖x‖ < r₂}` as a `TopologicalSpace.Opens P2`. -/
@[expose] public noncomputable def annulusOpen (r₁ r₂ : ℝ) : TopologicalSpace.Opens P2 :=
  ⟨ball (0 : P2) r₂ \ closedBall (0 : P2) r₁, isOpen_ball.sdiff isClosed_closedBall⟩

private lemma mem_annulusOpen {r₁ r₂ : ℝ} {x : P2} :
    x ∈ annulusOpen r₁ r₂ ↔ r₁ < ‖x‖ ∧ ‖x‖ < r₂ := by
  simp [annulusOpen, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, and_comm]

private lemma isBounded_annulusOpen (r₁ r₂ : ℝ) :
    Bornology.IsBounded (annulusOpen r₁ r₂ : Set P2) :=
  Metric.isBounded_ball.subset sdiff_subset

private lemma closure_annulusOpen_subset {r₁ r₂ : ℝ} (_hr₁ : 0 ≤ r₁) :
    closure (annulusOpen r₁ r₂ : Set P2) ⊆ closedBall (0 : P2) r₂ \ ball (0 : P2) r₁ := by
  have hcl : IsClosed (closedBall (0 : P2) r₂ \ ball (0 : P2) r₁) :=
    isClosed_closedBall.sdiff isOpen_ball
  refine closure_minimal (fun x hx ↦ ?_) hcl
  have hx' : r₁ < ‖x‖ ∧ ‖x‖ < r₂ := mem_annulusOpen.mp hx
  exact ⟨by simp [Metric.mem_closedBall, dist_zero_right, hx'.2.le],
    by simp [Metric.mem_ball, dist_zero_right, not_lt.mpr hx'.1.le]⟩

private lemma frontier_annulusOpen_subset {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    frontier (annulusOpen r₁ r₂ : Set P2) ⊆
      Metric.sphere (0 : P2) r₁ ∪ Metric.sphere (0 : P2) r₂ := by
  intro x hx
  have h1 := closure_annulusOpen_subset hr₁ hx.1
  have h2 : x ∉ (annulusOpen r₁ r₂ : Set P2) := fun h ↦ hx.2 ((annulusOpen r₁ r₂).isOpen.interior_eq.symm ▸ h)
  have hle : ‖x‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using h1.1
  have hge : r₁ ≤ ‖x‖ := by
    have := h1.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; exact this
  by_cases heq1 : ‖x‖ = r₁
  · exact Or.inl (by simp [heq1])
  · by_cases heq2 : ‖x‖ = r₂
    · exact Or.inr (by simp [heq2])
    · exact (h2 (mem_annulusOpen.mpr ⟨lt_of_le_of_ne hge (Ne.symm heq1), lt_of_le_of_ne hle heq2⟩)).elim

/-- Construct an element of `W^{1,2}(Ω)` from a function `C¹` on an open neighborhood of `closure Ω`,
assuming `Ω` is bounded. -/
private noncomputable def w1pOfContDiffOn {Ω : TopologicalSpace.Opens P2}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set P2))
    {V : Set P2} (hV_open : IsOpen V) (hcl_sub : closure (Ω : Set P2) ⊆ V)
    {u : P2 → ℝ} (hu : ContDiffOn ℝ 1 u V) : W1p volume Ω 2 :=
  let hK : IsCompact (closure (Ω : Set P2)) := hΩ_bdd.isCompact_closure
  let hfin : IsFiniteMeasure (volume.restrict (Ω : Set P2)) :=
    isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  let hu_mem : MemLp u 2 (volume.restrict (Ω : Set P2)) := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hu.continuousOn.mono hcl_sub)
    exact MemLp.of_bound
      ((hu.continuousOn.mono (subset_closure.trans hcl_sub)).aestronglyMeasurable Ω.isOpen.measurableSet)
      M (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ hM x (subset_closure hx))
  let hg_cont : ContinuousOn (∇ u) V := by
    have hfd : ContinuousOn (fderiv ℝ u) V := hu.continuousOn_fderiv_of_isOpen hV_open le_rfl
    refine ContinuousOn.congr (f := fun x ↦ (fderiv ℝ u x p2E0) • p2E0 + (fderiv ℝ u x p2E1) • p2E1)
      ((((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd).smul continuousOn_const).add
        (((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd).smul continuousOn_const))
      fun x _ ↦ by dsimp only; rw [← p2_gradient_apply_0 u x, ← p2_gradient_apply_1 u x, ← p2_eq_lin_comb]
  let hg_mem : MemLp (∇ u) 2 (volume.restrict (Ω : Set P2)) := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg_cont.mono hcl_sub)
    exact MemLp.of_bound
      ((hg_cont.mono (subset_closure.trans hcl_sub)).aestronglyMeasurable Ω.isOpen.measurableSet)
      M (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ hM x (subset_closure hx))
  have hweak : HasWeakFDerivOn volume Ω (hu_mem.toLp u) (fun x ↦ innerSL ℝ (hg_mem.toLp (∇ u) x)) := by
    have h0 : HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (∇ u x)) :=
      hasWeakFDerivOn_gradient_of_contDiffOn (hu.mono (subset_closure.trans hcl_sub))
    refine (h0.congr_ae hu_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg_mem.coeFn_toLp] with x hx
    rw [hx]
  W1p.mk (hu_mem.toLp u) (hg_mem.toLp (∇ u)) hweak

private lemma w1pOfContDiffOn_value_ae {Ω : TopologicalSpace.Opens P2}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set P2))
    {V : Set P2} (hV_open : IsOpen V) (hcl_sub : closure (Ω : Set P2) ⊆ V)
    {u : P2 → ℝ} (hu : ContDiffOn ℝ 1 u V) :
    (W1p.value (w1pOfContDiffOn hΩ_bdd hV_open hcl_sub hu) : P2 → ℝ) =ᵐ[volume.restrict (Ω : Set P2)] u := by
  simp only [w1pOfContDiffOn, W1p.value_mk]
  exact MemLp.coeFn_toLp _

private lemma w1pOfContDiffOn_gradient_ae {Ω : TopologicalSpace.Opens P2}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set P2))
    {V : Set P2} (hV_open : IsOpen V) (hcl_sub : closure (Ω : Set P2) ⊆ V)
    {u : P2 → ℝ} (hu : ContDiffOn ℝ 1 u V) :
    (W1p.gradient (w1pOfContDiffOn hΩ_bdd hV_open hcl_sub hu) : P2 → P2) =ᵐ[volume.restrict (Ω : Set P2)] ∇ u := by
  simp only [w1pOfContDiffOn, W1p.gradient_mk]
  exact MemLp.coeFn_toLp _

/-- Testing `energyFormH1 a 0 0 u` against `u⁺` equals `energyFormH1 a 0 0 u⁺ u⁺`. -/
private lemma energyFormH1_posPart_right_local {Ω : TopologicalSpace.Opens P2}
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} (u : W1p volume Ω 2) :
    energyFormH1 a 0 0 u (W1p.posPart (by norm_num) u) =
      energyFormH1 a 0 0 (W1p.posPart (by norm_num) u) (W1p.posPart (by norm_num) u) := by
  classical
  simp only [energyFormH1_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_posPart (W1p.value u), W1p.gradient_posPart_ae (by norm_num) u] with x hv hg
  have hval : W1p.value (W1p.posPart (by norm_num) u) x = max (W1p.value u x) 0 := by
    rw [W1p.value_posPart]; exact hv
  by_cases hx : 0 < W1p.value u x
  · have hjet : jetField (W1p.posPart (by norm_num) u) x = jetField u x := by
      rw [jetField_apply, hval, hg, max_eq_left hx.le,
        indicator_of_mem (s := {y | 0 < W1p.value u y}) hx, jetField_apply]
    rw [hjet]
  · have hjet : jetField (W1p.posPart (by norm_num) u) x = 0 := by
      rw [jetField_apply, hval, hg, max_eq_right (le_of_not_gt hx),
        indicator_of_notMem (s := {y | 0 < W1p.value u y}) hx]
      rfl
    rw [hjet]; simp only [map_zero]

/-- **Coercive weak maximum principle** (local self-contained proof, avoiding unbuilt `Weak.olean`). -/
private lemma value_nonpos_of_energyFormH1_nonpos_local {Ω : TopologicalSpace.Opens P2}
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam R : ℝ}
    (hell : UniformlyEllipticOn (Ω : Set P2) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hball : (Ω : Set P2) ⊆ ball (0 : P2) R)
    (_hR : 0 < R)
    {u : W1p volume Ω 2}
    (hpos_mem : W1p.posPart (by norm_num) u ∈ w1p0Submodule volume Ω 2)
    (hu : ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 u (v : W1p volume Ω 2) ≤ 0) :
    ∀ᵐ x ∂volume.restrict Ω, W1p.value u x ≤ 0 := by
  let p : W1p volume Ω 2 := W1p.posPart (by norm_num) u
  have hE_le : energyFormH1 a 0 0 p p ≤ 0 := by
    rw [← energyFormH1_posPart_right_local u]
    exact hu ⟨p, hpos_mem⟩
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) hell.upper_nonneg ha
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ hell.upper_bound hx η ξ)
    (beta := (0 : ℝ)) (fun _ _ ↦ by simp) (gamma := (0 : ℝ)) (fun _ _ ↦ by simp)
  obtain ⟨c, hc_pos, hcoerc⟩ := hell.isCoercive_energyFormH1L0_of_subset_ball (b := 0) (c := 0) ha
    aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := (0 : ℝ)) (fun _ _ ↦ by simp) (gamma := (0 : ℝ)) (fun _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) hball (by simp [hell.pos]) hcoeff
  have hp0 : p = 0 := by
    have hle : c * ‖p‖ * ‖p‖ ≤ 0 :=
      (hcoerc ⟨p, hpos_mem⟩).trans (by
        rw [energyFormH1L0_apply]; exact hE_le)
    have hsq0 : ‖p‖ ^ 2 = 0 := by
      have h' : c * ‖p‖ ^ 2 ≤ 0 := by linarith [show c * ‖p‖ ^ 2 = c * ‖p‖ * ‖p‖ by ring]
      exact le_antisymm (nonpos_of_mul_nonpos_right h' hc_pos) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  filter_upwards [Lp.coeFn_posPart (W1p.value u),
    show (W1p.value p : P2 → ℝ) =ᵐ[volume.restrict Ω] 0 by rw [hp0, W1p.value_zero]; exact Lp.coeFn_zero _ _ _]
    with x hx h0
  have hval : W1p.value p x = max (W1p.value u x) 0 := by rw [W1p.value_posPart]; exact hx
  rw [hval] at h0
  exact (max_le_iff.mp h0.le).1

/-- **Weak comparison principle** on a ball-contained domain `Ω ⊆ ball 0 R`. -/
private lemma value_le_of_energyFormH1_le_local {Ω : TopologicalSpace.Opens P2}
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam R : ℝ}
    (hell : UniformlyEllipticOn (Ω : Set P2) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hball : (Ω : Set P2) ⊆ ball (0 : P2) R)
    (_hR : 0 < R)
    {u w : W1p volume Ω 2}
    (hsub_mem : W1p.posPart (by norm_num) (u - w) ∈ w1p0Submodule volume Ω 2)
    (huw : ∀ v : W1p0 volume Ω 2,
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ W1p.value (v : W1p volume Ω 2) x) →
      energyFormH1 a 0 0 u (v : W1p volume Ω 2) ≤ energyFormH1 a 0 0 w (v : W1p volume Ω 2)) :
    ∀ᵐ x ∂volume.restrict Ω, W1p.value u x ≤ W1p.value w x := by
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) hell.upper_nonneg ha
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ hell.upper_bound hx η ξ)
    (beta := (0 : ℝ)) (fun _ _ ↦ by simp) (gamma := (0 : ℝ)) (fun _ _ ↦ by simp)
  obtain ⟨c, hc_pos, hcoerc⟩ := hell.isCoercive_energyFormH1L0_of_subset_ball (b := 0) (c := 0) ha
    aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := (0 : ℝ)) (fun _ _ ↦ by simp) (gamma := (0 : ℝ)) (fun _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) hball (by simp [hell.pos]) hcoeff
  have hle : ∀ᵐ x ∂volume.restrict Ω, W1p.value (u - w) x ≤ 0 := by
    let p : W1p volume Ω 2 := W1p.posPart (by norm_num) (u - w)
    have hE_le : energyFormH1 a 0 0 p p ≤ 0 := by
      rw [← energyFormH1_posPart_right_local (u - w)]
      have hlin : energyFormH1 a 0 0 (u - w) p =
          energyFormH1 a 0 0 u p - energyFormH1 a 0 0 w p := by
        have h1 := DFunLike.congr_fun (map_sub (energyFormH1L hcoeff) u w) p
        rw [sub_apply, energyFormH1L_apply, energyFormH1L_apply, energyFormH1L_apply] at h1
        exact h1
      rw [hlin]
      exact sub_nonpos.mpr (huw ⟨p, hsub_mem⟩ (by
        filter_upwards [Lp.coeFn_posPart (W1p.value (u - w))] with x hx
        have : W1p.value p x = max (W1p.value (u - w) x) 0 := by rw [W1p.value_posPart]; exact hx
        rw [this]; exact le_max_right _ _))
    have hp0 : p = 0 := by
      have hle' : c * ‖p‖ * ‖p‖ ≤ 0 :=
        (hcoerc ⟨p, hsub_mem⟩).trans (by
          rw [energyFormH1L0_apply]; exact hE_le)
      have hsq0 : ‖p‖ ^ 2 = 0 := by
        have h' : c * ‖p‖ ^ 2 ≤ 0 := by linarith [show c * ‖p‖ ^ 2 = c * ‖p‖ * ‖p‖ by ring]
        exact le_antisymm (nonpos_of_mul_nonpos_right h' hc_pos) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    filter_upwards [Lp.coeFn_posPart (W1p.value (u - w)),
      show (W1p.value p : P2 → ℝ) =ᵐ[volume.restrict Ω] 0 by rw [hp0, W1p.value_zero]; exact Lp.coeFn_zero _ _ _]
      with x hx h0
    have hval : W1p.value p x = max (W1p.value (u - w) x) 0 := by rw [W1p.value_posPart]; exact hx
    rw [hval] at h0
    exact (max_le_iff.mp (h0.le)).1
  filter_upwards [hle, W1p.value_sub_ae u w] with x hx hsub
  rw [hsub, Pi.sub_apply] at hx; linarith

/-- Polar unit radial vector `e_r(θ) = (cos θ, sin θ)`. -/
@[expose] public noncomputable def polarDir (θ : ℝ) : P2 :=
  Real.cos θ • p2E0 + Real.sin θ • p2E1

/-- Outward radial flux `-∫₀^{2π} ρ ⟨e_r(θ), a(ρ e_r(θ)) ∇u(ρ e_r(θ))⟩ dθ`. -/
@[expose] public noncomputable def fluxAt (a : P2 → Matrix (Fin 2) (Fin 2) ℝ) (u : P2 → ℝ) (ρ : ℝ) : ℝ :=
  -∫ θ in (0 : ℝ)..(2 * Real.pi),
    ρ * dotProduct (polarDir θ).ofLp (a (ρ • polarDir θ) *ᵥ (∇ u (ρ • polarDir θ)).ofLp)

/-- **Flux invariance for classical `a`-harmonic functions on an annulus** (2D polar FTC):
If `a` and `u` are `C¹` / `C²` on `annulusOpen r₁ r₂` and
`div(a ∇u) = ∂₀(a ∇u)₀ + ∂₁(a ∇u)₁ = 0` pointwise on `annulusOpen r₁ r₂`,
then `fluxAt a u` is constant on `Ioo r₁ r₂`. -/
private lemma fluxAt_eq_of_div_eq_zero {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {u : P2 → ℝ}
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) (annulusOpen r₁ r₂ : Set P2))
    (hu_cd : ContDiffOn ℝ 2 u (annulusOpen r₁ r₂ : Set P2))
    (hdiv : ∀ x ∈ (annulusOpen r₁ r₂ : Set P2),
      fderiv ℝ (fun y ↦ (a y *ᵥ (∇ u y).ofLp) 0) x p2E0 +
        fderiv ℝ (fun y ↦ (a y *ᵥ (∇ u y).ofLp) 1) x p2E1 = 0)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Ioo r₁ r₂) (hρ₂ : ρ₂ ∈ Ioo r₁ r₂) :
    fluxAt a u ρ₁ = fluxAt a u ρ₂ := by
  let V : P2 → Fin 2 → ℝ := fun y ↦ a y *ᵥ (∇ u y).ofLp
  let Ω : Set P2 := annulusOpen r₁ r₂
  have hΩ_open : IsOpen Ω := (annulusOpen r₁ r₂).isOpen
  have hV_cd (i : Fin 2) : ContDiffOn ℝ 1 (fun y ↦ V y i) Ω := by
    have hgu_cd : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ u y) Ω :=
      hu_cd.fderiv_of_isOpen hΩ_open (by norm_num)
    have h0 : ContDiffOn ℝ 1 (fun y ↦ (∇ u y) 0) Ω :=
      ((ContinuousLinearMap.apply ℝ ℝ p2E0).contDiff.comp_contDiffOn hgu_cd).congr fun y _ ↦
        p2_gradient_apply_0 u y
    have h1 : ContDiffOn ℝ 1 (fun y ↦ (∇ u y) 1) Ω :=
      ((ContinuousLinearMap.apply ℝ ℝ p2E1).contDiff.comp_contDiffOn hgu_cd).congr fun y _ ↦
        p2_gradient_apply_1 u y
    refine (((ha_cd i 0).mul h0).add ((ha_cd i 1).mul h1)).congr fun y _ ↦ ?_
    simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpolar_norm (θ : ℝ) : ‖polarDir θ‖ = 1 := by
    have hsq : ‖polarDir θ‖ ^ 2 = 1 := by
      rw [p2_norm_sq_eq]; simp [polarDir, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (polarDir θ)]
  have hpol_c : Continuous polarDir :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hmem_polar {ρ : ℝ} (hρ : ρ ∈ Ioo r₁ r₂) (θ : ℝ) : ρ • polarDir θ ∈ Ω := by
    have hρp : 0 < ρ := hr₁.trans_lt hρ.1
    change ρ • polarDir θ ∈ annulusOpen r₁ r₂
    rw [mem_annulusOpen, norm_smul, Real.norm_of_nonneg hρp.le, hpolar_norm, mul_one]
    exact hρ
  -- Show `HasDerivAt (fun ρ ↦ -fluxAt a u ρ) 0 ρ` for every `ρ ∈ Ioo r₁ r₂`.
  have hderiv_zero : ∀ ρ ∈ Ioo r₁ r₂,
      HasDerivAt (fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * dotProduct (polarDir θ).ofLp (V (r • polarDir θ))) 0 ρ := by
    intro ρ hρ
    have hρp : 0 < ρ := hr₁.trans_lt hρ.1
    let δ : ℝ := min (ρ - r₁) (r₂ - ρ) / 2
    have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hρ.1) (sub_pos.mpr hρ.2))
    have hcb_sub : Icc (ρ - δ) (ρ + δ) ⊆ Ioo r₁ r₂ := fun r hr ↦ by
      have h1 : δ ≤ (ρ - r₁) / 2 := by dsimp [δ]; linarith [min_le_left (ρ - r₁) (r₂ - ρ)]
      have h2 : δ ≤ (r₂ - ρ) / 2 := by dsimp [δ]; linarith [min_le_right (ρ - r₁) (r₂ - ρ)]
      exact ⟨by linarith [hr.1, hρ.1], by linarith [hr.2, hρ.2]⟩
    let F (r θ : ℝ) : ℝ := r * dotProduct (polarDir θ).ofLp (V (r • polarDir θ))
    let F' (r θ : ℝ) : ℝ :=
      (V (r • polarDir θ) 0 * Real.cos θ + V (r • polarDir θ) 1 * Real.sin θ) +
      r * ((fderiv ℝ (fun y ↦ V y 0) (r • polarDir θ) (polarDir θ)) * Real.cos θ +
           (fderiv ℝ (fun y ↦ V y 1) (r • polarDir θ) (polarDir θ)) * Real.sin θ)
    have hF_deriv : ∀ r ∈ Ioo r₁ r₂, ∀ θ : ℝ, HasDerivAt (fun s ↦ F s θ) (F' r θ) r := by
      intro r hr θ
      have hpos_d : HasDerivAt (fun s : ℝ ↦ s • polarDir θ) (polarDir θ) r := by
        simpa using (hasDerivAt_id r).smul_const (polarDir θ)
      have hV0_f : HasFDerivAt (fun y : P2 ↦ V y 0) (fderiv ℝ (fun y : P2 ↦ V y 0) (r • polarDir θ))
          (r • polarDir θ) :=
        (((hV_cd 0).contDiffAt (hΩ_open.mem_nhds (hmem_polar hr θ))).differentiableAt one_ne_zero).hasFDerivAt
      have hV1_f : HasFDerivAt (fun y : P2 ↦ V y 1) (fderiv ℝ (fun y : P2 ↦ V y 1) (r • polarDir θ))
          (r • polarDir θ) :=
        (((hV_cd 1).contDiffAt (hΩ_open.mem_nhds (hmem_polar hr θ))).differentiableAt one_ne_zero).hasFDerivAt
      have hV0_d := hV0_f.comp_hasDerivAt r hpos_d
      have hV1_d := hV1_f.comp_hasDerivAt r hpos_d
      have hdot : (fun s : ℝ ↦ F s θ) =
          fun s ↦ s * (V (s • polarDir θ) 0 * Real.cos θ + V (s • polarDir θ) 1 * Real.sin θ) := by
        ext s; simp [F, dotProduct, Fin.sum_univ_two, polarDir, mul_comm]
      rw [hdot]
      refine ((hasDerivAt_id r).mul ((hV0_d.mul_const (Real.cos θ)).add
        (hV1_d.mul_const (Real.sin θ)))).congr_deriv ?_
      simp only [F', Pi.add_apply, Function.comp_apply, id_eq]; ring
    have hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Icc (ρ - δ) (ρ + δ) ×ˢ Icc 0 (2 * Real.pi)) := by
      have hmap_cont : Continuous (fun p : ℝ × ℝ ↦ p.1 • polarDir p.2) :=
        continuous_fst.smul (hpol_c.comp continuous_snd)
      have hmaps : MapsTo (fun p : ℝ × ℝ ↦ p.1 • polarDir p.2)
          (Icc (ρ - δ) (ρ + δ) ×ˢ Icc 0 (2 * Real.pi)) Ω := fun p hp ↦ hmem_polar (hcb_sub hp.1) p.2
      have hV_c (i : Fin 2) : ContinuousOn (fun p : ℝ × ℝ ↦ V (p.1 • polarDir p.2) i)
          (Icc (ρ - δ) (ρ + δ) ×ˢ Icc 0 (2 * Real.pi)) :=
        (hV_cd i).continuousOn.comp hmap_cont.continuousOn hmaps
      have hdV_c (i : Fin 2) : ContinuousOn (fun p : ℝ × ℝ ↦
          fderiv ℝ (fun y ↦ V y i) (p.1 • polarDir p.2) (polarDir p.2))
          (Icc (ρ - δ) (ρ + δ) ×ˢ Icc 0 (2 * Real.pi)) := by
        have hfd := (hV_cd i).continuousOn_fderiv_of_isOpen hΩ_open le_rfl
        have hcomp_fd : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ V y i) (p.1 • polarDir p.2))
            (Icc (ρ - δ) (ρ + δ) ×ˢ Icc 0 (2 * Real.pi)) :=
          hfd.comp hmap_cont.continuousOn hmaps
        exact hcomp_fd.clm_apply (hpol_c.comp continuous_snd).continuousOn
      exact (((hV_c 0).mul (Real.continuous_cos.comp continuous_snd).continuousOn).add
        ((hV_c 1).mul (Real.continuous_sin.comp continuous_snd).continuousOn)).add
        (continuous_fst.continuousOn.mul
          (((hdV_c 0).mul (Real.continuous_cos.comp continuous_snd).continuousOn).add
           ((hdV_c 1).mul (Real.continuous_sin.comp continuous_snd).continuousOn)))
    have hK_comp : IsCompact (Icc (ρ - δ) (ρ + δ) ×ˢ Icc 0 (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont
    have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := 0) (b := 2 * Real.pi)
      (F := F) (F' := F') (x₀ := ρ) (s := ball ρ δ) (bound := fun _ ↦ M)
      (Metric.ball_mem_nhds ρ hδ)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds ρ hδ) fun r hr_ball ↦ by
        have hr : r ∈ Ioo r₁ r₂ := hcb_sub (by
          have : |r - ρ| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hr_ball
          exact ⟨by linarith [(abs_lt.mp this).1], by linarith [(abs_lt.mp this).2]⟩)
        have hmap : Continuous (fun θ : ℝ ↦ r • polarDir θ) := hpol_c.const_smul r
        have hVc (i : Fin 2) : Continuous fun θ ↦ V (r • polarDir θ) i :=
          (hV_cd i).continuousOn.comp_continuous hmap (fun θ ↦ hmem_polar hr θ)
        have hFc : Continuous fun θ ↦ F r θ :=
          ((continuous_const (y := r)).mul ((Real.continuous_cos.mul (hVc 0)).add
            (Real.continuous_sin.mul (hVc 1)))).congr fun θ ↦ by
              simp [F, dotProduct, Fin.sum_univ_two, polarDir]
        exact hFc.aestronglyMeasurable)
      (by
        have hmap : Continuous (fun θ : ℝ ↦ ρ • polarDir θ) := hpol_c.const_smul ρ
        have hVc (i : Fin 2) : Continuous fun θ ↦ V (ρ • polarDir θ) i :=
          (hV_cd i).continuousOn.comp_continuous hmap (fun θ ↦ hmem_polar hρ θ)
        exact (((continuous_const (y := ρ)).mul ((Real.continuous_cos.mul (hVc 0)).add
          (Real.continuous_sin.mul (hVc 1)))).congr fun θ ↦ by
            simp [F, dotProduct, Fin.sum_univ_two, polarDir]).intervalIntegrable 0 (2 * Real.pi))
      (by
        have hsub : ∀ θ ∈ Icc 0 (2 * Real.pi), (ρ, θ) ∈ Icc (ρ - δ) (ρ + δ) ×ˢ Icc 0 (2 * Real.pi) :=
          fun θ hθ ↦ ⟨⟨by linarith, by linarith⟩, hθ⟩
        have hc : ContinuousOn (fun θ ↦ F' ρ θ) (uIoc 0 (2 * Real.pi)) := by
          rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
          exact (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn hsub).mono Ioc_subset_Icc_self
        exact hc.aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun θ hθ r hr ↦ by
        have hrc : r ∈ Icc (ρ - δ) (ρ + δ) := by
          have : |r - ρ| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hr
          exact ⟨by linarith [(abs_lt.mp this).1], by linarith [(abs_lt.mp this).2]⟩
        have hθc : θ ∈ Icc 0 (2 * Real.pi) := by
          rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
          exact Ioc_subset_Icc_self hθ
        exact hM (r, θ) ⟨hrc, hθc⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ r hr ↦ by
        have hrc : r ∈ Icc (ρ - δ) (ρ + δ) := by
          have : |r - ρ| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hr
          exact ⟨by linarith [(abs_lt.mp this).1], by linarith [(abs_lt.mp this).2]⟩
        exact hF_deriv r (hcb_sub hrc) θ)
    -- Show `∫ θ in 0..2π, F' ρ θ = 0` by noticing `F' ρ θ = -∂_θ (-V₀ sin θ + V₁ cos θ)`.
    let G (θ : ℝ) : ℝ := -(V (ρ • polarDir θ) 0) * Real.sin θ + V (ρ • polarDir θ) 1 * Real.cos θ
    have hG_deriv (θ : ℝ) : HasDerivAt G (-(F' ρ θ)) θ := by
      have hp_d : HasDerivAt (fun t : ℝ ↦ ρ • polarDir t)
          (ρ • ((-Real.sin θ) • p2E0 + Real.cos θ • p2E1)) θ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos t • p2E0) ((-Real.sin θ) • p2E0) θ :=
          (Real.hasDerivAt_cos θ).smul_const p2E0
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t • p2E1) (Real.cos θ • p2E1) θ :=
          (Real.hasDerivAt_sin θ).smul_const p2E1
        exact (h1.add h2).const_smul ρ
      have hV0_d := HasFDerivAt.comp_hasDerivAt θ
        (((hV_cd 0).contDiffAt (hΩ_open.mem_nhds (hmem_polar hρ θ))).differentiableAt one_ne_zero).hasFDerivAt
        hp_d
      have hV1_d := HasFDerivAt.comp_hasDerivAt θ
        (((hV_cd 1).contDiffAt (hΩ_open.mem_nhds (hmem_polar hρ θ))).differentiableAt one_ne_zero).hasFDerivAt
        hp_d
      have hGd : HasDerivAt G
          (-(fderiv ℝ (fun y ↦ V y 0) (ρ • polarDir θ) (ρ • ((-Real.sin θ) • p2E0 + Real.cos θ • p2E1))) *
              Real.sin θ +
            -(V (ρ • polarDir θ) 0) * Real.cos θ +
            (fderiv ℝ (fun y ↦ V y 1) (ρ • polarDir θ) (ρ • ((-Real.sin θ) • p2E0 + Real.cos θ • p2E1)) *
                Real.cos θ +
              V (ρ • polarDir θ) 1 * -Real.sin θ)) θ :=
        (hV0_d.neg.mul (Real.hasDerivAt_sin θ)).add (hV1_d.mul (Real.hasDerivAt_cos θ))
      refine hGd.congr_deriv ?_
      have hdiv_x := hdiv (ρ • polarDir θ) (hmem_polar hρ θ)
      simp only [F', polarDir, map_add, map_smul, smul_eq_mul] at hdiv_x ⊢
      have h1 :
          ρ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
              (fderiv ℝ (fun y ↦ V y 0) (ρ • (Real.cos θ • p2E0 + Real.sin θ • p2E1)) p2E0 +
               fderiv ℝ (fun y ↦ V y 1) (ρ • (Real.cos θ • p2E0 + Real.sin θ • p2E1)) p2E1) = 0 := by
        rw [hdiv_x, mul_zero]
      linarith [h1, Real.sin_sq_add_cos_sq θ]
    have hF'_int0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), F' ρ θ = 0 := by
      have hc : Continuous fun θ : ℝ ↦ -(F' ρ θ) := by
        have hmap : Continuous (fun θ : ℝ ↦ ρ • polarDir θ) := hpol_c.const_smul ρ
        have hVc (i : Fin 2) : Continuous fun θ ↦ V (ρ • polarDir θ) i :=
          (hV_cd i).continuousOn.comp_continuous hmap (fun θ ↦ hmem_polar hρ θ)
        have hdVc (i : Fin 2) : Continuous fun θ ↦ fderiv ℝ (fun y ↦ V y i) (ρ • polarDir θ) (polarDir θ) :=
          ((hV_cd i).continuousOn_fderiv_of_isOpen hΩ_open le_rfl |>.comp_continuous hmap
            (fun θ ↦ hmem_polar hρ θ)).clm_apply hpol_c
        exact ((((hVc 0).mul Real.continuous_cos).add ((hVc 1).mul Real.continuous_sin)).add
          (continuous_const.mul (((hdVc 0).mul Real.continuous_cos).add
            ((hdVc 1).mul Real.continuous_sin)))).neg
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ ↦ hG_deriv θ) (hc.intervalIntegrable 0 (2 * Real.pi))
      have hper : G (2 * Real.pi) = G 0 := by
        simp [G, polarDir, Real.cos_two_pi, Real.sin_two_pi]
      rw [hper, sub_self, intervalIntegral.integral_neg] at hftc
      linarith
    rw [hF'_int0] at hdiff_int
    exact hdiff_int.2
  have hconst : ∀ ρ₁ ∈ Ioo r₁ r₂, ∀ ρ₂ ∈ Ioo r₁ r₂,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ρ₁ * dotProduct (polarDir θ).ofLp (V (ρ₁ • polarDir θ))) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ρ₂ * dotProduct (polarDir θ).ofLp (V (ρ₂ • polarDir θ))) :=
    fun a ha b hb ↦ (convex_Ioo r₁ r₂).is_const_of_fderivWithin_eq_zero
      (fun ρ hρ ↦ (hderiv_zero ρ hρ).differentiableAt.differentiableWithinAt)
      (fun ρ hρ ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioo hρ, (hderiv_zero ρ hρ).hasFDerivAt.fderiv]
        exact ContinuousLinearMap.ext fun v ↦ by simp) ha hb
  dsimp only [fluxAt]
  exact congrArg Neg.neg (hconst ρ₁ hρ₁ ρ₂ hρ₂)

/-! ### Variable-coefficient Green's identity, radial barriers, and Dirichlet potentials -/

/-- Variable-coefficient divergence-form operator `div(a ∇g) = ∂₀(a ∇g)₀ + ∂₁(a ∇g)₁`. -/
@[expose] public noncomputable def varDivGrad (a : P2 → Matrix (Fin 2) (Fin 2) ℝ) (g : P2 → ℝ) (x : P2) : ℝ :=
  fderiv ℝ (fun y ↦ (a y *ᵥ (∇ g y).ofLp) 0) x p2E0 +
    fderiv ℝ (fun y ↦ (a y *ᵥ (∇ g y).ofLp) 1) x p2E1

private lemma continuousOn_varDivGrad {Ω : Set P2} (hΩ : IsOpen Ω)
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {g : P2 → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Ω)
    (hg : ContDiffOn ℝ 2 g Ω) :
    ContinuousOn (varDivGrad a g) Ω := by
  have hgu : ContDiffOn ℝ 1 (fderiv ℝ g) Ω := hg.fderiv_of_isOpen hΩ (by norm_num)
  have hcomp (k : Fin 2) : ContDiffOn ℝ 1 (fun y ↦ (a y *ᵥ (∇ g y).ofLp) k) Ω := by
    have h0 : ContDiffOn ℝ 1 (fun y ↦ (∇ g y) 0) Ω :=
      ((ContinuousLinearMap.apply ℝ ℝ p2E0).contDiff.comp_contDiffOn hgu).congr fun y _ ↦
        p2_gradient_apply_0 g y
    have h1 : ContDiffOn ℝ 1 (fun y ↦ (∇ g y) 1) Ω :=
      ((ContinuousLinearMap.apply ℝ ℝ p2E1).contDiff.comp_contDiffOn hgu).congr fun y _ ↦
        p2_gradient_apply_1 g y
    refine (((ha k 0).mul h0).add ((ha k 1).mul h1)).congr fun y _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hd0 := ((hcomp 0).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply
    (continuousOn_const (c := p2E0))
  have hd1 := ((hcomp 1).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply
    (continuousOn_const (c := p2E1))
  exact hd0.add hd1

/-- **Variable-coefficient Green's identity** for a `C¹` coefficient matrix `a` and `C²` function
`g` on an open set `V ⊇ Ω`, tested against a compactly supported smooth function `φ : 𝓓(Ω, ℝ)`. -/
private lemma energyFormH1_ofTestFunctionₗ_eq_neg_integral_varDivGrad
    {Ω : TopologicalSpace.Opens P2}
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {g : P2 → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) (Ω : Set P2))
    (hg : ContDiffOn ℝ 2 g (Ω : Set P2))
    {u : W1p volume Ω 2}
    (hug : (W1p.value u : P2 → ℝ) =ᵐ[volume.restrict (Ω : Set P2)] g)
    (φ : TestFunction Ω ℝ ⊤) :
    energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      -∫ x in (Ω : Set P2), φ x * varDivGrad a g x := by
  have hgrad := W1p.gradient_ae_eq_of_contDiffOn u (hg.of_le one_le_two) hug
  let q : Fin 2 → P2 → ℝ := fun k y ↦ (a y *ᵥ (∇ g y).ofLp) k
  have hgu : ContDiffOn ℝ 1 (fderiv ℝ g) (Ω : Set P2) := hg.fderiv_of_isOpen Ω.isOpen (by norm_num)
  have hq (k : Fin 2) : ContDiffOn ℝ 1 (q k) (Ω : Set P2) := by
    have h0 : ContDiffOn ℝ 1 (fun y ↦ (∇ g y) 0) (Ω : Set P2) :=
      ((ContinuousLinearMap.apply ℝ ℝ p2E0).contDiff.comp_contDiffOn hgu).congr fun y _ ↦
        p2_gradient_apply_0 g y
    have h1 : ContDiffOn ℝ 1 (fun y ↦ (∇ g y) 1) (Ω : Set P2) :=
      ((ContinuousLinearMap.apply ℝ ℝ p2E1).contDiff.comp_contDiffOn hgu).congr fun y _ ↦
        p2_gradient_apply_1 g y
    refine (((ha k 0).mul h0).add ((ha k 1).mul h1)).congr fun y _ ↦ ?_
    simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let b : Fin 2 → P2 := ![p2E0, p2E1]
  have hqd (k : Fin 2) : LocallyIntegrableOn (fun x ↦ fderiv ℝ (q k) x (b k)) (Ω : Set P2) volume :=
    (((hq k).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const).locallyIntegrableOn
      Ω.isOpen.measurableSet
  have hqweak (k : Fin 2) :
      HasWeakLineDerivOn volume Ω (q k) (fun x ↦ fderiv ℝ (q k) x (b k)) (b k) :=
    hasWeakLineDerivOn_of_hasLineDerivAt
      ((hq k).continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) (hqd k)
      (fun x hx ↦ by
        have hd := ((hq k).differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
        simpa [hd.lineDeriv_eq_fderiv] using hd.lineDifferentiableAt.hasLineDerivAt)
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc ∫ x in (Ω : Set P2), matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x) (W1p.gradient u x)
      = ∫ x in (Ω : Set P2), matrixBilinearForm (a x) (∇ (φ : P2 → ℝ) x) (∇ g x) := by
          refine integral_congr_ae ?_
          filter_upwards [hgrad, gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx hφx
          rw [W1p.gradient_ofTestFunctionₗ, hφx, hx]
    _ = ∫ x, matrixBilinearForm (a x) (∇ (φ : P2 → ℝ) x) (∇ g x) :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [gradient_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), map_zero, zero_apply]
    _ = ∑ k : Fin 2, ∫ x, lineDeriv ℝ (φ : P2 → ℝ) x (b k) * q k x := by
          have hint (k : Fin 2) : Integrable (fun x ↦ lineDeriv ℝ (φ : P2 → ℝ) x (b k) * q k x) volume := by
            simpa only [smul_eq_mul] using
              integrable_lineDeriv_smul_of_locallyIntegrableOn (hqweak k).locallyIntegrableOn φ (b k)
          rw [← integral_finsetSum _ fun k _ ↦ hint k]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          have hφd (v : P2) : lineDeriv ℝ (φ : P2 → ℝ) x v = fderiv ℝ (φ : P2 → ℝ) x v :=
            (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
          dsimp only
          rw [matrixBilinearForm_apply, Fin.sum_univ_two]
          simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, hφd,
            ← p2_gradient_apply_0, ← p2_gradient_apply_1, q, dotProduct, Fin.sum_univ_two]
    _ = -∫ x, φ x * varDivGrad a g x := by
          have hstep (k : Fin 2) : ∫ x, lineDeriv ℝ (φ : P2 → ℝ) x (b k) * q k x =
              -∫ x, φ x * fderiv ℝ (q k) x (b k) := by
            simpa only [smul_eq_mul] using
              (hqweak k).integral_lineDeriv_smul_eq_neg_integral_smul φ
          simp_rw [hstep]
          rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun k _ ↦ by
            simpa only [smul_eq_mul] using φ.integrable_smul (hqd k)]
          congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp only [Fin.sum_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one, varDivGrad, q]
          ring
    _ = -∫ x in (Ω : Set P2), φ x * varDivGrad a g x := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            simp [φ.zero_on_compl hx]]

/-- **Variable-coefficient Green's identity** extended by density to all `v ∈ W^{1,2}_0(Ω)` when
`a` is `C¹` and `g` is `C²` on an open neighborhood `V ⊇ closure Ω`. -/
private lemma energyFormH1_eq_neg_integral_varDivGrad_of_mem_w1p0
    {Ω : TopologicalSpace.Opens P2} (hΩ_bdd : Bornology.IsBounded (Ω : Set P2))
    {V : Set P2} (hV_open : IsOpen V) (hcl_sub : closure (Ω : Set P2) ⊆ V)
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {g : P2 → ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Ω : Set P2) a lam Lam)
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) V)
    (hg_cd : ContDiffOn ℝ 2 g V)
    {v : W1p volume Ω 2} (hv : v ∈ w1p0Submodule volume Ω 2) :
    energyFormH1 a 0 0 (w1pOfContDiffOn hΩ_bdd hV_open hcl_sub (hg_cd.of_le one_le_two)) v =
      -∫ x in (Ω : Set P2), W1p.value v x * varDivGrad a g x := by
  let hK : IsCompact (closure (Ω : Set P2)) := hΩ_bdd.isCompact_closure
  let hfin : IsFiniteMeasure (volume.restrict (Ω : Set P2)) :=
    isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  have ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set P2)) := by
    have hcont : ContinuousOn (fun x i j ↦ a x i j) V :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (ha_cd i j).continuousOn
    have hm : AEStronglyMeasurable (fun x i j ↦ a x i j) (volume.restrict (Ω : Set P2)) :=
      (hcont.mono (subset_closure.trans hcl_sub)).aestronglyMeasurable Ω.isOpen.measurableSet
    exact hm
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) hell.upper_nonneg ha_meas
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ hell.upper_bound hx η ξ)
    (beta := (0 : ℝ)) (fun _ _ ↦ by simp) (gamma := (0 : ℝ)) (fun _ _ ↦ by simp)
  have hdiv_cont : ContinuousOn (varDivGrad a g) V := continuousOn_varDivGrad hV_open ha_cd hg_cd
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hdiv_cont.mono hcl_sub)
  have hdiv_mem : MemLp (varDivGrad a g) 2 (volume.restrict (Ω : Set P2)) :=
    MemLp.of_bound
      ((hdiv_cont.mono (subset_closure.trans hcl_sub)).aestronglyMeasurable Ω.isOpen.measurableSet)
      M (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ hM x (subset_closure hx))
  let u := w1pOfContDiffOn hΩ_bdd hV_open hcl_sub (hg_cd.of_le one_le_two)
  have hL1_cont : Continuous fun w : W1p volume Ω 2 ↦ energyFormH1 a 0 0 u w := by
    have heq : (fun w ↦ energyFormH1 a 0 0 u w) = fun w ↦ energyFormH1L hcoeff u w :=
      funext fun w ↦ (energyFormH1L_apply hcoeff u w).symm
    rw [heq]; exact (energyFormH1L hcoeff u).continuous
  have hL2_cont : Continuous fun w : W1p volume Ω 2 ↦
      -∫ x in (Ω : Set P2), W1p.value w x * varDivGrad a g x := by
    have heq : (fun w : W1p volume Ω 2 ↦ -∫ x in (Ω : Set P2), W1p.value w x * varDivGrad a g x) =
        fun w ↦ -inner ℝ (W1p.valueL w) (hdiv_mem.toLp (varDivGrad a g)) := by
      ext w; congr 1
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdiv_mem.coeFn_toLp] with x hx
      simp [W1p.valueL_apply, hx, mul_comm]
    rw [heq]
    exact ((continuous_inner (𝕜 := ℝ)).comp (W1p.valueL.continuous.prodMk continuous_const)).neg
  refine w1p0Submodule_subset_of_isClosed (isClosed_eq hL1_cont hL2_cont) ?_ hv
  intro φ
  have h1 := energyFormH1_ofTestFunctionₗ_eq_neg_integral_varDivGrad
    (fun i j ↦ (ha_cd i j).mono (subset_closure.trans hcl_sub))
    (hg_cd.mono (subset_closure.trans hcl_sub))
    (w1pOfContDiffOn_value_ae hΩ_bdd hV_open hcl_sub (hg_cd.of_le one_le_two)) φ
  refine h1.trans (congrArg Neg.neg (integral_congr_ae ?_))
  filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
  simp [W1p.value_ofTestFunctionₗ, hx]

/-- A `C²` weak solution of `-div(a ∇g) = 0` with `C¹` coefficients `a` satisfies
`varDivGrad a g x = 0` at every point of `Ω`. -/
private lemma varDivGrad_eq_zero_of_weak {Ω : TopologicalSpace.Opens P2}
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {g : P2 → ℝ}
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) (Ω : Set P2))
    (hg_cd : ContDiffOn ℝ 2 g (Ω : Set P2))
    {u : W1p volume Ω 2}
    (hug : (W1p.value u : P2 → ℝ) =ᵐ[volume.restrict (Ω : Set P2)] g)
    (hu : ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 u (v : W1p volume Ω 2) = 0) :
    ∀ x ∈ (Ω : Set P2), varDivGrad a g x = 0 := by
  have hD := continuousOn_varDivGrad Ω.isOpen ha_cd hg_cd
  have hDl : LocallyIntegrableOn (varDivGrad a g) (Ω : Set P2) volume :=
    hD.locallyIntegrableOn Ω.isOpen.measurableSet
  have hzero : ∀ᵐ x ∂volume, x ∈ (Ω : Set P2) → varDivGrad a g x = 0 := by
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hDl fun φ hφ hφc hφs ↦ ?_
    let ψ : TestFunction Ω ℝ ⊤ := ⟨φ, hφ, hφc, hφs⟩
    have he := energyFormH1_ofTestFunctionₗ_eq_neg_integral_varDivGrad ha_cd hg_cd hug ψ
    rw [hu ⟨W1p.ofTestFunctionₗ volume Ω 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩] at he
    have hset : ∫ x in (Ω : Set P2), ψ x * varDivGrad a g x =
        ∫ x, φ x * varDivGrad a g x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [ψ.zero_on_compl hx]]
      rfl
    rw [hset] at he
    simpa only [smul_eq_mul] using neg_eq_zero.mp he.symm
  have hae : varDivGrad a g =ᵐ[volume.restrict (Ω : Set P2)] 0 :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).mpr hzero
  exact Measure.eqOn_open_of_ae_eq hae Ω.isOpen hD continuousOn_const

/-- For any `C¹` radial profile `η` on `[r₁, r₂]` and classical `a`-harmonic function `g` on
`annulusOpen r₁ r₂`,
`∫_{A(r₁, r₂)} ⟨∇(η ∘ ‖·‖), a ∇g⟩ = (η r₁ - η r₂) * fluxAt a g ρ`. -/
private lemma setIntegral_radial_mul_fluxAt {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (_hr₁₂ : r₁ < r₂)
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {g : P2 → ℝ} {η : ℝ → ℝ}
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) (annulusOpen r₁ r₂ : Set P2))
    (hg_cd : ContDiffOn ℝ 2 g (annulusOpen r₁ r₂ : Set P2))
    (hdiv : ∀ x ∈ (annulusOpen r₁ r₂ : Set P2), varDivGrad a g x = 0)
    (hη_cd : ContDiff ℝ 1 η)
    {ρ : ℝ} (hρ : ρ ∈ Ioo r₁ r₂)
    {s₁ s₂ : ℝ} (hs₁ : r₁ < s₁) (hs₁₂ : s₁ < s₂) (hs₂ : s₂ < r₂)
    (hη_const1 : ∀ t, t ≤ s₁ → η t = η s₁)
    (hη_const2 : ∀ t, s₂ ≤ t → η t = η s₂) :
    ∫ x in (annulusOpen r₁ r₂ : Set P2),
      matrixBilinearForm (a x) (∇ (fun y : P2 ↦ η ‖y‖) x) (∇ g x) =
      (η s₁ - η s₂) * fluxAt a g ρ := by
  let Ω : Set P2 := annulusOpen r₁ r₂
  have hpol_norm (θ : ℝ) : ‖polarDir θ‖ = 1 := by
    have hsq : ‖polarDir θ‖ ^ 2 = 1 := by
      rw [p2_norm_sq_eq]; simp [polarDir, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (polarDir θ)]
  have hpol_c : Continuous polarDir :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hpol_grad : ∀ x : P2, x ∈ Ω →
      ∇ (fun y : P2 ↦ η ‖y‖) x = (deriv η ‖x‖ / ‖x‖) • x := by
    intro x hx
    have hx' := mem_annulusOpen.mp hx
    have hxn : 0 < ‖x‖ := hr₁.trans hx'.1
    have hηd : HasDerivAt η (deriv η ‖x‖) ‖x‖ := (hη_cd.differentiable one_ne_zero ‖x‖).hasDerivAt
    have hnd : HasFDerivAt (fun y : P2 ↦ ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
      have hsq : HasFDerivAt (fun y : P2 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
        have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
        refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (real_inner_self_eq_norm_sq y).symm)).congr_fderiv ?_
        ext v; simp [real_inner_comm, two_mul]
      have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
        Real.hasDerivAt_sqrt (sq_pos_of_pos hxn).ne'
      have hc := hsqrt.comp_hasFDerivAt x hsq
      have hceq : (Real.sqrt ∘ fun y : P2 ↦ ‖y‖ ^ 2) = fun y ↦ ‖y‖ :=
        funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
      rw [hceq] at hc
      refine hc.congr_fderiv ?_
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
        Real.sqrt_sq hxn.le, real_inner_smul_left]
      field_simp [hxn.ne']
    have hfd : HasFDerivAt (fun y : P2 ↦ η ‖y‖) (innerSL ℝ ((deriv η ‖x‖ / ‖x‖) • x)) x := by
      refine (hηd.comp_hasFDerivAt x hnd).congr_fderiv ?_
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hdη_cont : Continuous (deriv η) := hη_cd.continuous_deriv le_rfl
  let F : P2 → ℝ := fun x ↦ matrixBilinearForm (a x) (∇ (fun y : P2 ↦ η ‖y‖) x) (∇ g x)
  have hF_cont : ContinuousOn F Ω := by
    have hfd_g : ContinuousOn (fderiv ℝ g) Ω :=
      hg_cd.continuousOn_fderiv_of_isOpen (annulusOpen r₁ r₂).isOpen (by norm_num)
    have hgg : ContinuousOn (∇ g) Ω :=
      ContinuousOn.congr (f := fun x ↦ (fderiv ℝ g x p2E0) • p2E0 + (fderiv ℝ g x p2E1) • p2E1)
        ((((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd_g).smul continuousOn_const).add
          (((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd_g).smul continuousOn_const))
        fun x _ ↦ by dsimp only; rw [← p2_gradient_apply_0 g x, ← p2_gradient_apply_1 g x, ← p2_eq_lin_comb]
    have hgη : ContinuousOn (fun x : P2 ↦ (deriv η ‖x‖ / ‖x‖) • x) Ω :=
      ((hdη_cont.comp continuous_norm).continuousOn.div
        continuous_norm.continuousOn fun x hx ↦ (hr₁.trans (mem_annulusOpen.mp hx).1).ne').smul
        continuousOn_id
    have hterm (i j : Fin 2) : ContinuousOn (fun x : P2 ↦
        ((deriv η ‖x‖ / ‖x‖) • x) i * a x i j * (∇ g x) j) Ω :=
      (((EuclideanSpace.proj i).continuous.comp_continuousOn hgη).mul
        ((ha_cd i j).continuousOn)).mul
        ((EuclideanSpace.proj j).continuous.comp_continuousOn hgg)
    refine (((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))).congr fun x hx ↦ ?_
    simp only [F, hpol_grad x hx, matrixBilinearForm_apply, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, Pi.add_apply]
    ring
  have hdη_zero : ∀ r, (r < s₁ ∨ s₂ < r) → deriv η r = 0 := by
    intro r hr
    rcases hr with h1 | h2
    · have heq : η =ᶠ[𝓝 r] fun _ ↦ η s₁ :=
        Filter.eventually_of_mem (Iio_mem_nhds h1) fun t ht ↦ hη_const1 t ht.le
      rw [heq.deriv_eq, deriv_const]
    · have heq : η =ᶠ[𝓝 r] fun _ ↦ η s₂ :=
        Filter.eventually_of_mem (Ioi_mem_nhds h2) fun t ht ↦ hη_const2 t ht.le
      rw [heq.deriv_eq, deriv_const]
  have hF_zero_out : ∀ x ∈ Ω, (‖x‖ < s₁ ∨ s₂ < ‖x‖) → F x = 0 := fun x hx h ↦ by
    simp only [F, hpol_grad x hx, hdη_zero ‖x‖ h, zero_div, zero_smul, map_zero, zero_apply]
  have hsymm_eq (p : ℝ × ℝ) : p2ToComplex.symm (Complex.polarCoord.symm p) = p.1 • polarDir p.2 := by
    ext i; fin_cases i <;>
      simp [Complex.polarCoord_symm_apply, polarDir, mul_comm,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hmem_polar {r : ℝ} (hr : r ∈ Ioo r₁ r₂) (θ : ℝ) : r • polarDir θ ∈ Ω :=
    mem_annulusOpen.mpr ⟨by rw [norm_smul, Real.norm_of_nonneg (hr₁.trans hr.1).le, hpol_norm, mul_one]; exact hr.1,
      by rw [norm_smul, Real.norm_of_nonneg (hr₁.trans hr.1).le, hpol_norm, mul_one]; exact hr.2⟩
  -- Rewrite via `Complex.integral_comp_polarCoord_symm` on the compact sub-rectangle `[s₁, s₂] × [-π, π]`.
  let R_sub : Set (ℝ × ℝ) := Icc s₁ s₂ ×ˢ Ioo (-Real.pi) Real.pi
  let R_cl : Set (ℝ × ℝ) := Icc s₁ s₂ ×ˢ Icc (-Real.pi) Real.pi
  let G : ℝ × ℝ → ℝ := fun p ↦ p.1 * F (p.1 • polarDir p.2)
  have hG_cont : ContinuousOn G R_cl := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ p.1 • polarDir p.2) :=
      continuous_fst.smul (hpol_c.comp continuous_snd)
    have hmaps : MapsTo (fun p : ℝ × ℝ ↦ p.1 • polarDir p.2) R_cl Ω := fun p hp ↦
      hmem_polar ⟨hs₁.trans_le hp.1.1, hp.1.2.trans_lt hs₂⟩ p.2
    exact continuous_fst.continuousOn.mul (hF_cont.comp hmap.continuousOn hmaps)
  have hG_int_R : IntegrableOn G R_sub volume :=
    (hG_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hpol_int : ∫ x in Ω, F x =
      ∫ r in Icc s₁ s₂, ∫ θ in Ioo (-Real.pi) Real.pi, G (r, θ) := by
    have h1 : ∫ x in Ω, F x = ∫ z in p2ToComplex '' Ω, F (p2ToComplex.symm z) := by
      have h := p2ToComplex.measurePreserving.setIntegral_image_emb
        p2ToComplex.toHomeomorph.measurableEmbedding (fun z ↦ F (p2ToComplex.symm z)) Ω
      simpa only [← p2ToComplex_apply, p2ToComplex.symm_apply_apply] using h.symm
    rw [h1]
    have h2 := Complex.integral_comp_polarCoord_symm (fun z : ℂ ↦
      (p2ToComplex '' Ω).indicator (fun w ↦ F (p2ToComplex.symm w)) z)
    have hlhs : ∫ z : ℂ, (p2ToComplex '' Ω).indicator (fun w ↦ F (p2ToComplex.symm w)) z =
        ∫ z in p2ToComplex '' Ω, F (p2ToComplex.symm z) :=
      integral_indicator (p2ToComplex.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
        (annulusOpen r₁ r₂).isOpen.measurableSet)
    rw [hlhs] at h2
    rw [← h2]
    have hpt_eq : Set.EqOn
        (fun p : ℝ × ℝ ↦ p.1 • (p2ToComplex '' Ω).indicator (fun w ↦ F (p2ToComplex.symm w)) (Complex.polarCoord.symm p))
        (R_sub.indicator G) polarCoord.target := by
      intro p hp
      dsimp only
      rw [polarCoord_target] at hp
      by_cases hpr : p.1 ∈ Icc s₁ s₂
      · have hpR : p ∈ R_sub := ⟨hpr, hp.2⟩
        have hm : p.1 • polarDir p.2 ∈ Ω := hmem_polar ⟨hs₁.trans_le hpr.1, hpr.2.trans_lt hs₂⟩ p.2
        have hmC : Complex.polarCoord.symm p ∈ p2ToComplex '' Ω :=
          ⟨p.1 • polarDir p.2, hm, by rw [← hsymm_eq p, p2ToComplex.apply_symm_apply]⟩
        rw [indicator_of_mem hmC, indicator_of_mem hpR, hsymm_eq, smul_eq_mul]
      · have hpR : p ∉ R_sub := fun h ↦ hpr h.1
        rw [indicator_of_notMem hpR]
        by_cases hmC : Complex.polarCoord.symm p ∈ p2ToComplex '' Ω
        · rcases hmC with ⟨y, hy, heq⟩
          have heq' : p.1 • polarDir p.2 = y := by rw [← hsymm_eq p, ← heq, p2ToComplex.symm_apply_apply]
          have hnorm : ‖y‖ = p.1 := by
            rw [← heq', norm_smul, Real.norm_of_nonneg (le_of_lt hp.1), hpol_norm, mul_one]
          have hout : ‖y‖ < s₁ ∨ s₂ < ‖y‖ := by
            rw [hnorm]; by_contra hc; push Not at hc; exact hpr hc
          rw [indicator_of_mem (show Complex.polarCoord.symm p ∈ p2ToComplex '' Ω from ⟨y, hy, heq⟩),
            hsymm_eq, heq', hF_zero_out y hy hout, smul_zero]
        · rw [indicator_of_notMem hmC, smul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpt_eq]
    have hR_sub_tgt : R_sub ⊆ polarCoord.target := fun p hp ↦ by
      rw [polarCoord_target]; exact ⟨hr₁.trans (hs₁.trans_le hp.1.1), hp.2⟩
    have hR_meas : MeasurableSet R_sub := measurableSet_Icc.prod measurableSet_Ioo
    rw [setIntegral_indicator hR_meas, inter_eq_right.mpr hR_sub_tgt]
    exact MeasureTheory.setIntegral_prod G hG_int_R
  rw [hpol_int]
  have hinner : ∀ r ∈ Icc s₁ s₂,
      ∫ θ in Ioo (-Real.pi) Real.pi, G (r, θ) = -(deriv η r) * fluxAt a g ρ := by
    intro r hr
    have hrr : r ∈ Ioo r₁ r₂ := ⟨hs₁.trans_le hr.1, hr.2.trans_lt hs₂⟩
    have hrp : 0 < r := hr₁.trans hrr.1
    have heval (θ : ℝ) : G (r, θ) =
        deriv η r * (r * dotProduct (polarDir θ).ofLp (a (r • polarDir θ) *ᵥ (∇ g (r • polarDir θ)).ofLp)) := by
      have hmem : r • polarDir θ ∈ Ω := hmem_polar hrr θ
      simp only [G, F, hpol_grad _ hmem, norm_smul, Real.norm_of_nonneg hrp.le, hpol_norm, mul_one,
        matrixBilinearForm_apply, smul_smul, div_mul_cancel₀ _ hrp.ne']
      simp only [dotProduct, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul]; ring
    simp_rw [heval]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hper : Function.Periodic (fun θ : ℝ ↦
        r * dotProduct (polarDir θ).ofLp (a (r • polarDir θ) *ᵥ (∇ g (r • polarDir θ)).ofLp))
        (2 * Real.pi) := fun θ ↦ by
      have hp : polarDir (θ + 2 * Real.pi) = polarDir θ := by
        simp [polarDir, Real.cos_add_two_pi, Real.sin_add_two_pi]
      simp [hp]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    have hadd : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [hadd, zero_add] at hshift
    rw [hshift]
    have hfl := fluxAt_eq_of_div_eq_zero hr₁.le ha_cd hg_cd hdiv hrr hρ
    rw [fluxAt] at hfl ⊢
    rw [neg_inj.mp hfl]; ring
  rw [setIntegral_congr_fun measurableSet_Icc hinner,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hs₁₂.le,
    intervalIntegral.integral_mul_const]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r ↦ -η r) (f' := fun r ↦ -(deriv η r)) (a := s₁) (b := s₂)
    (fun r _ ↦ (hη_cd.differentiable one_ne_zero r).hasDerivAt.neg)
    (hdη_cont.neg.intervalIntegrable s₁ s₂)
  rw [hftc]; ring

/-- Explicit formula for `varDivGrad a (fun x ↦ Real.exp (α * ‖x‖ ^ 2)) x`. -/
private lemma varDivGrad_exp_norm_sq {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {x : P2} {α : ℝ}
    (ha_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ a y i j) x) :
    varDivGrad a (fun y : P2 ↦ Real.exp (α * ‖y‖ ^ 2)) x =
      2 * α * Real.exp (α * ‖x‖ ^ 2) *
        (2 * α * dotProduct x.ofLp (a x *ᵥ x.ofLp) + a x 0 0 + a x 1 1 +
          (fderiv ℝ (fun y ↦ a y 0 0) x p2E0 + fderiv ℝ (fun y ↦ a y 1 0) x p2E1) * x 0 +
          (fderiv ℝ (fun y ↦ a y 0 1) x p2E0 + fderiv ℝ (fun y ↦ a y 1 1) x p2E1) * x 1) := by
  let B : P2 → ℝ := fun y ↦ Real.exp (α * ‖y‖ ^ 2)
  have hgrad_B (y : P2) : ∇ B y = (2 * α * Real.exp (α * ‖y‖ ^ 2)) • y := by
    have hsq : HasFDerivAt (fun z : P2 ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
      have h := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (real_inner_self_eq_norm_sq z).symm)).congr_fderiv ?_
      ext v; simp [real_inner_comm, two_mul]
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (α * t)) (α * Real.exp (α * ‖y‖ ^ 2)) (‖y‖ ^ 2) := by
      have h1 := ((hasDerivAt_id (‖y‖ ^ 2)).const_mul α).exp
      refine h1.congr_deriv (by simp [mul_comm])
    have hfd : HasFDerivAt B (innerSL ℝ ((2 * α * Real.exp (α * ‖y‖ ^ 2)) • y)) y := by
      refine (hexp.comp_hasFDerivAt y hsq).congr_fderiv ?_
      ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]; ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hB_eq (k : Fin 2) : (fun y : P2 ↦ (a y *ᵥ (∇ B y).ofLp) k) =
      fun y ↦ (2 * α * B y) * (a y k 0 * y 0 + a y k 1 * y 1) := by
    ext y
    simp only [hgrad_B y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.smul_apply,
      smul_eq_mul, B]
    ring
  have hB_d : HasFDerivAt (fun y : P2 ↦ 2 * α * B y)
      ((2 * α * (2 * α * B x)) • innerSL ℝ x) x := by
    have hsq : HasFDerivAt (fun z : P2 ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (real_inner_self_eq_norm_sq z).symm)).congr_fderiv ?_
      ext v; simp [real_inner_comm, two_mul]
    have hexp : HasDerivAt (fun t : ℝ ↦ 2 * α * Real.exp (α * t))
        (2 * α * (α * Real.exp (α * ‖x‖ ^ 2))) (‖x‖ ^ 2) := by
      have h1 := ((hasDerivAt_id (‖x‖ ^ 2)).const_mul α).exp.const_mul (2 * α)
      refine h1.congr_deriv (by simp [mul_comm])
    refine (hexp.comp_hasFDerivAt x hsq).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, B]; ring
  have hcoord_d (j : Fin 2) : HasFDerivAt (fun y : P2 ↦ y j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hterm_d (k : Fin 2) :
      fderiv ℝ (fun y : P2 ↦ (a y *ᵥ (∇ B y).ofLp) k) x (if k = 0 then p2E0 else p2E1) =
      2 * α * B x *
        (2 * α * x k * (a x k 0 * x 0 + a x k 1 * x 1) +
          (fderiv ℝ (fun y ↦ a y k 0) x (if k = 0 then p2E0 else p2E1) * x 0 +
           fderiv ℝ (fun y ↦ a y k 1) x (if k = 0 then p2E0 else p2E1) * x 1) +
          a x k k) := by
    rw [hB_eq k]
    have hL_d := (((ha_diff k 0).hasFDerivAt.fun_mul (hcoord_d 0)).fun_add
      ((ha_diff k 1).hasFDerivAt.fun_mul (hcoord_d 1)))
    have hprod := hB_d.fun_mul hL_d
    rw [hprod.fderiv]
    have hp00 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p2E0 = 1 := p2E0_apply_0
    have hp10 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p2E0 = 0 := p2E0_apply_1
    have hp01 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p2E1 = 0 := p2E1_apply_0
    have hp11 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p2E1 = 1 := p2E1_apply_1
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, ite_true, ite_false, one_ne_zero,
        add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
        hp00, hp10, hp01, hp11, p2_inner_eq, p2E0_apply_0, p2E0_apply_1,
        p2E1_apply_0, p2E1_apply_1, mul_one, mul_zero, add_zero, zero_add] <;> ring
  have h0 := hterm_d 0
  have h1 := hterm_d 1
  simp only [ite_true, ite_false, one_ne_zero] at h0 h1
  unfold varDivGrad
  rw [h0, h1]
  simp only [B, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- Smooth radial sub- and supersolution barriers on a closed annulus `r₁ ≤ ‖x‖ ≤ r₂` (`0 < r₁`). -/
private lemma exists_radial_barrier_pair {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {V : Set P2} (hV_open : IsOpen V)
    (hK_sub : closedBall (0 : P2) r₂ \ ball (0 : P2) r₁ ⊆ V)
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn V a lam Lam)
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) V) :
    ∃ (B_in B_out : P2 → ℝ),
      ContDiff ℝ ∞ B_in ∧ ContDiff ℝ ∞ B_out ∧
      (∀ x, ‖x‖ = r₁ → B_in x = 1 ∧ B_out x = 1) ∧
      (∀ x, ‖x‖ = r₂ → B_in x = 0 ∧ B_out x = 0) ∧
      (∀ x y, ‖x‖ = ‖y‖ → B_in x = B_in y ∧ B_out x = B_out y) ∧
      (∀ x ∈ closedBall (0 : P2) r₂ \ ball (0 : P2) r₁,
        0 ≤ B_in x ∧ B_in x ≤ 1 ∧ 0 ≤ B_out x ∧ B_out x ≤ 1 ∧
        0 < varDivGrad a B_in x ∧ varDivGrad a B_out x < 0) := by
  let K : Set P2 := closedBall (0 : P2) r₂ \ ball (0 : P2) r₁
  have hK : IsCompact K := (isCompact_closedBall 0 r₂).diff isOpen_ball
  have hfd_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ i j : Fin 2, ∀ k : Fin 2,
      |fderiv ℝ (fun y ↦ a y i j) x (if k = 0 then p2E0 else p2E1)| ≤ M := by
    have hcont (i j k : Fin 2) : ContinuousOn
        (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x (if k = 0 then p2E0 else p2E1)) K :=
      (((ha_cd i j).continuousOn_fderiv_of_isOpen hV_open le_rfl).clm_apply
        continuousOn_const).mono hK_sub
    choose m hm using fun (p : Fin 2 × Fin 2 × Fin 2) ↦
      hK.exists_bound_of_continuousOn (hcont p.1 p.2.1 p.2.2)
    let M : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty fun p ↦ m p)
    refine ⟨M, le_max_left _ _, fun x hx i j k ↦ ?_⟩
    exact (hm (i, j, k) x hx).trans ((Finset.le_sup' (fun p ↦ m p) (Finset.mem_univ (i, j, k))).trans
      (le_max_right _ _))
  obtain ⟨M, hM0, hM⟩ := hfd_bd
  have hlam : 0 < lam := hell.pos
  have hr₁sq : 0 < r₁ ^ 2 := sq_pos_of_pos hr₁
  let α : ℝ := (4 * M * r₂ + 2 * Lam + 1) / (2 * lam * r₁ ^ 2)
  have hα_pos : 0 < α :=
    div_pos (by nlinarith [hell.upper_nonneg]) (by positivity)
  have hden_in : 0 < Real.exp (-α * r₁ ^ 2) - Real.exp (-α * r₂ ^ 2) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [sq_lt_sq' (by linarith) hr₁₂]))
  have hden_out : 0 < Real.exp (α * r₂ ^ 2) - Real.exp (α * r₁ ^ 2) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [sq_lt_sq' (by linarith) hr₁₂]))
  let B_in : P2 → ℝ := fun x ↦
    (Real.exp (-α * ‖x‖ ^ 2) - Real.exp (-α * r₂ ^ 2)) /
      (Real.exp (-α * r₁ ^ 2) - Real.exp (-α * r₂ ^ 2))
  let B_out : P2 → ℝ := fun x ↦
    (Real.exp (α * r₂ ^ 2) - Real.exp (α * ‖x‖ ^ 2)) /
      (Real.exp (α * r₂ ^ 2) - Real.exp (α * r₁ ^ 2))
  have hnorm_sq_cd : ContDiff ℝ ∞ (fun x : P2 ↦ ‖x‖ ^ 2) := by
    have : (fun x : P2 ↦ ‖x‖ ^ 2) = fun x ↦ x 0 ^ 2 + x 1 ^ 2 := funext fun x ↦ p2_norm_sq_eq x
    rw [this]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
  have hBin_cd : ContDiff ℝ ∞ B_in :=
    (((Real.contDiff_exp.comp (contDiff_const.mul hnorm_sq_cd)).sub contDiff_const).div_const _)
  have hBout_cd : ContDiff ℝ ∞ B_out :=
    ((contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul hnorm_sq_cd))).div_const _)
  refine ⟨B_in, B_out, hBin_cd, hBout_cd, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨by dsimp only [B_in]; rw [hx, div_self hden_in.ne'],
      by dsimp only [B_out]; rw [hx, div_self hden_out.ne']⟩
  · intro x hx
    exact ⟨by simp [B_in, hx], by simp [B_out, hx]⟩
  · intro x y hxy
    exact ⟨by simp [B_in, hxy], by simp [B_out, hxy]⟩
  · intro x hx
    have hle : ‖x‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hge : r₁ ≤ ‖x‖ := by
      have := hx.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; exact this
    have hsq_ge : r₁ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
    have hsq_le : ‖x‖ ^ 2 ≤ r₂ ^ 2 := by nlinarith
    have hBin_ge : 0 ≤ B_in x :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) hden_in.le
    have hBin_le : B_in x ≤ 1 :=
      (div_le_one hden_in).mpr (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith)) _)
    have hBout_ge : 0 ≤ B_out x :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) hden_out.le
    have hBout_le : B_out x ≤ 1 :=
      (div_le_one hden_out).mpr (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) _)
    have ha_diff (i j : Fin 2) : DifferentiableAt ℝ (fun y ↦ a y i j) x :=
      ((ha_cd i j).contDiffAt (hV_open.mem_nhds (hK_sub hx))).differentiableAt one_ne_zero
    have hquad_lo : lam * r₁ ^ 2 ≤ dotProduct x.ofLp (a x *ᵥ x.ofLp) := by
      have h1 := hell.lower_bound (hK_sub hx) x
      rw [Matrix.toQuadraticForm'_apply] at h1
      exact (mul_le_mul_of_nonneg_left hsq_ge hlam.le).trans h1
    have ha00_lo : lam ≤ a x 0 0 := by
      have h1 := hell.lower_bound (hK_sub hx) p2E0
      rw [Matrix.toQuadraticForm'_apply] at h1
      simpa [p2_norm_e0, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h1
    have ha11_lo : lam ≤ a x 1 1 := by
      have h1 := hell.lower_bound (hK_sub hx) p2E1
      rw [Matrix.toQuadraticForm'_apply] at h1
      have hn : ‖p2E1‖ = 1 := by
        have h : ‖p2E1‖ ^ 2 = 1 := by rw [p2_norm_sq_eq]; norm_num
        nlinarith [norm_nonneg p2E1]
      simpa [hn, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h1
    have ha00_hi : a x 0 0 ≤ Lam := by
      have h1 := hell.upper_bound (hK_sub hx) p2E0 p2E0
      exact (le_abs_self _).trans (by
        simpa [matrixBilinearForm_apply, p2_norm_e0, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h1)
    have ha11_hi : a x 1 1 ≤ Lam := by
      have h1 := hell.upper_bound (hK_sub hx) p2E1 p2E1
      have hn : ‖p2E1‖ = 1 := by
        have h : ‖p2E1‖ ^ 2 = 1 := by rw [p2_norm_sq_eq]; norm_num
        nlinarith [norm_nonneg p2E1]
      exact (le_abs_self _).trans (by
        simpa [matrixBilinearForm_apply, hn, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h1)
    have hx0_abs : |x 0| ≤ r₂ := by
      have : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by rw [p2_norm_sq_eq]; nlinarith
      exact abs_le_of_sq_le_sq (this.trans hsq_le) (hr₁.le.trans hr₁₂.le)
    have hx1_abs : |x 1| ≤ r₂ := by
      have : x 1 ^ 2 ≤ ‖x‖ ^ 2 := by rw [p2_norm_sq_eq]; nlinarith
      exact abs_le_of_sq_le_sq (this.trans hsq_le) (hr₁.le.trans hr₁₂.le)
    have hD00 : |fderiv ℝ (fun y ↦ a y 0 0) x p2E0| ≤ M := by simpa using hM x hx 0 0 0
    have hD10 : |fderiv ℝ (fun y ↦ a y 1 0) x p2E1| ≤ M := by simpa using hM x hx 1 0 1
    have hD01 : |fderiv ℝ (fun y ↦ a y 0 1) x p2E0| ≤ M := by simpa using hM x hx 0 1 0
    have hD11 : |fderiv ℝ (fun y ↦ a y 1 1) x p2E1| ≤ M := by simpa using hM x hx 1 1 1
    have hr₂0 : 0 ≤ r₂ := hr₁.le.trans hr₁₂.le
    have herr_abs :
        |(fderiv ℝ (fun y ↦ a y 0 0) x p2E0 + fderiv ℝ (fun y ↦ a y 1 0) x p2E1) * x 0 +
         (fderiv ℝ (fun y ↦ a y 0 1) x p2E0 + fderiv ℝ (fun y ↦ a y 1 1) x p2E1) * x 1| ≤
        4 * M * r₂ := by
      calc _ ≤ |(fderiv ℝ (fun y ↦ a y 0 0) x p2E0 + fderiv ℝ (fun y ↦ a y 1 0) x p2E1) * x 0| +
               |(fderiv ℝ (fun y ↦ a y 0 1) x p2E0 + fderiv ℝ (fun y ↦ a y 1 1) x p2E1) * x 1| := abs_add_le _ _
        _ = |fderiv ℝ (fun y ↦ a y 0 0) x p2E0 + fderiv ℝ (fun y ↦ a y 1 0) x p2E1| * |x 0| +
            |fderiv ℝ (fun y ↦ a y 0 1) x p2E0 + fderiv ℝ (fun y ↦ a y 1 1) x p2E1| * |x 1| := by
              simp [abs_mul]
        _ ≤ (M + M) * r₂ + (M + M) * r₂ := by
              have h1 : |fderiv ℝ (fun y ↦ a y 0 0) x p2E0 + fderiv ℝ (fun y ↦ a y 1 0) x p2E1| ≤ M + M :=
                (abs_add_le _ _).trans (add_le_add hD00 hD10)
              have h2 : |fderiv ℝ (fun y ↦ a y 0 1) x p2E0 + fderiv ℝ (fun y ↦ a y 1 1) x p2E1| ≤ M + M :=
                (abs_add_le _ _).trans (add_le_add hD01 hD11)
              exact add_le_add (mul_le_mul h1 hx0_abs (abs_nonneg _) (by linarith))
                (mul_le_mul h2 hx1_abs (abs_nonneg _) (by linarith))
        _ = 4 * M * r₂ := by ring
    have h2αq : 4 * M * r₂ + 2 * Lam + 1 ≤ 2 * α * dotProduct x.ofLp (a x *ᵥ x.ofLp) := by
      have heq : 2 * α * (lam * r₁ ^ 2) = 4 * M * r₂ + 2 * Lam + 1 := by
        dsimp [α]; field_simp [hlam.ne', hr₁sq.ne']
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hquad_lo (by positivity)
    have hdiv_aff (f : P2 → ℝ) (c₁ c₂ : ℝ) (hf : ContDiff ℝ ∞ f) :
        varDivGrad a (fun y ↦ c₁ * f y + c₂) x = c₁ * varDivGrad a f x := by
      have hgrad_a (y : P2) : ∇ (fun z ↦ c₁ * f z + c₂) y = c₁ • ∇ f y := by
        have h1 := ((hf.differentiable (by simp) y).hasFDerivAt.const_mul c₁).add_const c₂
        have h2 : HasFDerivAt (fun z ↦ c₁ * f z + c₂) (innerSL ℝ (c₁ • ∇ f y)) y :=
          h1.congr_fderiv (by
            ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
              real_inner_smul_left, inner_gradient_left])
        exact (hasGradientAt_iff_hasFDerivAt.mpr h2).gradient
      have hvec (k : Fin 2) : (fun y : P2 ↦ (a y *ᵥ (∇ (fun z ↦ c₁ * f z + c₂) y).ofLp) k) =
          fun y ↦ c₁ * (a y *ᵥ (∇ f y).ofLp) k := by
        ext y; simp [hgrad_a y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hf_diff (k : Fin 2) : DifferentiableAt ℝ (fun y ↦ (a y *ᵥ (∇ f y).ofLp) k) x := by
        have hg_cd : ContDiff ℝ 1 (∇ f) :=
          (InnerProductSpace.toDual ℝ P2).symm.contDiff.comp (hf.fderiv_right (by simp))
        have hg0 : DifferentiableAt ℝ (fun y ↦ (∇ f y) 0) x :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hg_cd).differentiable one_ne_zero x
        have hg1 : DifferentiableAt ℝ (fun y ↦ (∇ f y) 1) x :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hg_cd).differentiable one_ne_zero x
        have : (fun y ↦ (a y *ᵥ (∇ f y).ofLp) k) =
            fun y ↦ a y k 0 * (∇ f y) 0 + a y k 1 * (∇ f y) 1 := by
          ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [this]
        exact ((ha_diff k 0).mul hg0).add ((ha_diff k 1).mul hg1)
      unfold varDivGrad
      rw [hvec 0, hvec 1, fderiv_const_mul (hf_diff 0), fderiv_const_mul (hf_diff 1)]
      simp only [smul_apply, smul_eq_mul]; ring
    have hvar_in : 0 < varDivGrad a (fun y ↦ Real.exp (-α * ‖y‖ ^ 2)) x := by
      rw [varDivGrad_exp_norm_sq ha_diff]
      have hneg : 2 * (-α) * dotProduct x.ofLp (a x *ᵥ x.ofLp) + a x 0 0 + a x 1 1 +
          (fderiv ℝ (fun y ↦ a y 0 0) x p2E0 + fderiv ℝ (fun y ↦ a y 1 0) x p2E1) * x 0 +
          (fderiv ℝ (fun y ↦ a y 0 1) x p2E0 + fderiv ℝ (fun y ↦ a y 1 1) x p2E1) * x 1 < 0 := by
        linarith [(abs_le.mp herr_abs).2]
      exact mul_pos_of_neg_of_neg (by nlinarith [Real.exp_pos (-α * ‖x‖ ^ 2)]) hneg
    have hvar_out : 0 < varDivGrad a (fun y ↦ Real.exp (α * ‖y‖ ^ 2)) x := by
      rw [varDivGrad_exp_norm_sq ha_diff]
      have hpos : 0 < 2 * α * dotProduct x.ofLp (a x *ᵥ x.ofLp) + a x 0 0 + a x 1 1 +
          (fderiv ℝ (fun y ↦ a y 0 0) x p2E0 + fderiv ℝ (fun y ↦ a y 1 0) x p2E1) * x 0 +
          (fderiv ℝ (fun y ↦ a y 0 1) x p2E0 + fderiv ℝ (fun y ↦ a y 1 1) x p2E1) * x 1 := by
        linarith [(abs_le.mp herr_abs).1, hell.upper_nonneg]
      exact mul_pos (by nlinarith [Real.exp_pos (α * ‖x‖ ^ 2)]) hpos
    refine ⟨hBin_ge, hBin_le, hBout_ge, hBout_le, ?_, ?_⟩
    · have hfeq : B_in = fun y ↦ (Real.exp (-α * r₁ ^ 2) - Real.exp (-α * r₂ ^ 2))⁻¹ *
          Real.exp (-α * ‖y‖ ^ 2) +
          (-(Real.exp (-α * r₂ ^ 2) / (Real.exp (-α * r₁ ^ 2) - Real.exp (-α * r₂ ^ 2)))) := by
        ext y; dsimp only [B_in]; ring
      rw [hfeq, hdiv_aff (fun y ↦ Real.exp (-α * ‖y‖ ^ 2)) _ _
        (Real.contDiff_exp.comp (contDiff_const.mul hnorm_sq_cd))]
      exact mul_pos (inv_pos.mpr hden_in) hvar_in
    · have hfeq : B_out = fun y ↦ (-(Real.exp (α * r₂ ^ 2) - Real.exp (α * r₁ ^ 2))⁻¹) *
          Real.exp (α * ‖y‖ ^ 2) +
          (Real.exp (α * r₂ ^ 2) / (Real.exp (α * r₂ ^ 2) - Real.exp (α * r₁ ^ 2))) := by
        ext y; dsimp only [B_out]; ring
      rw [hfeq, hdiv_aff (fun y ↦ Real.exp (α * ‖y‖ ^ 2)) _ _
        (Real.contDiff_exp.comp (contDiff_const.mul hnorm_sq_cd))]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hden_out)) hvar_out

set_option maxHeartbeats 800000 in
/-- **Dirichlet potential on an annulus `A(ε, r₀)`** (`0 < ε < r₀`) for a smooth, symmetric,
uniformly elliptic coefficient field `a` on an open neighborhood `V ⊇ closedBall 0 r₀ \ ball 0 ε`.
Produces `w ∈ W^{1,2}(A(ε, r₀))`, its smooth classical representative `g`, and its positive
capacity/flux `F = ∫ ⟨∇g, a ∇g⟩ = fluxAt a g ρ`, together with:
- `B_in ≤ g ≤ B_out` (giving continuous boundary values `1` on `|x| = ε`, `0` on `|x| = r₀`),
- `w - ψ ∈ W^{1,2}_0(A(ε, r₀))` for the logarithmic competitor `ψ(x) = log(r₀/‖x‖)/log(r₀/ε)`,
- Dirichlet principle `F ≤ energyFormH1 a 0 0 u u` for every competitor `u` with `u - w ∈ H¹₀`. -/
private lemma exists_dirichletPotential_on_annulus {ε r₀ : ℝ} (hε : 0 < ε) (hεr : ε < r₀)
    {V : Set P2} (hV_open : IsOpen V)
    (hK_sub : closedBall (0 : P2) r₀ \ ball (0 : P2) ε ⊆ V)
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn V a lam Lam)
    (hsymm : ∀ x ∈ V, (a x).IsSymm)
    (ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) V) :
    ∃ (w : W1p volume (annulusOpen ε r₀) 2) (g : P2 → ℝ) (F : ℝ),
      ContDiffOn ℝ ∞ g (annulusOpen ε r₀ : Set P2) ∧
      (W1p.value w : P2 → ℝ) =ᵐ[volume.restrict (annulusOpen ε r₀ : Set P2)] g ∧
      (W1p.gradient w : P2 → P2) =ᵐ[volume.restrict (annulusOpen ε r₀ : Set P2)] ∇ g ∧
      (∀ v : W1p0 volume (annulusOpen ε r₀) 2,
        energyFormH1 a 0 0 w (v : W1p volume (annulusOpen ε r₀) 2) = 0) ∧
      (∀ x ∈ (annulusOpen ε r₀ : Set P2), varDivGrad a g x = 0) ∧
      (∀ x ∈ (annulusOpen ε r₀ : Set P2), 0 ≤ g x ∧ g x ≤ 1) ∧
      (∀ x ∈ Metric.sphere (0 : P2) ε, Tendsto g (𝓝[(annulusOpen ε r₀ : Set P2)] x) (𝓝 1)) ∧
      (∀ x ∈ Metric.sphere (0 : P2) r₀, Tendsto g (𝓝[(annulusOpen ε r₀ : Set P2)] x) (𝓝 0)) ∧
      F = energyFormH1 a 0 0 w w ∧
      0 < F ∧
      (∀ ρ ∈ Ioo ε r₀, fluxAt a g ρ = F) ∧
      (∀ u : W1p volume (annulusOpen ε r₀) 2,
        u - w ∈ w1p0Submodule volume (annulusOpen ε r₀) 2 →
        F ≤ energyFormH1 a 0 0 u u) := by
  let Ω : TopologicalSpace.Opens P2 := annulusOpen ε r₀
  have hΩ_bdd : Bornology.IsBounded (Ω : Set P2) := isBounded_annulusOpen ε r₀
  have hcl_sub : closure (Ω : Set P2) ⊆ V := (closure_annulusOpen_subset hε.le).trans hK_sub
  have hΩ_sub : (Ω : Set P2) ⊆ V := subset_closure.trans hcl_sub
  have hball : (Ω : Set P2) ⊆ ball (0 : P2) r₀ := fun x hx ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using (mem_annulusOpen.mp hx).2
  have hell_Ω : UniformlyEllipticOn (Ω : Set P2) a lam Lam := hell.mono_set hΩ_sub
  have ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set P2)) := by
    have hcont : ContinuousOn (fun x i j ↦ a x i j) V :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (ha_smooth i j).continuousOn
    exact (hcont.mono hΩ_sub).aestronglyMeasurable Ω.isOpen.measurableSet
  have ha_c1 : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) V :=
    fun i j ↦ (ha_smooth i j).of_le (by simp)
  -- Radial barriers on `closedBall 0 r₀ \ ball 0 ε`.
  obtain ⟨B_in, B_out, hBin_cd, hBout_cd, hB_one, hB_zero, hB_rad, hB_prop⟩ :=
    exists_radial_barrier_pair hε hεr hV_open hK_sub hell ha_c1
  have hw_in_ex : ∃ u : W1p volume Ω 2,
      (W1p.value u : P2 → ℝ) =ᵐ[volume.restrict (Ω : Set P2)] B_in :=
    ⟨w1pOfContDiffOn hΩ_bdd isOpen_univ (subset_univ _) (hBin_cd.of_le (by simp)).contDiffOn,
     w1pOfContDiffOn_value_ae hΩ_bdd isOpen_univ (subset_univ _) (hBin_cd.of_le (by simp)).contDiffOn⟩
  have hw_out_ex : ∃ u : W1p volume Ω 2,
      (W1p.value u : P2 → ℝ) =ᵐ[volume.restrict (Ω : Set P2)] B_out :=
    ⟨w1pOfContDiffOn hΩ_bdd isOpen_univ (subset_univ _) (hBout_cd.of_le (by simp)).contDiffOn,
     w1pOfContDiffOn_value_ae hΩ_bdd isOpen_univ (subset_univ _) (hBout_cd.of_le (by simp)).contDiffOn⟩
  obtain ⟨w_in, hw_in_v⟩ := hw_in_ex
  obtain ⟨w_out, hw_out_v⟩ := hw_out_ex
  -- Solve the Dirichlet problem with boundary datum `B_in` (same boundary values as `B_out` and `log`).
  obtain ⟨w, ⟨hw_sub, hw_harm⟩, _⟩ :=
    hell_Ω.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball (b := 0) (c := 0)
      ha_meas aestronglyMeasurable_const aestronglyMeasurable_const
      (beta := (0 : ℝ)) (fun _ _ ↦ by simp) (gamma := (0 : ℝ)) (fun _ _ ↦ by simp)
      (fun _ _ ↦ le_rfl) hball (by simp [hell_Ω.pos]) (0 : StrongDual ℝ (W1p0 volume Ω 2)) w_in
  have hw_zero (v : W1p0 volume Ω 2) : energyFormH1 a 0 0 w (v : W1p volume Ω 2) = 0 := by
    simpa using hw_harm v
  -- Smooth interior representative `g` of `w`.
  obtain ⟨g, hg_smooth, hwg⟩ := hell_Ω.exists_contDiffOn_ae_eq_of_contDiffOn
    (b := 0) (c := 0) (u := w)
    (fun i j ↦ (ha_smooth i j).mono hΩ_sub) contDiffOn_const contDiffOn_const
    (f := 0) (fun x hx ↦ ⟨Ω, hx, fun _ ↦ ⟨0, by rw [← Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero _ _ _⟩⟩)
    (fun v ↦ by rw [hw_zero v]; simp)
  have hwg_grad : (W1p.gradient w : P2 → P2) =ᵐ[volume.restrict (Ω : Set P2)] ∇ g :=
    W1p.gradient_ae_eq_of_contDiffOn w (hg_smooth.of_le (by simp)) hwg
  have hdiv : ∀ x ∈ (Ω : Set P2), varDivGrad a g x = 0 :=
    varDivGrad_eq_zero_of_weak (fun i j ↦ (ha_c1 i j).mono hΩ_sub) (hg_smooth.of_le (by simp))
      hwg hw_zero
  -- Comparison with `B_in` and `B_out`: `B_in ≤ g ≤ B_out` everywhere on `Ω`.
  have hw_sub_out : w - w_out ∈ w1p0Submodule volume Ω 2 := by
    have hin_out : w_in - w_out ∈ w1p0Submodule volume Ω 2 := by
      refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hΩ_bdd
        (g := fun x ↦ B_in x - B_out x)
        ((hBin_cd.continuous.sub hBout_cd.continuous).continuousOn) ?_ ?_
      · intro x hx
        rcases frontier_annulusOpen_subset hε.le hx with h1 | h2
        · have hn : ‖x‖ = ε := by simpa [Metric.mem_sphere, dist_zero_right] using h1
          simp [(hB_one x hn).1, (hB_one x hn).2]
        · have hn : ‖x‖ = r₀ := by simpa [Metric.mem_sphere, dist_zero_right] using h2
          simp [(hB_zero x hn).1, (hB_zero x hn).2]
      · filter_upwards [W1p.value_sub_ae w_in w_out, hw_in_v, hw_out_v] with x hs h1 h2
        rw [hs, Pi.sub_apply, h1, h2]
    have hadd : (w - w_in) + (w_in - w_out) ∈ w1p0Submodule volume Ω 2 :=
      Submodule.add_mem (w1p0Submodule volume Ω 2).toSubmodule hw_sub hin_out
    have hsub : (w - w_in) + (w_in - w_out) = w - w_out := sub_add_sub_cancel w w_in w_out
    rw [← hsub]; exact hadd
  have hBin_le_g_ae : ∀ᵐ x ∂volume.restrict (Ω : Set P2), B_in x ≤ g x := by
    have hw_in_eq : w_in = w1pOfContDiffOn hΩ_bdd hV_open hcl_sub ((hBin_cd.of_le (by simp)).contDiffOn) := by
      have := w1pOfContDiffOn_value_ae hΩ_bdd hV_open hcl_sub ((hBin_cd.of_le (by simp)).contDiffOn)
      exact W1p.ext_value (Lp.ext (hw_in_v.trans this.symm))
    have h1 := value_le_of_energyFormH1_le_local hell_Ω ha_meas hball (hε.trans hεr)
      (W1p.posPart_mem_w1p0Submodule (by norm_num)
        (neg_sub w w_in ▸ (w1p0Submodule volume Ω 2).toSubmodule.neg_mem hw_sub))
      (fun v hv ↦ by
        rw [hw_zero v, hw_in_eq, energyFormH1_eq_neg_integral_varDivGrad_of_mem_w1p0 hΩ_bdd hV_open hcl_sub
          hell_Ω ha_c1 (hBin_cd.of_le (by simp)).contDiffOn v.2]
        have hnn : ∀ᵐ x ∂volume.restrict (Ω : Set P2), 0 ≤ W1p.value (v : W1p volume Ω 2) x * varDivGrad a B_in x := by
          filter_upwards [hv, ae_restrict_mem Ω.isOpen.measurableSet] with x hvx hx
          exact mul_nonneg hvx (hB_prop x (closure_annulusOpen_subset hε.le (subset_closure hx))).2.2.2.2.1.le
        linarith [integral_nonneg_of_ae hnn])
    filter_upwards [h1, hw_in_v, hwg] with x hx hi hg
    linarith
  have hg_le_Bout_ae : ∀ᵐ x ∂volume.restrict (Ω : Set P2), g x ≤ B_out x := by
    have hw_out_eq : w_out = w1pOfContDiffOn hΩ_bdd hV_open hcl_sub ((hBout_cd.of_le (by simp)).contDiffOn) := by
      have := w1pOfContDiffOn_value_ae hΩ_bdd hV_open hcl_sub ((hBout_cd.of_le (by simp)).contDiffOn)
      exact W1p.ext_value (Lp.ext (hw_out_v.trans this.symm))
    have h1 := value_le_of_energyFormH1_le_local hell_Ω ha_meas hball (hε.trans hεr)
      (W1p.posPart_mem_w1p0Submodule (by norm_num) hw_sub_out)
      (fun v hv ↦ by
        rw [hw_zero v, hw_out_eq, energyFormH1_eq_neg_integral_varDivGrad_of_mem_w1p0 hΩ_bdd hV_open hcl_sub
          hell_Ω ha_c1 (hBout_cd.of_le (by simp)).contDiffOn v.2]
        have hnp : ∀ᵐ x ∂volume.restrict (Ω : Set P2), W1p.value (v : W1p volume Ω 2) x * varDivGrad a B_out x ≤ 0 := by
          filter_upwards [hv, ae_restrict_mem Ω.isOpen.measurableSet] with x hvx hx
          exact mul_nonpos_of_nonneg_of_nonpos hvx
            (hB_prop x (closure_annulusOpen_subset hε.le (subset_closure hx))).2.2.2.2.2.le
        linarith [integral_nonpos_of_ae hnp])
    filter_upwards [h1, hw_out_v, hwg] with x hx ho hg
    linarith
  have hBin_le_g : ∀ x ∈ (Ω : Set P2), B_in x ≤ g x := by
    intro x hx
    by_contra hlt; push Not at hlt
    have hopen : IsOpen ((Ω : Set P2) ∩ {y | g y < B_in y}) :=
      isOpen_iff_mem_nhds.mpr fun y hy ↦ by
        have hg_c := (hg_smooth.continuousOn.continuousAt (Ω.isOpen.mem_nhds hy.1))
        have hsub : {z | g z < B_in z} ∈ 𝓝 y :=
          (hg_c.sub hBin_cd.continuous.continuousAt).eventually (gt_mem_nhds (sub_neg.mpr hy.2))
            |>.mono fun z hz ↦ sub_neg.mp hz
        exact Filter.inter_mem (Ω.isOpen.mem_nhds hy.1) hsub
    have hpos : 0 < volume ((Ω : Set P2) ∩ {y | g y < B_in y}) := hopen.measure_pos volume ⟨x, hx, hlt⟩
    have hnull : volume ((Ω : Set P2) ∩ {y | g y < B_in y}) = 0 := by
      have h0 : volume ({y | ¬ B_in y ≤ g y} ∩ (Ω : Set P2)) = 0 := by
        have := ae_iff.mp hBin_le_g_ae
        rwa [Measure.restrict_apply' Ω.isOpen.measurableSet] at this
      have hsub : (Ω : Set P2) ∩ {y | g y < B_in y} ⊆ {y | ¬ B_in y ≤ g y} ∩ (Ω : Set P2) :=
        fun y hy ↦ ⟨not_le.mpr hy.2, hy.1⟩
      exact measure_mono_null hsub h0
    exact hpos.ne' hnull
  have hg_le_Bout : ∀ x ∈ (Ω : Set P2), g x ≤ B_out x := by
    intro x hx
    by_contra hlt; push Not at hlt
    have hopen : IsOpen ((Ω : Set P2) ∩ {y | B_out y < g y}) :=
      isOpen_iff_mem_nhds.mpr fun y hy ↦ by
        have hg_c := (hg_smooth.continuousOn.continuousAt (Ω.isOpen.mem_nhds hy.1))
        have hsub : {z | B_out z < g z} ∈ 𝓝 y :=
          (hBout_cd.continuous.continuousAt.sub hg_c).eventually (gt_mem_nhds (sub_neg.mpr hy.2))
            |>.mono fun z hz ↦ sub_neg.mp hz
        exact Filter.inter_mem (Ω.isOpen.mem_nhds hy.1) hsub
    have hpos : 0 < volume ((Ω : Set P2) ∩ {y | B_out y < g y}) := hopen.measure_pos volume ⟨x, hx, hlt⟩
    have hnull : volume ((Ω : Set P2) ∩ {y | B_out y < g y}) = 0 := by
      have h0 : volume ({y | ¬ g y ≤ B_out y} ∩ (Ω : Set P2)) = 0 := by
        have := ae_iff.mp hg_le_Bout_ae
        rwa [Measure.restrict_apply' Ω.isOpen.measurableSet] at this
      have hsub : (Ω : Set P2) ∩ {y | B_out y < g y} ⊆ {y | ¬ g y ≤ B_out y} ∩ (Ω : Set P2) :=
        fun y hy ↦ ⟨not_le.mpr hy.2, hy.1⟩
      exact measure_mono_null hsub h0
    exact hpos.ne' hnull
  have hg_bounds : ∀ x ∈ (Ω : Set P2), 0 ≤ g x ∧ g x ≤ 1 := fun x hx ↦
    let hB := hB_prop x (closure_annulusOpen_subset hε.le (subset_closure hx))
    ⟨hB.1.trans (hBin_le_g x hx), (hg_le_Bout x hx).trans hB.2.2.2.1⟩
  have hlim_in : ∀ x ∈ Metric.sphere (0 : P2) ε, Tendsto g (𝓝[(Ω : Set P2)] x) (𝓝 1) := by
    intro x hx
    have hn : ‖x‖ = ε := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((hB_one x hn).1 ▸ hBin_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hB_one x hn).2 ▸ hBout_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hBin_le_g y hy)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hg_le_Bout y hy)
  have hlim_out : ∀ x ∈ Metric.sphere (0 : P2) r₀, Tendsto g (𝓝[(Ω : Set P2)] x) (𝓝 0) := by
    intro x hx
    have hn : ‖x‖ = r₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((hB_zero x hn).1 ▸ hBin_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hB_zero x hn).2 ▸ hBout_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hBin_le_g y hy)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hg_le_Bout y hy)
  -- Energy = flux identity via truncation `φ_δ = (1/(1-2δ)) ((w - δ)⁺ - (w - (1-δ))⁺)`.
  let F : ℝ := energyFormH1 a 0 0 w w
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) hell_Ω.upper_nonneg ha_meas
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ hell_Ω.upper_bound hx η ξ)
    (beta := (0 : ℝ)) (fun _ _ ↦ by simp) (gamma := (0 : ℝ)) (fun _ _ ↦ by simp)
  have hflux_eq_F : ∀ ρ ∈ Ioo ε r₀, fluxAt a g ρ = F := by
    intro ρ hρ
    let q : P2 → ℝ := fun x ↦ matrixBilinearForm (a x) (∇ g x) (∇ g x)
    have hq_nn : ∀ x ∈ (Ω : Set P2), 0 ≤ q x := fun x hx ↦ by
      have h1 := hell_Ω.lower_bound hx (∇ g x)
      rw [Matrix.toQuadraticForm'_apply] at h1
      exact (mul_nonneg hell_Ω.pos.le (sq_nonneg _)).trans (by simpa [q, matrixBilinearForm_apply] using h1)
    have hq_cont : ContinuousOn q (Ω : Set P2) := by
      have hfd := hg_smooth.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)
      have hgg : ContinuousOn (∇ g) (Ω : Set P2) :=
        ContinuousOn.congr (f := fun x ↦ (fderiv ℝ g x p2E0) • p2E0 + (fderiv ℝ g x p2E1) • p2E1)
          ((((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd).smul continuousOn_const).add
            (((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd).smul continuousOn_const))
          fun x _ ↦ by dsimp only; rw [← p2_gradient_apply_0 g x, ← p2_gradient_apply_1 g x, ← p2_eq_lin_comb]
      have ht (i j : Fin 2) : ContinuousOn (fun x : P2 ↦ (∇ g x) i * a x i j * (∇ g x) j) (Ω : Set P2) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hgg).mul
          ((ha_smooth i j).continuousOn.mono hΩ_sub)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hgg)
      refine (((ht 0 0).add (ht 0 1)).add ((ht 1 0).add (ht 1 1))).congr fun x _ ↦ ?_
      simp only [q, matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.add_apply]
      ring
    have hq_int : IntegrableOn q (Ω : Set P2) volume := by
      have hdom : IntegrableOn (fun x ↦ Lam * ‖W1p.gradient w x‖ ^ 2) (Ω : Set P2) volume :=
        ((Lp.memLp (W1p.gradient w)).norm.integrable_sq).const_mul Lam
      refine hdom.mono' (hq_cont.aestronglyMeasurable Ω.isOpen.measurableSet) ?_
      filter_upwards [hwg_grad, ae_restrict_mem Ω.isOpen.measurableSet] with x hgx hx
      rw [Real.norm_of_nonneg (hq_nn x hx), hgx]
      have hb := hell_Ω.upper_bound hx (∇ g x) (∇ g x)
      calc q x ≤ |q x| := le_abs_self _
        _ ≤ Lam * ‖∇ g x‖ * ‖∇ g x‖ := by simpa [q, matrixBilinearForm_apply] using hb
        _ = Lam * ‖∇ g x‖ ^ 2 := by ring
    have hF_eq : F = ∫ x in (Ω : Set P2), q x := by
      dsimp only [F]; rw [energyFormH1_zero_zero_eq_setIntegral]
      refine integral_congr_ae ?_
      filter_upwards [hwg_grad] with x hx; simp [q, hx]
    have hseq_eq (n : ℕ) :
        fluxAt a g ρ = (1 - 2 * (1 / ((n : ℝ) + 5)))⁻¹ *
          ∫ x in (Ω : Set P2),
            (Ioo (1 / ((n : ℝ) + 5)) (1 - 1 / ((n : ℝ) + 5))).indicator (fun _ ↦ q x) (g x) := by
      let δ : ℝ := 1 / ((n : ℝ) + 5)
      have hδ_pos : 0 < δ := by positivity
      have hδ_lt : δ < 1 / 4 := by
        dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h12δ_pos : 0 < 1 - 2 * δ := by linarith
      have h1δ_nn : 0 ≤ 1 - δ := by linarith
      -- Find `s₁, s₂` with `ε < s₁ < s₂ < r₀` such that `B_in > 1 - δ` on `[ε, s₁]` and `B_out < δ` on `[s₂, r₀]`.
      have hs₁_ex : ∃ s₁ ∈ Ioo ε ((ε + r₀) / 2), ∀ x ∈ (Ω : Set P2), ‖x‖ ≤ s₁ → 1 - δ < B_in x := by
        let f : ℝ → ℝ := fun r ↦ B_in (r • p2E0)
        have hf_c : Continuous f := hBin_cd.continuous.comp (continuous_id.smul continuous_const)
        have hf_ε : f ε = 1 := (hB_one (ε • p2E0) (by rw [norm_smul, Real.norm_of_nonneg hε.le, p2_norm_e0, mul_one])).1
        obtain ⟨t, ht_pos, ht⟩ := Metric.continuousAt_iff.mp hf_c.continuousAt δ hδ_pos
        let s₁ := min (ε + t / 2) ((ε + r₀) / 2 - (r₀ - ε) / 4)
        have hs₁_gt : ε < s₁ := lt_min (by linarith) (by linarith)
        have hs₁_lt : s₁ < (ε + r₀) / 2 := (min_le_right _ _).trans_lt (by linarith)
        refine ⟨s₁, ⟨hs₁_gt, hs₁_lt⟩, fun x hx hxn ↦ ?_⟩
        have hBx : B_in x = f ‖x‖ :=
          (hB_rad x (‖x‖ • p2E0) (by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), p2_norm_e0, mul_one])).1
        rw [hBx]
        have hd : dist ‖x‖ ε < t := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (mem_annulusOpen.mp hx).1)]
          linarith [min_le_left (ε + t / 2) ((ε + r₀) / 2 - (r₀ - ε) / 4)]
        have hfd := ht hd; rw [hf_ε, Real.dist_eq] at hfd
        linarith [(abs_lt.mp hfd).1]
      have hs₂_ex : ∃ s₂ ∈ Ioo ((ε + r₀) / 2) r₀, ∀ x ∈ (Ω : Set P2), s₂ ≤ ‖x‖ → B_out x < δ := by
        let f : ℝ → ℝ := fun r ↦ B_out (r • p2E0)
        have hf_c : Continuous f := hBout_cd.continuous.comp (continuous_id.smul continuous_const)
        have hf_r₀ : f r₀ = 0 := (hB_zero (r₀ • p2E0) (by rw [norm_smul, Real.norm_of_nonneg (hε.trans hεr).le, p2_norm_e0, mul_one])).2
        obtain ⟨t, ht_pos, ht⟩ := Metric.continuousAt_iff.mp hf_c.continuousAt δ hδ_pos
        let s₂ := max (r₀ - t / 2) ((ε + r₀) / 2 + (r₀ - ε) / 4)
        have hs₂_gt : (ε + r₀) / 2 < s₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hs₂_lt : s₂ < r₀ := max_lt (by linarith) (by linarith)
        refine ⟨s₂, ⟨hs₂_gt, hs₂_lt⟩, fun x hx hxn ↦ ?_⟩
        have hBx : B_out x = f ‖x‖ :=
          (hB_rad x (‖x‖ • p2E0) (by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), p2_norm_e0, mul_one])).2
        rw [hBx]
        have hd : dist ‖x‖ r₀ < t := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (mem_annulusOpen.mp hx).2)]
          linarith [le_max_left (r₀ - t / 2) ((ε + r₀) / 2 + (r₀ - ε) / 4)]
        have hfd := ht hd; rw [hf_r₀, Real.dist_eq, sub_zero] at hfd
        exact (abs_lt.mp hfd).2
      obtain ⟨s₁, hs₁, hBin_hi⟩ := hs₁_ex
      obtain ⟨s₂, hs₂, hBout_lo⟩ := hs₂_ex
      have hs₁₂ : s₁ < s₂ := hs₁.2.trans hs₂.1
      let η : ℝ → ℝ := fun t ↦ 1 - Real.smoothTransition ((t - s₁) / (s₂ - s₁))
      have hη_cd : ContDiff ℝ ∞ η :=
        contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
      have hη_c1 : ContDiff ℝ 1 η := hη_cd.of_le (by simp)
      have hη_one : ∀ t, t ≤ s₁ → η t = 1 := fun t ht ↦ by
        simp [η, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hs₁₂).le)]
      have hη_zero : ∀ t, s₂ ≤ t → η t = 0 := fun t ht ↦ by
        have hge : 1 ≤ (t - s₁) / (s₂ - s₁) := (one_le_div (sub_pos.mpr hs₁₂)).mpr (sub_le_sub_right ht s₁)
        simp [η, Real.smoothTransition.one_of_one_le hge]
      let η_P2 : P2 → ℝ := fun x ↦ η ‖x‖
      have hηP2_cd : ContDiffOn ℝ ∞ η_P2 (annulusOpen (ε / 2) (2 * r₀) : Set P2) := fun x hx ↦
        (hη_cd.contDiffAt.comp x (contDiffAt_norm ℝ (norm_pos_iff.mp ((half_pos hε).trans (mem_annulusOpen.mp hx).1)))).contDiffWithinAt
      have hcl_V : closure (Ω : Set P2) ⊆ (annulusOpen (ε / 2) (2 * r₀) : Set P2) := fun x hx ↦ by
        have h1 := closure_annulusOpen_subset hε.le hx
        have hle : ‖x‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using h1.1
        have hge : ε ≤ ‖x‖ := by
          have := h1.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; exact this
        exact mem_annulusOpen.mpr ⟨by linarith, by linarith⟩
      let w_η : W1p volume Ω 2 := w1pOfContDiffOn hΩ_bdd (annulusOpen (ε / 2) (2 * r₀)).isOpen hcl_V
        (hηP2_cd.of_le (by simp))
      let φ_δ : W1p volume Ω 2 :=
        (1 - 2 * δ)⁻¹ • (W1p.posPartAbove (by norm_num) hδ_pos.le w -
          W1p.posPartAbove (by norm_num) h1δ_nn w)
      have hφ_val : (W1p.value φ_δ : P2 → ℝ) =ᵐ[volume.restrict (Ω : Set P2)]
          fun x ↦ (1 - 2 * δ)⁻¹ * (max (g x - δ) 0 - max (g x - (1 - δ)) 0) := by
        have hsm_v := W1p.value_smul_ae (1 - 2 * δ)⁻¹
          (W1p.posPartAbove (by norm_num) hδ_pos.le w -
            W1p.posPartAbove (by norm_num) h1δ_nn w)
        filter_upwards [hsm_v,
          W1p.value_sub_ae (W1p.posPartAbove (by norm_num) hδ_pos.le w) (W1p.posPartAbove (by norm_num) h1δ_nn w),
          W1p.value_posPartAbove_ae (by norm_num) hδ_pos.le w,
          W1p.value_posPartAbove_ae (by norm_num) h1δ_nn w, hwg] with x hsm hsb hp1 hp2 hgx
        rw [hsm, Pi.smul_apply, smul_eq_mul, hsb, Pi.sub_apply, hp1, hp2, hgx]
      have hφ_grad : (W1p.gradient φ_δ : P2 → P2) =ᵐ[volume.restrict (Ω : Set P2)]
          fun x ↦ (1 - 2 * δ)⁻¹ • (if δ < g x ∧ g x < 1 - δ then ∇ g x else 0) := by
        have hsm_ae : (W1p.gradient φ_δ : P2 → P2) =ᵐ[volume.restrict (Ω : Set P2)]
            (1 - 2 * δ)⁻¹ • (W1p.gradient (W1p.posPartAbove (by norm_num) hδ_pos.le w -
              W1p.posPartAbove (by norm_num) h1δ_nn w) : P2 → P2) := by
          dsimp only [φ_δ]
          simpa only [← W1p.gradientL_apply, map_smul] using
            Lp.coeFn_smul (1 - 2 * δ)⁻¹
              (W1p.gradient (W1p.posPartAbove (by norm_num) hδ_pos.le w -
                W1p.posPartAbove (by norm_num) h1δ_nn w))
        have hsb_ae : (W1p.gradient (W1p.posPartAbove (by norm_num) hδ_pos.le w -
            W1p.posPartAbove (by norm_num) h1δ_nn w) : P2 → P2) =ᵐ[volume.restrict (Ω : Set P2)]
            (W1p.gradient (W1p.posPartAbove (by norm_num) hδ_pos.le w) : P2 → P2) -
            (W1p.gradient (W1p.posPartAbove (by norm_num) h1δ_nn w) : P2 → P2) := by
          simpa only [← W1p.gradientL_apply, map_sub] using
            Lp.coeFn_sub (W1p.gradient (W1p.posPartAbove (by norm_num) hδ_pos.le w))
              (W1p.gradient (W1p.posPartAbove (by norm_num) h1δ_nn w))
        filter_upwards [hsm_ae, hsb_ae,
          W1p.gradient_posPartAbove_ae (by norm_num) hδ_pos.le w,
          W1p.gradient_posPartAbove_ae (by norm_num) h1δ_nn w,
          W1p.gradient_ae_eq_zero_on_level_set (by norm_num) w (1 - δ),
          hwg, hwg_grad]
          with x hsm hsb hp1 hp2 hlev hgx hgg
        rw [hsm, Pi.smul_apply, hsb, Pi.sub_apply, hp1, hp2]
        simp only [indicator_apply, mem_ofPred_eq, hgx, hgg]
        congr 1
        by_cases h1 : δ < g x
        · by_cases h2 : g x < 1 - δ
          · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr h2.le), sub_zero, ite_eq_left ⟨h1, h2⟩]
          · by_cases h3 : 1 - δ < g x
            · rw [ite_eq_left h1, ite_eq_left h3, sub_self, ite_eq_right (fun h ↦ h2 h.2)]
            · have heq : g x = 1 - δ := le_antisymm (not_lt.mp h3) (not_lt.mp h2)
              have hg0 : ∇ g x = 0 := by rw [← hgg]; exact hlev (by rw [hgx, heq])
              rw [ite_eq_left h1, ite_eq_right h3, sub_zero, hg0, ite_eq_right (fun h ↦ h2 h.2)]
        · rw [ite_eq_right h1, ite_eq_right (by linarith), sub_zero, ite_eq_right (fun h ↦ h1 h.1)]
      -- `φ_δ - w_η` vanishes near both boundaries, so lies in `w1p0Submodule`.
      classical
      let g_diff : P2 → ℝ := fun x ↦
        if x ∈ (Ω : Set P2) then (1 - 2 * δ)⁻¹ * (max (g x - δ) 0 - max (g x - (1 - δ)) 0) - η ‖x‖ else 0
      have hdiff_mem : φ_δ - w_η ∈ w1p0Submodule volume Ω 2 := by
        refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hΩ_bdd (g := g_diff) ?_ ?_ ?_
        · intro x hx
          by_cases hxΩ : x ∈ (Ω : Set P2)
          · have hcont_in : ContinuousAt (fun y ↦ (1 - 2 * δ)⁻¹ * (max (g y - δ) 0 - max (g y - (1 - δ)) 0) - η ‖y‖) x :=
              (((((hg_smooth.continuousOn.continuousAt (Ω.isOpen.mem_nhds hxΩ)).sub continuousAt_const).max
                continuousAt_const).sub
                ((((hg_smooth.continuousOn.continuousAt (Ω.isOpen.mem_nhds hxΩ)).sub continuousAt_const).max
                continuousAt_const))).const_mul _).sub (hη_cd.continuous.comp continuous_norm).continuousAt
            exact (hcont_in.congr (Filter.eventually_of_mem (Ω.isOpen.mem_nhds hxΩ) fun y hy ↦
              (ite_eq_left hy).symm)).continuousWithinAt
          · have hxfr : x ∈ frontier (Ω : Set P2) :=
              ⟨hx, fun hi ↦ hxΩ (interior_subset hi)⟩
            rcases frontier_annulusOpen_subset hε.le hxfr with h1 | h2
            · have hn : ‖x‖ = ε := by simpa [Metric.mem_sphere, dist_zero_right] using h1
              have hnhds : {y : P2 | ‖y‖ < s₁} ∈ 𝓝 x :=
                isOpen_lt continuous_norm continuous_const |>.mem_nhds (by change ‖x‖ < s₁; linarith [hs₁.1])
              refine ContinuousAt.continuousWithinAt ?_
              exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem hnhds fun y hy ↦ by
                dsimp only [g_diff]
                split_ifs with hyΩ
                · have hgy : 1 - δ < g y := (hBin_hi y hyΩ hy.le).trans_le (hBin_le_g y hyΩ)
                  have hηy : η ‖y‖ = 1 := hη_one ‖y‖ hy.le
                  symm
                  rw [hηy, max_eq_left (by linarith), max_eq_left (by linarith)]
                  field_simp [h12δ_pos.ne']; ring
                · rfl)
            · have hn : ‖x‖ = r₀ := by simpa [Metric.mem_sphere, dist_zero_right] using h2
              have hnhds : {y : P2 | s₂ < ‖y‖} ∈ 𝓝 x :=
                isOpen_lt continuous_const continuous_norm |>.mem_nhds (by change s₂ < ‖x‖; linarith [hs₂.2])
              refine ContinuousAt.continuousWithinAt ?_
              exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem hnhds fun y hy ↦ by
                dsimp only [g_diff]
                split_ifs with hyΩ
                · have hgy : g y < δ := (hg_le_Bout y hyΩ).trans_lt (hBout_lo y hyΩ hy.le)
                  have hηy : η ‖y‖ = 0 := hη_zero ‖y‖ hy.le
                  symm
                  rw [hηy, max_eq_right (by linarith), max_eq_right (by linarith)]
                  ring
                · rfl)
        · intro x hx
          have hxΩ : x ∉ (Ω : Set P2) := fun h ↦ hx.2 (Ω.isOpen.interior_eq.symm ▸ h)
          exact ite_eq_right hxΩ
        · filter_upwards [W1p.value_sub_ae φ_δ w_η, hφ_val,
            w1pOfContDiffOn_value_ae hΩ_bdd (annulusOpen (ε / 2) (2 * r₀)).isOpen hcl_V
              (hηP2_cd.of_le (by simp)), ae_restrict_mem Ω.isOpen.measurableSet] with x hsb hφ hηv hxΩ
          rw [hsb, Pi.sub_apply, hφ, hηv]; simp only [g_diff, η_P2, ite_eq_left hxΩ]
      -- Compute `energyFormH1 a 0 0 w φ_δ = energyFormH1 a 0 0 w w_η = fluxAt a g ρ`.
      have hE_eq_η : energyFormH1 a 0 0 w φ_δ = energyFormH1 a 0 0 w w_η := by
        have hlin : energyFormH1 a 0 0 w (φ_δ - w_η) =
            energyFormH1 a 0 0 w φ_δ - energyFormH1 a 0 0 w w_η := by
          have h1 := map_sub (energyFormH1L hcoeff w) φ_δ w_η
          rw [energyFormH1L_apply, energyFormH1L_apply, energyFormH1L_apply] at h1
          exact h1
        linarith [hw_zero ⟨φ_δ - w_η, hdiff_mem⟩]
      have hE_η_flux : energyFormH1 a 0 0 w w_η = fluxAt a g ρ := by
        rw [energyFormH1_zero_zero_eq_setIntegral]
        have hcongr : ∫ x in (Ω : Set P2), matrixBilinearForm (a x) (W1p.gradient w_η x) (W1p.gradient w x) =
            ∫ x in (Ω : Set P2), matrixBilinearForm (a x) (∇ η_P2 x) (∇ g x) := by
          refine integral_congr_ae ?_
          filter_upwards [w1pOfContDiffOn_gradient_ae hΩ_bdd (annulusOpen (ε / 2) (2 * r₀)).isOpen hcl_V
            (hηP2_cd.of_le (by simp)), hwg_grad] with x h1 h2
          rw [h1, h2]
        rw [hcongr]
        have hfl := setIntegral_radial_mul_fluxAt hε hεr (fun i j ↦ (ha_c1 i j).mono hΩ_sub)
          (hg_smooth.of_le (by simp)) hdiv hη_c1 hρ hs₁.1 hs₁₂ hs₂.2
          (fun t ht ↦ by rw [hη_one t ht, hη_one s₁ le_rfl])
          (fun t ht ↦ by rw [hη_zero t ht, hη_zero s₂ le_rfl])
        rw [hη_one s₁ le_rfl, hη_zero s₂ le_rfl, sub_zero, one_mul] at hfl
        exact hfl
      have hE_φ : energyFormH1 a 0 0 w φ_δ =
          (1 - 2 * δ)⁻¹ * ∫ x in (Ω : Set P2), (Ioo δ (1 - δ)).indicator (fun _ ↦ q x) (g x) := by
        rw [energyFormH1_zero_zero_eq_setIntegral]
        have hcongr : ∫ x in (Ω : Set P2), matrixBilinearForm (a x) (W1p.gradient φ_δ x) (W1p.gradient w x) =
            ∫ x in (Ω : Set P2), (1 - 2 * δ)⁻¹ * (Ioo δ (1 - δ)).indicator (fun _ ↦ q x) (g x) := by
          refine integral_congr_ae ?_
          filter_upwards [hφ_grad, hwg_grad] with x h1 h2
          rw [h1, h2, map_smul, smul_apply, smul_eq_mul]
          congr 1
          by_cases hmem : g x ∈ Ioo δ (1 - δ)
          · rw [ite_eq_left (mem_Ioo.mp hmem), indicator_of_mem hmem]
          · rw [ite_eq_right (fun h ↦ hmem (mem_Ioo.mpr h)), indicator_of_notMem hmem, map_zero, zero_apply]
        rw [hcongr, integral_const_mul]
      rw [← hE_φ, hE_eq_η, hE_η_flux]
    -- Pass to the limit `n → ∞` (`δ = 1/(n+5) → 0⁺`) by dominated convergence.
    have hδ_t : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 5) : ℝ)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 4)
      refine h1.congr fun n ↦ ?_
      dsimp only [Function.comp_def]; push_cast; ring_nf
    have hfac_t : Tendsto (fun n : ℕ ↦ (1 - 2 * (1 / ((n : ℝ) + 5) : ℝ))⁻¹) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hδ_t.const_mul 2)).inv₀ (by norm_num)
      simpa using h
    have hint_t : Tendsto (fun n : ℕ ↦ ∫ x in (Ω : Set P2),
        (Ioo (1 / ((n : ℝ) + 5)) (1 - 1 / ((n : ℝ) + 5))).indicator (fun _ ↦ q x) (g x))
        atTop (𝓝 (∫ x in (Ω : Set P2), q x)) := by
      refine tendsto_integral_of_dominated_convergence q ?_ hq_int ?_ ?_
      · intro n
        have hopen : IsOpen ((Ω : Set P2) ∩ g ⁻¹' Ioo (1 / ((n : ℝ) + 5)) (1 - 1 / ((n : ℝ) + 5))) :=
          hg_smooth.continuousOn.isOpen_inter_preimage Ω.isOpen isOpen_Ioo
        exact (hq_int.aestronglyMeasurable.indicator hopen.measurableSet).congr (by
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          by_cases h : g x ∈ Ioo (1 / ((n : ℝ) + 5)) (1 - 1 / ((n : ℝ) + 5))
          · rw [indicator_of_mem (show x ∈ (Ω : Set P2) ∩ g ⁻¹' Ioo (1 / ((n : ℝ) + 5)) (1 - 1 / ((n : ℝ) + 5)) from ⟨hx, h⟩),
              indicator_of_mem h]
          · rw [indicator_of_notMem (show x ∉ (Ω : Set P2) ∩ g ⁻¹' Ioo (1 / ((n : ℝ) + 5)) (1 - 1 / ((n : ℝ) + 5)) from fun hm ↦ h hm.2),
              indicator_of_notMem h])
      · intro n
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        by_cases hm : g x ∈ Ioo (1 / ((n : ℝ) + 5)) (1 - 1 / ((n : ℝ) + 5))
        · rw [indicator_of_mem hm, Real.norm_of_nonneg (hq_nn x hx)]
        · rw [indicator_of_notMem hm, norm_zero]; exact hq_nn x hx
      · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        have hgb := hg_bounds x hx
        by_cases h01 : 0 < g x ∧ g x < 1
        · have hev : ∀ᶠ n : ℕ in atTop, g x ∈ Ioo (1 / ((n : ℝ) + 5)) (1 - 1 / ((n : ℝ) + 5)) := by
            have h1 := hδ_t.eventually (gt_mem_nhds h01.1)
            have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_t).eventually (lt_mem_nhds (by linarith : g x < 1 - 0))
            filter_upwards [h1, h2] with n hn1 hn2
            exact ⟨hn1, hn2⟩
          exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (indicator_of_mem hn _).symm)
        · -- `g x = 0` or `g x = 1`: interior extremum on open `Ω` forces `∇ g x = 0`, so `q x = 0`.
          have hgrad0 : ∇ g x = 0 := by
            have hfd : HasFDerivAt g (innerSL ℝ (∇ g x)) x :=
              (hasGradientAt_iff_hasFDerivAt.mp
                (((hg_smooth.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasGradientAt))
            have hzero_f : fderiv ℝ g x = 0 := by
              rcases (show g x = 0 ∨ g x = 1 by
                by_contra hc; push Not at hc
                exact h01 ⟨lt_of_le_of_ne hgb.1 (Ne.symm hc.1), lt_of_le_of_ne hgb.2 hc.2⟩) with h0 | h1
              · exact IsLocalMin.fderiv_eq_zero (Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ by
                  rw [h0]; exact (hg_bounds y hy).1)
              · exact IsLocalMax.fderiv_eq_zero (Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ by
                  rw [h1]; exact (hg_bounds y hy).2)
            rw [hfd.fderiv] at hzero_f
            have := DFunLike.congr_fun hzero_f (∇ g x)
            simp only [innerSL_apply_apply, zero_apply, real_inner_self_eq_norm_sq] at this
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
          have hq0 : q x = 0 := by simp [q, hgrad0]
          simp [hq0]
    have hprod_t := hfac_t.mul hint_t
    rw [one_mul, ← hF_eq] at hprod_t
    exact tendsto_nhds_unique (tendsto_const_nhds.congr hseq_eq) hprod_t
  -- Positivity `0 < F`.
  have hF_pos : 0 < F := by
    have hF_nn : 0 ≤ F := by
      dsimp only [F]; rw [energyFormH1_zero_zero_eq_setIntegral]
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have h1 := hell_Ω.lower_bound hx (W1p.gradient w x)
      rw [Matrix.toQuadraticForm'_apply] at h1
      exact (mul_nonneg hell_Ω.pos.le (sq_nonneg _)).trans (by simpa [matrixBilinearForm_apply] using h1)
    refine lt_of_le_of_ne hF_nn fun h0 ↦ ?_
    have hF0 : ∫ x in (Ω : Set P2), ‖∇ g x‖ ^ 2 = 0 := by
      have hle : lam * ∫ x in (Ω : Set P2), ‖∇ g x‖ ^ 2 ≤ F := by
        dsimp only [F]; rw [energyFormH1_zero_zero_eq_setIntegral, ← integral_const_mul]
        have hg_l2 : IntegrableOn (fun x ↦ ‖W1p.gradient w x‖ ^ 2) (Ω : Set P2) volume :=
          (Lp.memLp (W1p.gradient w)).norm.integrable_sq
        have hmw_int : IntegrableOn (fun x ↦ matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient w x))
            (Ω : Set P2) volume := by
          have hgg : ContinuousOn (∇ g) (Ω : Set P2) := by
            have hfd := hg_smooth.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)
            refine ContinuousOn.congr (f := fun y ↦ (fderiv ℝ g y p2E0) • p2E0 + (fderiv ℝ g y p2E1) • p2E1)
              ((((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd).smul continuousOn_const).add
                (((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd).smul continuousOn_const))
              fun y _ ↦ by dsimp only; rw [← p2_gradient_apply_0 g y, ← p2_gradient_apply_1 g y, ← p2_eq_lin_comb]
          have hcont_q : ContinuousOn (fun x ↦ matrixBilinearForm (a x) (∇ g x) (∇ g x)) (Ω : Set P2) := by
            have ht (i j : Fin 2) : ContinuousOn (fun x : P2 ↦ (∇ g x) i * a x i j * (∇ g x) j) (Ω : Set P2) :=
              (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hgg).mul
                ((ha_smooth i j).continuousOn.mono hΩ_sub)).mul
                ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hgg)
            refine (((ht 0 0).add (ht 0 1)).add ((ht 1 0).add (ht 1 1))).congr fun x _ ↦ ?_
            simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.add_apply]; ring
          have hmeas : AEStronglyMeasurable
              (fun x ↦ matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient w x))
              (volume.restrict (Ω : Set P2)) :=
            (hcont_q.aestronglyMeasurable Ω.isOpen.measurableSet).congr (by
              filter_upwards [hwg_grad] with x hx; rw [hx])
          refine (hg_l2.const_mul Lam).mono' hmeas ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          have hb := hell_Ω.upper_bound hx (W1p.gradient w x) (W1p.gradient w x)
          calc ‖matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient w x)‖
              = |matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient w x)| := Real.norm_eq_abs _
            _ ≤ Lam * ‖W1p.gradient w x‖ * ‖W1p.gradient w x‖ := by simpa [matrixBilinearForm_apply] using hb
            _ = Lam * ‖W1p.gradient w x‖ ^ 2 := by ring
        refine integral_mono_ae ?_ hmw_int ?_
        · exact ((integrable_congr (by filter_upwards [hwg_grad] with x hx; rw [hx])).mp hg_l2).const_mul lam
        · filter_upwards [hwg_grad, ae_restrict_mem Ω.isOpen.measurableSet] with x hgx hx
          have h1 := hell_Ω.lower_bound hx (∇ g x)
          rw [Matrix.toQuadraticForm'_apply] at h1
          rw [hgx]; simpa [matrixBilinearForm_apply] using h1
      have hnn : 0 ≤ ∫ x in (Ω : Set P2), ‖∇ g x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith [hell_Ω.pos]
    have hgrad_ae0 : (fun x ↦ ‖∇ g x‖ ^ 2) =ᵐ[volume.restrict (Ω : Set P2)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (by
        have hg_l2 : IntegrableOn (fun x ↦ ‖W1p.gradient w x‖ ^ 2) (Ω : Set P2) volume :=
          (Lp.memLp (W1p.gradient w)).norm.integrable_sq
        exact (integrable_congr (by filter_upwards [hwg_grad] with x hx; rw [hx])).mp hg_l2)).mp hF0
    have hgrad_0 : ∀ x ∈ (Ω : Set P2), ∇ g x = 0 := fun x hx ↦ by
      have hcont : ContinuousOn (fun y ↦ ‖∇ g y‖ ^ 2) (Ω : Set P2) := by
        have hfd := hg_smooth.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)
        have hgg : ContinuousOn (∇ g) (Ω : Set P2) :=
          ContinuousOn.congr (f := fun y ↦ (fderiv ℝ g y p2E0) • p2E0 + (fderiv ℝ g y p2E1) • p2E1)
            ((((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd).smul continuousOn_const).add
              (((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd).smul continuousOn_const))
            fun y _ ↦ by dsimp only; rw [← p2_gradient_apply_0 g y, ← p2_gradient_apply_1 g y, ← p2_eq_lin_comb]
        exact hgg.norm.pow 2
      have hpt := Measure.eqOn_open_of_ae_eq hgrad_ae0 Ω.isOpen hcont continuousOn_const hx
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hpt)
    -- `g` is constant along the positive radial segment `(ε, r₀) • p2E0`, contradicting `B_in ≤ g ≤ B_out`.
    have hrad_c : ∀ r₁ ∈ Ioo ε r₀, ∀ r₂ ∈ Ioo ε r₀, g (r₁ • p2E0) = g (r₂ • p2E0) := fun r₁ hr₁ r₂ hr₂ ↦
      (convex_Ioo ε r₀).is_const_of_fderivWithin_eq_zero
        (fun r hr ↦ by
          have hm : r • p2E0 ∈ (Ω : Set P2) := mem_annulusOpen.mpr
            ⟨by rw [norm_smul, Real.norm_of_nonneg (hε.trans hr.1).le, p2_norm_e0, mul_one]; exact hr.1,
             by rw [norm_smul, Real.norm_of_nonneg (hε.trans hr.1).le, p2_norm_e0, mul_one]; exact hr.2⟩
          exact (((hg_smooth.contDiffAt (Ω.isOpen.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
            r (by simpa using (hasDerivAt_id r).smul_const p2E0)).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          have hm : r • p2E0 ∈ (Ω : Set P2) := mem_annulusOpen.mpr
            ⟨by rw [norm_smul, Real.norm_of_nonneg (hε.trans hr.1).le, p2_norm_e0, mul_one]; exact hr.1,
             by rw [norm_smul, Real.norm_of_nonneg (hε.trans hr.1).le, p2_norm_e0, mul_one]; exact hr.2⟩
          have hd := ((hg_smooth.contDiffAt (Ω.isOpen.mem_nhds hm)).differentiableAt (by simp)).hasGradientAt
          have h0 : fderiv ℝ g (r • p2E0) = 0 := by
            rw [(hasGradientAt_iff_hasFDerivAt.mp hd).fderiv, hgrad_0 _ hm]; simp
          have hd' := (hasGradientAt_iff_hasFDerivAt.mp hd).comp_hasDerivAt r
            (by simpa using (hasDerivAt_id r).smul_const p2E0)
          rw [fderivWithin_of_isOpen isOpen_Ioo hr, hd'.hasFDerivAt.fderiv]
          exact ContinuousLinearMap.ext fun v ↦ by simp [hgrad_0 _ hm]) hr₁ hr₂
    have hmid : (ε + r₀) / 2 ∈ Ioo ε r₀ := ⟨by linarith, by linarith⟩
    have ht1 : Tendsto (fun n : ℕ ↦ g ((ε + (r₀ - ε) / ((n : ℝ) + 3)) • p2E0)) atTop (𝓝 1) := by
      have harg : Tendsto (fun n : ℕ ↦ (ε + (r₀ - ε) / ((n : ℝ) + 3)) • p2E0) atTop (𝓝[Ω] (ε • p2E0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall fun n ↦ ?_)
        · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
          have h1' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
            h1.congr fun n ↦ by dsimp only [Function.comp_def]; push_cast; ring_nf
          have h2 : Tendsto (fun n : ℕ ↦ ε + (r₀ - ε) / ((n : ℝ) + 3)) atTop (𝓝 ε) := by
            simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := ε)).add (h1'.const_mul (r₀ - ε))
          exact h2.smul_const p2E0
        · refine mem_annulusOpen.mpr ?_
          have hpos : 0 < (r₀ - ε) / ((n : ℝ) + 3) := by positivity
          have hlt : (r₀ - ε) / ((n : ℝ) + 3) < r₀ - ε := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith
          rw [norm_smul, Real.norm_of_nonneg (by linarith), p2_norm_e0, mul_one]
          exact ⟨by linarith, by linarith⟩
      exact (hlim_in (ε • p2E0) (by simp [norm_smul, Real.norm_of_nonneg hε.le, p2_norm_e0])).comp harg
    have ht0 : Tendsto (fun n : ℕ ↦ g ((r₀ - (r₀ - ε) / ((n : ℝ) + 3)) • p2E0)) atTop (𝓝 0) := by
      have harg : Tendsto (fun n : ℕ ↦ (r₀ - (r₀ - ε) / ((n : ℝ) + 3)) • p2E0) atTop (𝓝[Ω] (r₀ • p2E0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall fun n ↦ ?_)
        · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
          have h1' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
            h1.congr fun n ↦ by dsimp only [Function.comp_def]; push_cast; ring_nf
          have h2 : Tendsto (fun n : ℕ ↦ r₀ - (r₀ - ε) / ((n : ℝ) + 3)) atTop (𝓝 r₀) := by
            simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := r₀)).sub (h1'.const_mul (r₀ - ε))
          exact h2.smul_const p2E0
        · refine mem_annulusOpen.mpr ?_
          have hpos : 0 < (r₀ - ε) / ((n : ℝ) + 3) := by positivity
          have hlt : (r₀ - ε) / ((n : ℝ) + 3) < r₀ - ε := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith
          rw [norm_smul, Real.norm_of_nonneg (by linarith), p2_norm_e0, mul_one]
          exact ⟨by linarith, by linarith⟩
      exact (hlim_out (r₀ • p2E0) (by simp [norm_smul, Real.norm_of_nonneg (hε.trans hεr).le, p2_norm_e0])).comp harg
    have heq1 : g (((ε + r₀) / 2) • p2E0) = 1 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦
        (hrad_c _ hmid _ ⟨by linarith [show 0 < (r₀ - ε) / ((n : ℝ) + 3) by positivity],
          by have : (r₀ - ε) / ((n : ℝ) + 3) < r₀ - ε := by rw [div_lt_iff₀ (by positivity)]; nlinarith
             linarith⟩)) ht1
    have heq0 : g (((ε + r₀) / 2) • p2E0) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦
        (hrad_c _ hmid _ ⟨by have : (r₀ - ε) / ((n : ℝ) + 3) < r₀ - ε := by rw [div_lt_iff₀ (by positivity)]; nlinarith
                             linarith,
          by linarith [show 0 < (r₀ - ε) / ((n : ℝ) + 3) by positivity]⟩)) ht0
    linarith
  -- Dirichlet principle: `F ≤ energyFormH1 a 0 0 u u` whenever `u - w ∈ w1p0Submodule`.
  have hdirichlet : ∀ u : W1p volume Ω 2, u - w ∈ w1p0Submodule volume Ω 2 → F ≤ energyFormH1 a 0 0 u u := by
    intro u hu
    let z : W1p volume Ω 2 := u - w
    have hu_eq : u = w + z := by dsimp only [z]; abel
    have hexp : energyFormH1 a 0 0 u u = F + energyFormH1 a 0 0 z z := by
      have h1 : energyFormH1 a 0 0 (w + z) (w + z) =
          energyFormH1 a 0 0 w w + energyFormH1 a 0 0 w z +
          energyFormH1 a 0 0 z w + energyFormH1 a 0 0 z z := by
        simp only [← energyFormH1L_apply hcoeff, map_add, add_apply]; ring
      have hsym : energyFormH1 a 0 0 z w = energyFormH1 a 0 0 w z := by
        rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
        refine integral_congr_ae (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ ?_)
        have hs := hsymm x (hΩ_sub hx)
        simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        have h01 : a x 1 0 = a x 0 1 := by
          have := congrFun (congrFun hs 0) 1; simpa [Matrix.transpose_apply] using this
        rw [h01]; ring
      have hz0 : energyFormH1 a 0 0 w z = 0 := hw_zero ⟨z, hu⟩
      rw [hu_eq, h1, hsym, hz0]; dsimp only [F]; ring
    have hz_nn : 0 ≤ energyFormH1 a 0 0 z z := by
      rw [energyFormH1_zero_zero_eq_setIntegral]
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have h1 := hell_Ω.lower_bound hx (W1p.gradient z x)
      rw [Matrix.toQuadraticForm'_apply] at h1
      exact (mul_nonneg hell_Ω.pos.le (sq_nonneg _)).trans (by simpa [matrixBilinearForm_apply] using h1)
    linarith
  exact ⟨w, g, F, hg_smooth, hwg, hwg_grad, hw_zero, hdiv, hg_bounds, hlim_in, hlim_out,
    rfl, hF_pos, hflux_eq_F, hdirichlet⟩

end DirichletPotential

/-! ## Section 4: Uniform bounds, compactness, and limit harmonic potential on `A(0, r₀)` -/

section LimitPotential

/-- Pointwise Harnack inequality on a ball, upgraded from `exists_ae_ae_value_le_mul_value`
via continuity of the classical representative. -/
private lemma exists_harnack_const_of_isCompact_isConnected
    {Ω : TopologicalSpace.Opens P2} {K : Set P2}
    (hK_cpt : IsCompact K) (hK_conn : IsConnected K) (hK_sub : K ⊆ (Ω : Set P2))
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Ω : Set P2) a lam Lam)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set P2))) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (u : W1p volume Ω 2) (g : P2 → ℝ),
      ContinuousOn g (Ω : Set P2) →
      (W1p.value u : P2 → ℝ) =ᵐ[volume.restrict (Ω : Set P2)] g →
      (∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 u (v : W1p volume Ω 2) = 0) →
      (∀ x ∈ (Ω : Set P2), 0 ≤ g x) →
      ∀ x ∈ K, ∀ y ∈ K, g y ≤ H * g x := by
  obtain ⟨C₀, hC₀_pos, hHarn⟩ :=
    exists_ae_ae_value_le_mul_value (mu := volume) (ι := Fin 2) (lam := lam) (Lam := Lam)
  let C : ℝ := max 1 C₀
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
  -- Cover `K` by balls `B(x, r x)` such that `B(x, 16 * √2 * r x) ⊆ Ω`.
  have hr_ex : ∀ x : K, ∃ r > 0, ball x.val (16 * √(Fintype.card (Fin 2)) * r) ⊆ (Ω : Set P2) := by
    intro x
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x.val (hK_sub x.property)
    have hs_pos : 0 < 16 * √(Fintype.card (Fin 2) : ℝ) := by positivity
    refine ⟨δ / (32 * √(Fintype.card (Fin 2) : ℝ)), by positivity, fun y hy ↦ hδ_sub ?_⟩
    rw [Metric.mem_ball] at hy ⊢
    calc dist y x.val < 16 * √(Fintype.card (Fin 2)) * (δ / (32 * √(Fintype.card (Fin 2)))) := hy
      _ = δ / 2 := by field_simp [show (√(Fintype.card (Fin 2) : ℝ)) ≠ 0 by positivity]; ring
      _ < δ := half_lt_self hδ_pos
  choose r hr_pos hr_sub using hr_ex
  have hcov : K ⊆ ⋃ x : K, ball x.val (r x) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨s, hs_cov⟩ := hK_cpt.elim_finite_subcover (fun x : K ↦ ball x.val (r x))
    (fun _ ↦ isOpen_ball) hcov
  refine ⟨C ^ (s.card + 1), one_le_pow₀ hC_ge1, fun u g hg_cont hug hu_harm hg_nn x hx y hy ↦ ?_⟩
  -- Pointwise Harnack on each covering ball `B(p, r p)`.
  have hball_pt : ∀ p ∈ s, ∀ x' ∈ ball p.val (r p), ∀ y' ∈ ball p.val (r p), g y' ≤ C * g x' := by
    intro p _
    have hB_sub : ball p.val (r p) ⊆ (Ω : Set P2) := fun z hz ↦ hr_sub p (by
      rw [Metric.mem_ball] at hz ⊢
      have hsq : 1 ≤ √(Fintype.card (Fin 2) : ℝ) := by
        exact Real.one_le_sqrt.mpr (by norm_num)
      nlinarith [hr_pos p])
    have hae := hHarn hell ha_meas hu_harm
      (by filter_upwards [hug, ae_restrict_mem Ω.isOpen.measurableSet] with z hzu hz
          rw [hzu]; exact hg_nn z hz) (hr_sub p)
    have hgu_B : (W1p.value u : P2 → ℝ) =ᵐ[volume.restrict (ball p.val (r p))] g :=
      ae_restrict_of_ae_restrict_of_subset hB_sub hug
    have hae_g : ∀ᵐ x' ∂volume.restrict (ball p.val (r p)),
        ∀ᵐ y' ∂volume.restrict (ball p.val (r p)), g y' ≤ C * g x' := by
      filter_upwards [hae, hgu_B, ae_restrict_mem isOpen_ball.measurableSet] with x' hx' hgx' hxB
      filter_upwards [hx', hgu_B] with y' hy' hgy'
      have h1 : g y' ≤ C₀ * g x' := by rw [← hgy', ← hgx']; exact hy'
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (hg_nn x' (hB_sub hxB)))
    have hg_B : ContinuousOn g (ball p.val (r p)) := hg_cont.mono hB_sub
    have hle_ae_x : ∀ᵐ x' ∂volume.restrict (ball p.val (r p)),
        ∀ y' ∈ ball p.val (r p), g y' ≤ C * g x' := by
      filter_upwards [hae_g] with x' hx' y' hy'
      by_contra hlt; push Not at hlt
      let Vbad := ball p.val (r p) ∩ {y' | C * g x' < g y'}
      have hVopen : IsOpen Vbad :=
        hg_B.isOpen_inter_preimage isOpen_ball isOpen_Ioi
      have hV_null : volume Vbad = 0 := by
        have h1 : ∀ᵐ z ∂volume.restrict (ball p.val (r p)), z ∉ {y' | C * g x' < g y'} := by
          filter_upwards [hx'] with z hz; exact not_lt.mpr hz
        rw [ae_restrict_iff' isOpen_ball.measurableSet, ae_iff] at h1
        have heq : {z | ¬ (z ∈ ball p.val (r p) → z ∉ {y' | C * g x' < g y'})} = Vbad := by
          ext z; simp [Vbad]
        rw [← heq]; exact h1
      exact hVopen.measure_ne_zero volume ⟨y', hy', hlt⟩ hV_null
    intro x' hx' y' hy'
    by_contra hlt; push Not at hlt
    let Ubad := ball p.val (r p) ∩ {z | C * g z < g y'}
    have hUopen : IsOpen Ubad :=
      (continuousOn_const.mul hg_B).isOpen_inter_preimage isOpen_ball isOpen_Iio
    have hU_null : volume Ubad = 0 := by
      have h1 : ∀ᵐ z ∂volume.restrict (ball p.val (r p)), z ∉ {z | C * g z < g y'} := by
        filter_upwards [hle_ae_x] with z hz; exact not_lt.mpr (hz y' hy')
      rw [ae_restrict_iff' isOpen_ball.measurableSet, ae_iff] at h1
      have heq : {z | ¬ (z ∈ ball p.val (r p) → z ∉ {z | C * g z < g y'})} = Ubad := by
        ext z; simp [Ubad]
      rw [← heq]; exact h1
    exact hUopen.measure_ne_zero volume ⟨x', hx', hlt⟩ hU_null
  -- Chain `x` to `y` across at most `s.card` overlapping balls in `s` via connectedness of `K`.
  classical
  let reach : ℕ → Finset K := fun k ↦ Nat.rec
    (s.filter fun p ↦ x ∈ ball p.val (r p))
    (fun _ prev ↦ s.filter fun q ↦ q ∈ prev ∨ ∃ p ∈ prev, (ball p.val (r p) ∩ ball q.val (r q) ∩ K).Nonempty)
    k
  have hreach_sub : ∀ k, reach k ⊆ s := fun k ↦ by
    cases k <;> exact Finset.filter_subset _ _
  have hreach_mono : ∀ k, reach k ⊆ reach (k + 1) := fun k q hq ↦
    Finset.mem_filter.mpr ⟨hreach_sub k hq, Or.inl hq⟩
  have hreach_bound : ∀ k, ∀ p ∈ reach k, ∀ z ∈ ball p.val (r p), g z ≤ C ^ (k + 1) * g x := by
    intro k
    induction k with
    | zero =>
      intro p hp z hz
      have hps : p ∈ s := (Finset.mem_filter.mp hp).1
      have hxp : x ∈ ball p.val (r p) := (Finset.mem_filter.mp hp).2
      simpa using hball_pt p hps x hxp z hz
    | succ k ih =>
      intro q hq z hz
      have hqs : q ∈ s := (Finset.mem_filter.mp hq).1
      rcases (Finset.mem_filter.mp hq).2 with hprev | ⟨p, hp, w, ⟨hwp, hwq⟩, _⟩
      · calc g z ≤ C ^ (k + 1) * g x := ih q hprev z hz
          _ = 1 * (C ^ (k + 1) * g x) := (one_mul _).symm
          _ ≤ C * (C ^ (k + 1) * g x) :=
              mul_le_mul_of_nonneg_right hC_ge1 (mul_nonneg (pow_nonneg hC_pos.le _) (hg_nn x (hK_sub hx)))
          _ = C ^ (k + 2) * g x := by ring
      · calc g z ≤ C * g w := hball_pt q hqs w hwq z hz
          _ ≤ C * (C ^ (k + 1) * g x) :=
              mul_le_mul_of_nonneg_left (ih p hp w hwp) hC_pos.le
          _ = C ^ (k + 2) * g x := by ring
  -- Stabilization by cardinality: `∃ k ≤ s.card, reach (k + 1) = reach k`.
  have hstab : ∃ k ≤ s.card, reach (k + 1) = reach k := by
    by_contra hno; push Not at hno
    have hcard : ∀ k ≤ s.card + 1, k ≤ (reach k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hss : reach k ⊂ reach (k + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hreach_mono k, (hno k (by omega)).symm⟩
        exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Finset.card_lt_card hss))
    have hle : (reach (s.card + 1)).card ≤ s.card := Finset.card_le_card (hreach_sub (s.card + 1))
    have := hcard (s.card + 1) le_rfl
    omega
  obtain ⟨k, hk_le, hk_eq⟩ := hstab
  -- Connectedness gives `K ⊆ ⋃ p ∈ reach k, ball p.val (r p)`.
  let U₁ : Set P2 := ⋃ p ∈ reach k, ball p.val (r p)
  let U₂ : Set P2 := ⋃ p ∈ s \ reach k, ball p.val (r p)
  have hU₁_open : IsOpen U₁ := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hU₂_open : IsOpen U₂ := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hK_cov12 : K ⊆ U₁ ∪ U₂ := fun z hz ↦ by
    obtain ⟨p, hps, hzp⟩ := mem_iUnion₂.mp (hs_cov hz)
    by_cases hpr : p ∈ reach k
    · exact Or.inl (mem_biUnion hpr hzp)
    · exact Or.inr (mem_biUnion (Finset.mem_sdiff.mpr ⟨hps, hpr⟩) hzp)
  have hxU₁ : x ∈ U₁ := by
    obtain ⟨p, hps, hxp⟩ := mem_iUnion₂.mp (hs_cov hx)
    have hp0 : p ∈ reach 0 := Finset.mem_filter.mpr ⟨hps, hxp⟩
    have hmono : ∀ j, reach 0 ⊆ reach j := fun j ↦ by
      induction j with
      | zero => exact Subset.rfl
      | succ j ih => exact ih.trans (hreach_mono j)
    exact mem_biUnion (hmono k hp0) hxp
  have hdisj : ¬ (K ∩ (U₁ ∩ U₂)).Nonempty := by
    rintro ⟨w, hwK, hw1, hw2⟩
    obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.mp hw1
    obtain ⟨q, hq, hwq⟩ := mem_iUnion₂.mp hw2
    have hqs : q ∈ s := (Finset.mem_sdiff.mp hq).1
    have hqnr : q ∉ reach k := (Finset.mem_sdiff.mp hq).2
    have hq_next : q ∈ reach (k + 1) :=
      Finset.mem_filter.mpr ⟨hqs, Or.inr ⟨p, hp, w, ⟨hwp, hwq⟩, hwK⟩⟩
    exact hqnr (hk_eq ▸ hq_next)
  have hyU₁ : y ∈ U₁ := by
    rcases hK_cov12 hy with hy1 | hy2
    · exact hy1
    · exfalso
      have hne1 : (K ∩ U₁).Nonempty := ⟨x, hx, hxU₁⟩
      have hne2 : (K ∩ U₂).Nonempty := ⟨y, hy, hy2⟩
      exact hdisj (hK_conn.isPreconnected U₁ U₂ hU₁_open hU₂_open hK_cov12 hne1 hne2)
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hyU₁
  calc g y ≤ C ^ (k + 1) * g x := hreach_bound k p hp y hyp
    _ ≤ C ^ (s.card + 1) * g x :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC_ge1 (Nat.add_le_add_right hk_le 1))
          (hg_nn x (hK_sub hx))

/-- Cauchy–Schwarz inequality for a symmetric positive-semidefinite matrix bilinear form
integrated over a measurable set. -/
private lemma setIntegral_matrixBilinearForm_sq_le
    {s : Set P2} {a : P2 → Matrix (Fin 2) (Fin 2) ℝ}
    {ξ η : P2 → P2}
    (hsymm : ∀ x ∈ s, (a x).IsSymm)
    (hpsd : ∀ x ∈ s, ∀ v : P2, 0 ≤ matrixBilinearForm (a x) v v)
    (hs : MeasurableSet s)
    (hξξ : IntegrableOn (fun x ↦ matrixBilinearForm (a x) (ξ x) (ξ x)) s volume)
    (hξη : IntegrableOn (fun x ↦ matrixBilinearForm (a x) (ξ x) (η x)) s volume)
    (hηη : IntegrableOn (fun x ↦ matrixBilinearForm (a x) (η x) (η x)) s volume) :
    (∫ x in s, matrixBilinearForm (a x) (ξ x) (η x)) ^ 2 ≤
      (∫ x in s, matrixBilinearForm (a x) (ξ x) (ξ x)) *
      (∫ x in s, matrixBilinearForm (a x) (η x) (η x)) := by
  set A := ∫ x in s, matrixBilinearForm (a x) (ξ x) (ξ x)
  set B := ∫ x in s, matrixBilinearForm (a x) (ξ x) (η x)
  set C := ∫ x in s, matrixBilinearForm (a x) (η x) (η x)
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * B * t + C * t ^ 2 := by
    intro t
    have hpt : ∀ x ∈ s, 0 ≤ matrixBilinearForm (a x) (ξ x) (ξ x) +
        2 * matrixBilinearForm (a x) (ξ x) (η x) * t +
        matrixBilinearForm (a x) (η x) (η x) * t ^ 2 := fun x hx ↦ by
      have h0 := hpsd x hx (ξ x + t • η x)
      have hsw : matrixBilinearForm (a x) (η x) (ξ x) = matrixBilinearForm (a x) (ξ x) (η x) := by
        have hsy := hsymm x hx
        have h01 : a x 1 0 = a x 0 1 := by
          have := congrFun (congrFun hsy 0) 1; simpa [Matrix.transpose_apply] using this
        simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        rw [h01]; ring
      have hexp : matrixBilinearForm (a x) (ξ x + t • η x) (ξ x + t • η x) =
          matrixBilinearForm (a x) (ξ x) (ξ x) +
          2 * matrixBilinearForm (a x) (ξ x) (η x) * t +
          matrixBilinearForm (a x) (η x) (η x) * t ^ 2 := by
        simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hsw]; ring
      linarith
    have hint := integral_nonneg_of_ae (ae_restrict_of_forall_mem (μ := volume) hs hpt)
    have hlin : ∫ x in s, (matrixBilinearForm (a x) (ξ x) (ξ x) +
        2 * matrixBilinearForm (a x) (ξ x) (η x) * t +
        matrixBilinearForm (a x) (η x) (η x) * t ^ 2) = A + 2 * B * t + C * t ^ 2 := by
      have h12 : IntegrableOn (fun x ↦ matrixBilinearForm (a x) (ξ x) (ξ x) +
          2 * matrixBilinearForm (a x) (ξ x) (η x) * t) s volume :=
        hξξ.add ((hξη.const_mul 2).mul_const t)
      rw [integral_add h12 (hηη.mul_const (t ^ 2)),
        integral_add hξξ ((hξη.const_mul 2).mul_const t),
        integral_mul_const, integral_mul_const, integral_const_mul]
    linarith
  have hC_nn : 0 ≤ C := integral_nonneg_of_ae (ae_restrict_of_forall_mem (μ := volume) hs fun x hx ↦ hpsd x hx (η x))
  have hA_nn : 0 ≤ A := integral_nonneg_of_ae (ae_restrict_of_forall_mem (μ := volume) hs fun x hx ↦ hpsd x hx (ξ x))
  by_cases hC0 : C = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have hbad := hquad (-(A + 1) / (2 * B))
      rw [hC0] at hbad
      have hval : A + 2 * B * (-(A + 1) / (2 * B)) + 0 * (-(A + 1) / (2 * B)) ^ 2 = -1 := by
        field_simp [hne]; ring
      linarith
    simp [hB0, hC0]
  · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
    have hmin := hquad (-B / C)
    have hval : A + 2 * B * (-B / C) + C * (-B / C) ^ 2 = (A * C - B ^ 2) / C := by
      field_simp [hC_pos.ne']; ring
    rw [hval, div_nonneg_iff] at hmin
    rcases hmin with ⟨h, _⟩ | ⟨_, h⟩
    · linarith
    · linarith

/-- If `w` is `a`-harmonic with smooth representative `g` on `A(ε, r₀)`, `g > t` on `‖x‖ ≤ s₁`,
`g < t` on `‖x‖ ≥ s₂`, and `g → 0` on `|x| = r₀`, then `energyFormH1 a 0 0 w (min(w, t)) = t * fluxAt a g ρ`. -/
private lemma energyFormH1_trunc_eq_fluxAt {ε r₀ : ℝ} (hε : 0 < ε) (hεr : ε < r₀)
    {V : Set P2} (_hV_open : IsOpen V)
    (hK_sub : closedBall (0 : P2) r₀ \ ball (0 : P2) ε ⊆ V)
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn V a lam Lam)
    (ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) V)
    {w : W1p volume (annulusOpen ε r₀) 2} {g : P2 → ℝ}
    (hg_smooth : ContDiffOn ℝ ∞ g (annulusOpen ε r₀ : Set P2))
    (hwg : (W1p.value w : P2 → ℝ) =ᵐ[volume.restrict (annulusOpen ε r₀ : Set P2)] g)
    (hwg_grad : (W1p.gradient w : P2 → P2) =ᵐ[volume.restrict (annulusOpen ε r₀ : Set P2)] ∇ g)
    (hw_zero : ∀ v : W1p0 volume (annulusOpen ε r₀) 2,
      energyFormH1 a 0 0 w (v : W1p volume (annulusOpen ε r₀) 2) = 0)
    (hdiv : ∀ x ∈ (annulusOpen ε r₀ : Set P2), varDivGrad a g x = 0)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo ε ((ε + r₀) / 2)) (hs₂ : s₂ ∈ Ioo ((ε + r₀) / 2) r₀)
    {t : ℝ} (ht_pos : 0 < t)
    (hhi : ∀ x ∈ (annulusOpen ε r₀ : Set P2), ‖x‖ ≤ s₁ → t < g x)
    (hlo : ∀ x ∈ (annulusOpen ε r₀ : Set P2), s₂ ≤ ‖x‖ → g x < t)
    (hzero_out : ∀ x ∈ Metric.sphere (0 : P2) r₀,
      Tendsto g (𝓝[(annulusOpen ε r₀ : Set P2)] x) (𝓝 0))
    {ρ : ℝ} (hρ : ρ ∈ Ioo ε r₀) :
    let u_min : W1p volume (annulusOpen ε r₀) 2 :=
      w - W1p.posPartAbove (by norm_num) ht_pos.le w
    energyFormH1 a 0 0 w u_min = t * fluxAt a g ρ := by
  intro u_min
  let Ω : TopologicalSpace.Opens P2 := annulusOpen ε r₀
  have hΩ_bdd : Bornology.IsBounded (Ω : Set P2) := isBounded_annulusOpen ε r₀
  have hcl_sub : closure (Ω : Set P2) ⊆ V := (closure_annulusOpen_subset hε.le).trans hK_sub
  have hΩ_sub : (Ω : Set P2) ⊆ V := subset_closure.trans hcl_sub
  have hell_Ω : UniformlyEllipticOn (Ω : Set P2) a lam Lam := hell.mono_set hΩ_sub
  have ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set P2)) := by
    have hcont : ContinuousOn (fun x i j ↦ a x i j) V :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (ha_smooth i j).continuousOn
    exact (hcont.mono hΩ_sub).aestronglyMeasurable Ω.isOpen.measurableSet
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) hell_Ω.upper_nonneg ha_meas
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ hell_Ω.upper_bound hx η ξ)
    (beta := (0 : ℝ)) (fun _ _ ↦ by simp) (gamma := (0 : ℝ)) (fun _ _ ↦ by simp)
  have hs₁₂ : s₁ < s₂ := hs₁.2.trans hs₂.1
  let η : ℝ → ℝ := fun r ↦ 1 - Real.smoothTransition ((r - s₁) / (s₂ - s₁))
  have hη_cd : ContDiff ℝ ∞ η :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hη_one : ∀ r ≤ s₁, η r = 1 := fun r hr ↦ by
    simp [η, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_pos.mpr hs₁₂).le)]
  have hη_zero : ∀ r, s₂ ≤ r → η r = 0 := fun r hr ↦ by
    have hge : 1 ≤ (r - s₁) / (s₂ - s₁) := (one_le_div (sub_pos.mpr hs₁₂)).mpr (sub_le_sub_right hr s₁)
    simp [η, Real.smoothTransition.one_of_one_le hge]
  let η_P2 : P2 → ℝ := fun x ↦ t * η ‖x‖
  have hηP2_cd : ContDiffOn ℝ ∞ η_P2 (annulusOpen (ε / 2) (2 * r₀) : Set P2) := fun x hx ↦
    (contDiffAt_const.mul (hη_cd.contDiffAt.comp x
      (contDiffAt_norm ℝ (norm_pos_iff.mp ((half_pos hε).trans (mem_annulusOpen.mp hx).1))))).contDiffWithinAt
  have hcl_V : closure (Ω : Set P2) ⊆ (annulusOpen (ε / 2) (2 * r₀) : Set P2) := fun x hx ↦ by
    have h1 := closure_annulusOpen_subset hε.le hx
    have hle : ‖x‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using h1.1
    have hge : ε ≤ ‖x‖ := by
      have := h1.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; exact this
    exact mem_annulusOpen.mpr ⟨by linarith, by linarith⟩
  let w_η : W1p volume Ω 2 := w1pOfContDiffOn hΩ_bdd (annulusOpen (ε / 2) (2 * r₀)).isOpen hcl_V
    (hηP2_cd.of_le (by simp))
  -- `u_min - w_η ∈ H¹₀(Ω)` since near `|x| = ε` both equal `t`, and near `|x| = r₀` both equal `g` (→ 0).
  classical
  let g_diff : P2 → ℝ := fun x ↦
    if x ∈ (Ω : Set P2) then (g x - max (g x - t) 0) - t * η ‖x‖ else 0
  have hdiff_mem : u_min - w_η ∈ w1p0Submodule volume Ω 2 := by
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hΩ_bdd (g := g_diff) ?_ ?_ ?_
    · intro x hx
      by_cases hxΩ : x ∈ (Ω : Set P2)
      · have hcont_in : ContinuousAt (fun y ↦ (g y - max (g y - t) 0) - t * η ‖y‖) x :=
          ((hg_smooth.continuousOn.continuousAt (Ω.isOpen.mem_nhds hxΩ)).sub
            (((hg_smooth.continuousOn.continuousAt (Ω.isOpen.mem_nhds hxΩ)).sub continuousAt_const).max
              continuousAt_const)).sub
            (continuousAt_const.mul (hη_cd.continuous.comp continuous_norm).continuousAt)
        exact (hcont_in.congr (Filter.eventually_of_mem (Ω.isOpen.mem_nhds hxΩ) fun y hy ↦
          (ite_eq_left hy).symm)).continuousWithinAt
      · have hxfr : x ∈ frontier (Ω : Set P2) := ⟨hx, fun hi ↦ hxΩ (interior_subset hi)⟩
        rcases frontier_annulusOpen_subset hε.le hxfr with h1 | h2
        · have hn : ‖x‖ = ε := by simpa [Metric.mem_sphere, dist_zero_right] using h1
          have hnhds : {y : P2 | ‖y‖ < s₁} ∈ 𝓝 x :=
            isOpen_lt continuous_norm continuous_const |>.mem_nhds (by change ‖x‖ < s₁; linarith [hs₁.1])
          refine ContinuousAt.continuousWithinAt ?_
          exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem hnhds fun y hy ↦ by
            dsimp only [g_diff]
            split_ifs with hyΩ
            · have hgy : t < g y := hhi y hyΩ hy.le
              have hηy : η ‖y‖ = 1 := hη_one ‖y‖ hy.le
              symm; rw [hηy, max_eq_left (by linarith)]; ring
            · rfl)
        · have hn : ‖x‖ = r₀ := by simpa [Metric.mem_sphere, dist_zero_right] using h2
          have hnhds : {y : P2 | s₂ < ‖y‖} ∈ 𝓝 x :=
            isOpen_lt continuous_const continuous_norm |>.mem_nhds (by change s₂ < ‖x‖; linarith [hs₂.2])
          have hlim_g : Tendsto g_diff (𝓝[closure (Ω : Set P2)] x) (𝓝 0) := by
            refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
            have hgδ := (Metric.tendsto_nhds.mp (hzero_out x h2)) δ hδ
            rw [eventually_nhdsWithin_iff] at hgδ ⊢
            filter_upwards [hnhds, hgδ] with y hy_s hgy _
            dsimp only [g_diff]
            split_ifs with hyΩ
            · have hlt : g y < t := hlo y hyΩ hy_s.le
              have hηy : η ‖y‖ = 0 := hη_zero ‖y‖ hy_s.le
              rw [hηy, max_eq_right (by linarith)]
              simpa [Real.dist_eq] using hgy hyΩ
            · simpa [Real.dist_eq] using hδ
          have hgx0 : g_diff x = 0 := ite_eq_right hxΩ
          rw [ContinuousWithinAt, hgx0]; exact hlim_g
    · intro x hx
      exact ite_eq_right fun h ↦ hx.2 (Ω.isOpen.interior_eq.symm ▸ h)
    · filter_upwards [W1p.value_sub_ae u_min w_η,
        W1p.value_sub_ae w (W1p.posPartAbove (by norm_num) ht_pos.le w),
        W1p.value_posPartAbove_ae (by norm_num) ht_pos.le w,
        w1pOfContDiffOn_value_ae hΩ_bdd (annulusOpen (ε / 2) (2 * r₀)).isOpen hcl_V
          (hηP2_cd.of_le (by simp)),
        hwg, ae_restrict_mem Ω.isOpen.measurableSet] with x hsb1 hsb2 hp hηv hgx hxΩ
      rw [hsb1, Pi.sub_apply, hsb2, Pi.sub_apply, hp, hηv, hgx]
      simp only [g_diff, η_P2, ite_eq_left hxΩ]
  have hE_eq : energyFormH1 a 0 0 w u_min = energyFormH1 a 0 0 w w_η := by
    have hlin : energyFormH1 a 0 0 w (u_min - w_η) =
        energyFormH1 a 0 0 w u_min - energyFormH1 a 0 0 w w_η := by
      have h1 := map_sub (energyFormH1L hcoeff w) u_min w_η
      rw [energyFormH1L_apply, energyFormH1L_apply, energyFormH1L_apply] at h1
      exact h1
    linarith [hw_zero ⟨u_min - w_η, hdiff_mem⟩]
  rw [hE_eq, energyFormH1_zero_zero_eq_setIntegral]
  have hcongr : ∫ x in (Ω : Set P2), matrixBilinearForm (a x) (W1p.gradient w_η x) (W1p.gradient w x) =
      ∫ x in (Ω : Set P2), matrixBilinearForm (a x) (∇ η_P2 x) (∇ g x) := by
    refine integral_congr_ae ?_
    filter_upwards [w1pOfContDiffOn_gradient_ae hΩ_bdd (annulusOpen (ε / 2) (2 * r₀)).isOpen hcl_V
      (hηP2_cd.of_le (by simp)), hwg_grad] with x h1 h2
    rw [h1, h2]
  rw [hcongr]
  have hfl := setIntegral_radial_mul_fluxAt (η := fun r ↦ t * η r) hε hεr
    (fun i j ↦ ((ha_smooth i j).of_le (by simp)).mono hΩ_sub)
    (hg_smooth.of_le (by simp)) hdiv
    ((contDiff_const.mul hη_cd).of_le (by simp)) hρ hs₁.1 hs₁₂ hs₂.2
    (fun r hr ↦ by rw [hη_one r hr, hη_one s₁ le_rfl])
    (fun r hr ↦ by rw [hη_zero r hr, hη_zero s₂ le_rfl])
  rw [hη_one s₁ le_rfl, hη_zero s₂ le_rfl, mul_one, mul_zero, sub_zero] at hfl
  exact hfl

/-- A closed annulus `closedBall 0 r₂ \ ball 0 r₁` (`0 < r₁ ≤ r₂`) is connected. -/
private lemma isConnected_closedAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    IsConnected (closedBall (0 : P2) r₂ \ ball (0 : P2) r₁) := by
  let S : Set (ℝ × ℝ) := Icc r₁ r₂ ×ˢ Icc 0 (2 * Real.pi)
  let φ : ℝ × ℝ → P2 := fun p ↦ p.1 • polarDir p.2
  have hS_conn : IsConnected S :=
    (isConnected_Icc hr₁₂).prod (isConnected_Icc (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  have hφ_cont : Continuous φ :=
    continuous_fst.smul (by
      have hc : Continuous (fun p : ℝ × ℝ ↦ (Real.cos p.2) • p2E0 + (Real.sin p.2) • p2E1) :=
        ((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
          ((Real.continuous_sin.comp continuous_snd).smul continuous_const)
      exact hc)
  have heq : φ '' S = closedBall (0 : P2) r₂ \ ball (0 : P2) r₁ := by
    ext x
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩
      have hn : ‖r • polarDir θ‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (hr₁.le.trans hr1)]
        have hp : ‖polarDir θ‖ ^ 2 = 1 := by
          rw [p2_norm_sq_eq]; simp [polarDir, Real.cos_sq_add_sin_sq]
        have hp1 : ‖polarDir θ‖ = 1 := by
          nlinarith [norm_nonneg (polarDir θ)]
        rw [hp1, mul_one]
      refine ⟨?_, ?_⟩
      · simpa only [Metric.mem_closedBall, dist_zero_right, show ‖φ (r, θ)‖ = r from hn] using hr2
      · simp only [Metric.mem_ball, dist_zero_right, not_lt, show ‖φ (r, θ)‖ = r from hn]; exact hr1
    · intro ⟨h1, h2⟩
      have hle : ‖x‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using h1
      have hge : r₁ ≤ ‖x‖ := by
        simp only [Metric.mem_ball, dist_zero_right, not_lt] at h2; exact h2
      let z : ℂ := p2ToComplex x
      have hz_ne : z ≠ 0 := by
        intro h0
        have : ‖x‖ = 0 := by
          have h1' : ‖z‖ = 0 := by rw [h0, norm_zero]
          rwa [p2ToComplex.norm_map] at h1'
        linarith
      let θ₀ : ℝ := Complex.arg z
      let θ : ℝ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
      have hθ_mem : θ ∈ Icc 0 (2 * Real.pi) := by
        dsimp only [θ]
        split_ifs with h
        · exact ⟨h, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
        · exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
      refine ⟨⟨‖x‖, θ⟩, ⟨⟨hge, hle⟩, hθ_mem⟩, ?_⟩
      have hcos : Real.cos θ = Real.cos θ₀ := by
        dsimp only [θ]; split_ifs with h
        · rfl
        · rw [Real.cos_add_two_pi]
      have hsin : Real.sin θ = Real.sin θ₀ := by
        dsimp only [θ]; split_ifs with h
        · rfl
        · rw [Real.sin_add_two_pi]
      have hz_norm : ‖z‖ = ‖x‖ := p2ToComplex.norm_map x
      have hre : z.re = ‖x‖ * Real.cos θ := by rw [hcos, ← hz_norm, Complex.norm_mul_cos_arg]
      have him : z.im = ‖x‖ * Real.sin θ := by rw [hsin, ← hz_norm, Complex.norm_mul_sin_arg]
      ext i; fin_cases i
      · simp [φ, polarDir, p2E0, p2E1]; simpa [z, p2ToComplex] using hre.symm
      · simp [φ, polarDir, p2E0, p2E1]; simpa [z, p2ToComplex] using him.symm
  rw [← heq]
  exact hS_conn.image φ hφ_cont.continuousOn

/-- Any `C¹` matrix field `a` on an open set `V ⊇ closedBall p R'` induces a `1/2`-Hölder
continuous `matrixBilinearForm ∘ a` on `closedBall p R'`. -/
private lemma exists_holderOnWith_matrixBilinearForm_closedBall
    {V : Set P2} {a : P2 → Matrix (Fin 2) (Fin 2) ℝ}
    (ha_c1 : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) V)
    {p : P2} {R' : ℝ} (_hR' : 0 < R') (hsub : closedBall p R' ⊆ V)
    (hV_open : IsOpen V) :
    ∃ Ka : ℝ≥0, HolderOnWith Ka ⟨1 / 2, by norm_num⟩ (fun x ↦ matrixBilinearForm (a x)) (closedBall p R') := by
  -- Bound `‖fderiv (a · i j)‖` on the compact ball `closedBall p R'`.
  have hlip_ex : ∀ i j : Fin 2, ∃ L : ℝ≥0,
      LipschitzOnWith L (fun x ↦ a x i j) (closedBall p R') := by
    intro i j
    have hfd_c : ContinuousOn (fderiv ℝ (fun x ↦ a x i j)) (closedBall p R') :=
      ((ha_c1 i j).continuousOn_fderiv_of_isOpen hV_open (by simp)).mono hsub
    obtain ⟨M, hM⟩ := (isCompact_closedBall p R').exists_bound_of_continuousOn hfd_c
    refine ⟨M.toNNReal, (convex_closedBall p R').lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ ((ha_c1 i j).contDiffAt (hV_open.mem_nhds (hsub hx))).differentiableAt (by simp))
      (fun x hx ↦ ?_)⟩
    have := hM x hx
    exact_mod_cast this.trans (Real.le_coe_toNNReal M)
  choose L hL using hlip_ex
  let Lsum : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, (L i j : ℝ)
  have hLsum_nn : 0 ≤ Lsum := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  let Ka : ℝ≥0 := (Lsum * Real.sqrt (2 * R')).toNNReal
  refine ⟨Ka, fun x hx y hy ↦ ?_⟩
  have hnorm_le : ‖matrixBilinearForm (a x) - matrixBilinearForm (a y)‖ ≤ Lsum * dist x y := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hLsum_nn dist_nonneg) fun ξ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hLsum_nn dist_nonneg) (norm_nonneg ξ)) fun η ↦ ?_
    have hdiff : ((matrixBilinearForm (a x) - matrixBilinearForm (a y)) ξ) η =
        ∑ i : Fin 2, ∑ j : Fin 2, (a x i j - a y i j) * ξ i * η j := by
      simp only [sub_apply, matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [Real.norm_eq_abs, hdiff]
    calc |∑ i : Fin 2, ∑ j : Fin 2, (a x i j - a y i j) * ξ i * η j|
        ≤ ∑ i : Fin 2, ∑ j : Fin 2, |(a x i j - a y i j) * ξ i * η j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, (L i j : ℝ) * dist x y * ‖ξ‖ * ‖η‖ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          have h1 : |a x i j - a y i j| ≤ (L i j : ℝ) * dist x y := by
            simpa [Real.dist_eq] using (hL i j).dist_le_mul x hx y hy
          have h2 : |ξ i| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
          have h3 : |η j| ≤ ‖η‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η j
          gcongr
      _ = Lsum * dist x y * ‖ξ‖ * ‖η‖ := by
          simp only [Lsum, Finset.sum_mul]
  have hdist_le : dist x y ≤ 2 * R' := by
    calc dist x y ≤ dist x p + dist p y := dist_triangle x p y
      _ = dist x p + dist y p := by rw [dist_comm p y]
      _ ≤ R' + R' := add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy)
      _ = 2 * R' := by ring
  have hsqrt_le : dist x y ≤ Real.sqrt (2 * R') * Real.sqrt (dist x y) := by
    have h1 : Real.sqrt (dist x y) ≤ Real.sqrt (2 * R') := Real.sqrt_le_sqrt hdist_le
    calc dist x y = Real.sqrt (dist x y) * Real.sqrt (dist x y) := (Real.mul_self_sqrt dist_nonneg).symm
      _ ≤ Real.sqrt (2 * R') * Real.sqrt (dist x y) := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have hfinal : dist (matrixBilinearForm (a x)) (matrixBilinearForm (a y)) ≤
      (Ka : ℝ) * dist x y ^ ((1 / 2 : ℝ)) := by
    rw [dist_eq_norm (matrixBilinearForm (a x)), ← Real.sqrt_eq_rpow]
    refine hnorm_le.trans ?_
    calc Lsum * dist x y
        ≤ Lsum * (Real.sqrt (2 * R') * Real.sqrt (dist x y)) := mul_le_mul_of_nonneg_left hsqrt_le hLsum_nn
      _ = (Lsum * Real.sqrt (2 * R')) * Real.sqrt (dist x y) := by ring
      _ ≤ (Ka : ℝ) * Real.sqrt (dist x y) :=
          mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (Real.sqrt_nonneg _)
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (matrixBilinearForm (a x)) (matrixBilinearForm (a y)))
      ≤ ENNReal.ofReal ((Ka : ℝ) * dist x y ^ ((1 / 2 : ℝ))) := ENNReal.ofReal_le_ofReal hfinal
    _ = (Ka : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ ((1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg Ka), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]

/-- For an `L²` function on a set `s`, `‖f‖² = ∫_s ‖f x‖²`. -/
private lemma lp_norm_sq_eq_setIntegral_norm_sq {E : Type*} [NormedAddCommGroup E]
    {s : Set P2} (f : Lp E 2 (volume.restrict s)) :
    ‖f‖ ^ 2 = ∫ x in s, ‖f x‖ ^ 2 := by
  have hlp := (Lp.memLp f).norm.integrable_sq
  have hlint : ∫⁻ x in s, ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x in s, ‖f x‖ ^ 2) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((Lp.aestronglyMeasurable f).norm.pow 2)]
    have heq : ∫⁻ x in s, ENNReal.ofReal (‖f x‖ ^ 2) = ∫⁻ x in s, ‖f x‖ₑ ^ (2 : ℝ) :=
      lintegral_congr fun x ↦ by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]; norm_num
    rw [heq, ENNReal.ofReal_toReal (by
      rw [← heq]
      simpa [Real.eNorm_eq_ofReal (sq_nonneg _)] using hlp.hasFiniteIntegral.ne_top)]
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f), show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, hlint,
    ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

set_option maxHeartbeats 600000 in
/-- Interior `C¹` compactness for uniformly bounded `a`-harmonic functions on an annulus.
Combines Caccioppoli's inequality, divergence-form Schauder estimates on a finite ball cover,
and Arzelà–Ascoli. -/
private lemma exists_annulus_C1_subseq
    {r₁' r₁ r₂ r₂' : ℝ} (hr₁' : 0 < r₁') (h₁ : r₁' < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ < r₂')
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (annulusOpen r₁' r₂' : Set P2) a lam Lam)
    (ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) (annulusOpen r₁' r₂' : Set P2))
    {M : ℝ} (_hM_nn : 0 ≤ M)
    {u : ℕ → W1p volume (annulusOpen r₁' r₂') 2}
    {v : ℕ → P2 → ℝ}
    (hv_smooth : ∀ n, ContDiffOn ℝ ∞ (v n) (annulusOpen r₁' r₂' : Set P2))
    (huv : ∀ n, (W1p.value (u n) : P2 → ℝ) =ᵐ[volume.restrict (annulusOpen r₁' r₂' : Set P2)] v n)
    (huv_grad : ∀ n, (W1p.gradient (u n) : P2 → P2) =ᵐ[volume.restrict (annulusOpen r₁' r₂' : Set P2)] ∇ (v n))
    (hu_harm : ∀ n (φ : W1p0 volume (annulusOpen r₁' r₂') 2),
      energyFormH1 a 0 0 (u n) (φ : W1p volume (annulusOpen r₁' r₂') 2) = 0)
    (hv_bd : ∀ n, ∀ x ∈ (annulusOpen r₁' r₂' : Set P2), 0 ≤ v n x ∧ v n x ≤ M) :
    let K : Set P2 := closedBall (0 : P2) r₂ \ ball (0 : P2) r₁
    ∃ (σ : ℕ → ℕ) (v₀ : P2 → ℝ) (G₀ : P2 → P2),
      StrictMono σ ∧
      ContinuousOn v₀ K ∧ ContinuousOn G₀ K ∧
      TendstoUniformlyOn (fun n ↦ v (σ n)) v₀ atTop K ∧
      TendstoUniformlyOn (fun n ↦ ∇ (v (σ n))) G₀ atTop K := by
  intro K
  let Ω : TopologicalSpace.Opens P2 := annulusOpen r₁' r₂'
  let s₁ : ℝ := (r₁' + r₁) / 2
  let s₂ : ℝ := (r₂ + r₂') / 2
  have hs₁_gt : r₁' < s₁ := by dsimp only [s₁]; linarith
  have hs₁_lt : s₁ < r₁ := by dsimp only [s₁]; linarith
  have hs₂_gt : r₂ < s₂ := by dsimp only [s₂]; linarith
  have hs₂_lt : s₂ < r₂' := by dsimp only [s₂]; linarith
  let Ω_mid : TopologicalSpace.Opens P2 := annulusOpen s₁ s₂
  have hΩ_mid_le : Ω_mid ≤ Ω := fun x hx ↦
    mem_annulusOpen.mpr ⟨hs₁_gt.trans (mem_annulusOpen.mp hx).1, (mem_annulusOpen.mp hx).2.trans hs₂_lt⟩
  have ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set P2)) := by
    have hcont : ContinuousOn (fun x i j ↦ a x i j) (Ω : Set P2) :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (ha_smooth i j).continuousOn
    exact hcont.aestronglyMeasurable Ω.isOpen.measurableSet
  -- Step 1: Caccioppoli gives a uniform `L²` bound on `∇ (v n)` over `Ω_mid`.
  let t₁ : ℝ := (r₁' + s₁) / 2
  let t₂ : ℝ := (s₂ + r₂') / 2
  have ht₁_gt : r₁' < t₁ := by dsimp only [t₁]; linarith
  have ht₁_lt : t₁ < s₁ := by dsimp only [t₁]; linarith
  have ht₂_gt : s₂ < t₂ := by dsimp only [t₂]; linarith
  have ht₂_lt : t₂ < r₂' := by dsimp only [t₂]; linarith
  let ψ_rad : ℝ → ℝ := fun r ↦
    Real.smoothTransition ((r - t₁) / (s₁ - t₁)) * (1 - Real.smoothTransition ((r - s₂) / (t₂ - s₂)))
  let ψ : P2 → ℝ := fun x ↦ ψ_rad ‖x‖
  have hψ_rad_cd : ContDiff ℝ ∞ ψ_rad :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hψ_zero_in : ∀ r ≤ t₁, ψ_rad r = 0 := fun r hr ↦ by
    simp [ψ_rad, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_pos.mpr ht₁_lt).le)]
  have hψ_zero_out : ∀ r, t₂ ≤ r → ψ_rad r = 0 := fun r hr ↦ by
    have hge : 1 ≤ (r - s₂) / (t₂ - s₂) := (one_le_div (sub_pos.mpr ht₂_gt)).mpr (by linarith)
    simp [ψ_rad, Real.smoothTransition.one_of_one_le hge]
  have hψ_one : ∀ r, s₁ ≤ r → r ≤ s₂ → ψ_rad r = 1 := fun r hr1 hr2 ↦ by
    have hge : 1 ≤ (r - t₁) / (s₁ - t₁) := (one_le_div (sub_pos.mpr ht₁_lt)).mpr (by linarith)
    have hle : (r - s₂) / (t₂ - s₂) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr2) (sub_pos.mpr ht₂_gt).le
    simp [ψ_rad, Real.smoothTransition.one_of_one_le hge, Real.smoothTransition.zero_of_nonpos hle]
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases h0 : x = 0
    · rw [h0]
      have hnhds : ball (0 : P2) t₁ ∈ 𝓝 (0 : P2) := isOpen_ball.mem_nhds (mem_ball_self (hr₁'.trans ht₁_gt))
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun y hy ↦ by
          have : ‖y‖ < t₁ := by simpa [Metric.mem_ball, dist_zero_right] using hy
          exact hψ_zero_in ‖y‖ this.le)
    · exact hψ_rad_cd.contDiffAt.comp x (contDiffAt_norm ℝ h0)
  have hψ_tsupp : tsupport ψ ⊆ closedBall (0 : P2) t₂ \ ball (0 : P2) t₁ := by
    refine closure_minimal ?_ (isClosed_closedBall.sdiff isOpen_ball)
    intro x hx
    rw [Function.mem_support] at hx
    refine ⟨?_, ?_⟩
    · by_contra hgt; simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hgt
      exact hx (hψ_zero_out ‖x‖ hgt.le)
    · intro hlt; simp only [Metric.mem_ball, dist_zero_right] at hlt
      exact hx (hψ_zero_in ‖x‖ hlt.le)
  have hψ_tsupp_Ω : tsupport ψ ⊆ (Ω : Set P2) := fun x hx ↦ by
    have ⟨h1, h2⟩ := hψ_tsupp hx
    have hle : ‖x‖ ≤ t₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using h1
    have hge : t₁ ≤ ‖x‖ := by simp only [Metric.mem_ball, dist_zero_right, not_lt] at h2; exact h2
    exact mem_annulusOpen.mpr ⟨ht₁_gt.trans_le hge, hle.trans_lt ht₂_lt⟩
  have hψ_cpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P2) t₂)
      (subset_closure.trans (hψ_tsupp.trans sdiff_subset))
  let C_grad_sq : ℝ :=
    (2 * Lam / lam) ^ 2 * ∫ x in (Ω : Set P2), ‖∇ ψ x‖ ^ 2 * M ^ 2
  have hC_grad_nn : 0 ≤ C_grad_sq :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  let B_grad : ℝ := Real.sqrt C_grad_sq
  have hgrad_L2 : ∀ n, ‖W1p.gradient (W1p.restrictL hΩ_mid_le (u n))‖ ≤ B_grad := by
    intro n
    have hcacc := hell.setIntegral_sq_mul_norm_gradient_sq_le ha_meas (f := 0) (u := u n)
      (fun φ ↦ by
        rw [hu_harm n φ]; symm
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set P2))] with x hx
        rw [hx, Pi.zero_apply, zero_mul]) hψ_cd hψ_cpt hψ_tsupp_Ω
    have hψ_grad_int : IntegrableOn (fun x ↦ ‖∇ ψ x‖ ^ 2 * M ^ 2) (Ω : Set P2) volume := by
      have hfd := hψ_cd.continuous_fderiv (by simp)
      have hgg : Continuous (∇ ψ) :=
        Continuous.congr (f := fun y ↦ (fderiv ℝ ψ y p2E0) • p2E0 + (fderiv ℝ ψ y p2E1) • p2E1)
          ((((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp hfd).smul continuous_const).add
            (((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp hfd).smul continuous_const))
          fun y ↦ by rw [← p2_gradient_apply_0 ψ y, ← p2_gradient_apply_1 ψ y, ← p2_eq_lin_comb]
      exact ((hgg.norm.pow 2).mul continuous_const).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r₂') |>.mono_set (fun x hx ↦ ball_subset_closedBall (by
          simpa [Metric.mem_ball, dist_zero_right] using (mem_annulusOpen.mp hx).2))
    have h_rhs : ∫ x in (Ω : Set P2), ‖∇ ψ x‖ ^ 2 * W1p.value (u n) x ^ 2 ≤
        ∫ x in (Ω : Set P2), ‖∇ ψ x‖ ^ 2 * M ^ 2 := by
      refine integral_mono_ae ?_ hψ_grad_int ?_
      · exact hψ_grad_int.mono' (by
          have hfd := hψ_cd.continuous_fderiv (by simp)
          have hgg : Continuous (∇ ψ) :=
            Continuous.congr (f := fun y ↦ (fderiv ℝ ψ y p2E0) • p2E0 + (fderiv ℝ ψ y p2E1) • p2E1)
              ((((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp hfd).smul continuous_const).add
                (((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp hfd).smul continuous_const))
              fun y ↦ by rw [← p2_gradient_apply_0 ψ y, ← p2_gradient_apply_1 ψ y, ← p2_eq_lin_comb]
          exact ((hgg.norm.pow 2).aestronglyMeasurable).mul
            ((Lp.aestronglyMeasurable (W1p.value (u n))).pow 2)) (by
          filter_upwards [huv n, ae_restrict_mem Ω.isOpen.measurableSet] with x hxv hx
          have hvb := hv_bd n x hx
          rw [hxv, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hvb.1 hvb.2 2) (sq_nonneg _))
      · filter_upwards [huv n, ae_restrict_mem Ω.isOpen.measurableSet] with x hxv hx
        have hvb := hv_bd n x hx
        rw [hxv]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hvb.1 hvb.2 2) (sq_nonneg _)
    have h_lhs : ∫ x in (Ω_mid : Set P2), ‖W1p.gradient (u n) x‖ ^ 2 ≤
        ∫ x in (Ω : Set P2), ψ x ^ 2 * ‖W1p.gradient (u n) x‖ ^ 2 := by
      have hψ_b : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x ↦ by
        dsimp only [ψ, ψ_rad]
        have ha0 := Real.smoothTransition.nonneg ((‖x‖ - t₁) / (s₁ - t₁))
        have ha1 := Real.smoothTransition.le_one ((‖x‖ - t₁) / (s₁ - t₁))
        have hb0 := Real.smoothTransition.nonneg ((‖x‖ - s₂) / (t₂ - s₂))
        have hb1 := Real.smoothTransition.le_one ((‖x‖ - s₂) / (t₂ - s₂))
        exact ⟨mul_nonneg ha0 (by linarith), by nlinarith⟩
      have hint_Ω : IntegrableOn (fun x ↦ ψ x ^ 2 * ‖W1p.gradient (u n) x‖ ^ 2) (Ω : Set P2) volume :=
        ((Lp.memLp (W1p.gradient (u n))).norm.integrable_sq).mono'
          (((hψ_cd.continuous.pow 2).aestronglyMeasurable).mul
            ((Lp.aestronglyMeasurable (W1p.gradient (u n))).norm.pow 2))
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
            have h1 : ψ x ^ 2 ≤ 1 := by nlinarith [(hψ_b x).1, (hψ_b x).2]
            simpa using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖W1p.gradient (u n) x‖))
      calc ∫ x in (Ω_mid : Set P2), ‖W1p.gradient (u n) x‖ ^ 2
          = ∫ x in (Ω_mid : Set P2), ψ x ^ 2 * ‖W1p.gradient (u n) x‖ ^ 2 := by
            refine integral_congr_ae (ae_restrict_of_forall_mem Ω_mid.isOpen.measurableSet fun x hx ↦ ?_)
            have h1 := mem_annulusOpen.mp hx
            change ‖W1p.gradient (u n) x‖ ^ 2 = ψ_rad ‖x‖ ^ 2 * ‖W1p.gradient (u n) x‖ ^ 2
            rw [hψ_one ‖x‖ h1.1.le h1.2.le, one_pow, one_mul]
        _ ≤ ∫ x in (Ω : Set P2), ψ x ^ 2 * ‖W1p.gradient (u n) x‖ ^ 2 :=
            setIntegral_mono_set hint_Ω
              (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (Eventually.of_forall hΩ_mid_le)
    have hsq_le : ∫ x in (Ω_mid : Set P2), ‖W1p.gradient (u n) x‖ ^ 2 ≤ C_grad_sq := by
      have hzero_t : ∫ x in (Ω : Set P2), ψ x ^ 2 * (0 : Lp ℝ 2 (volume.restrict (Ω : Set P2))) x *
          W1p.value (u n) x = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set P2))] with x hx
        rw [hx, Pi.zero_apply, mul_zero, zero_mul]
      rw [hzero_t, mul_zero, add_zero] at hcacc
      exact h_lhs.trans (hcacc.trans (mul_le_mul_of_nonneg_left h_rhs (sq_nonneg _)))
    have hnorm_sq : ‖W1p.gradient (W1p.restrictL hΩ_mid_le (u n))‖ ^ 2 =
        ∫ x in (Ω_mid : Set P2), ‖W1p.gradient (u n) x‖ ^ 2 := by
      rw [lp_norm_sq_eq_setIntegral_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_restrictL_ae hΩ_mid_le (u n)] with x hx; rw [hx]
    rw [show B_grad = Real.sqrt C_grad_sq from rfl, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hnorm_sq.le.trans hsq_le)
  -- Step 2: Divergence-form Schauder gives uniform `1/2`-Hölder bound on `∇ (v n)` over `K`.
  let R_gap : ℝ := min (r₁ - s₁) (s₂ - r₂) / 4
  have hR_pos : 0 < R_gap := by
    have : 0 < min (r₁ - s₁) (s₂ - r₂) := lt_min (by linarith) (by linarith)
    positivity
  have hR_sub : ∀ p ∈ K, closedBall p (3 * R_gap) ⊆ (Ω_mid : Set P2) := fun p hp y hy ↦ by
    have hp_le : ‖p‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
    have hp_ge : r₁ ≤ ‖p‖ := by
      have h2 := hp.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at h2; exact h2
    have hdy : ‖y - p‖ ≤ 3 * R_gap := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have h1 : R_gap ≤ (r₁ - s₁) / 4 := by
      dsimp only [R_gap]; linarith [min_le_left (r₁ - s₁) (s₂ - r₂)]
    have h2 : R_gap ≤ (s₂ - r₂) / 4 := by
      dsimp only [R_gap]; linarith [min_le_right (r₁ - s₁) (s₂ - r₂)]
    have hup : ‖y‖ ≤ ‖p‖ + ‖y - p‖ := by simpa using norm_add_le p (y - p)
    have hlo : ‖p‖ ≤ ‖y‖ + ‖y - p‖ := by
      have := norm_add_le y (p - y); rw [add_sub_cancel, norm_sub_rev] at this; exact this
    exact mem_annulusOpen.mpr ⟨by linarith, by linarith⟩
  have hK_cpt : IsCompact K := isCompact_closedBall (0 : P2) r₂ |>.diff isOpen_ball
  obtain ⟨S_fin, hS_cov⟩ := hK_cpt.elim_finite_subcover
    (fun p : K ↦ ball p.val R_gap) (fun _ ↦ isOpen_ball)
    (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self hR_pos⟩)
  -- On each ball `closedBall p.val R_gap`, get a uniform `1/2`-Hölder constant for `∇ (v n)`.
  have hhold_ball : ∀ p ∈ S_fin, ∃ Kp : ℝ≥0, ∀ n,
      HolderOnWith Kp ⟨1 / 2, by norm_num⟩ (∇ (v n)) (closedBall p.val R_gap) := by
    intro p _
    have hcb3 : closedBall p.val (3 * R_gap) ⊆ (Ω_mid : Set P2) := hR_sub p.val p.property
    obtain ⟨Ka, hKa⟩ := exists_holderOnWith_matrixBilinearForm_closedBall
      (fun i j ↦ ((ha_smooth i j).of_le (by simp)).mono hΩ_mid_le) (by linarith)
      hcb3 Ω_mid.isOpen
    have hthick : thickening R_gap (closedBall p.val R_gap) ⊆ closedBall p.val (3 * R_gap) := by
      intro y hy
      rw [mem_thickening_iff] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      rw [Metric.mem_closedBall] at hz ⊢
      calc dist y p.val ≤ dist y z + dist z p.val := dist_triangle y z p.val
        _ ≤ R_gap + R_gap := add_le_add hzy.le hz
        _ ≤ 3 * R_gap := by linarith
    obtain ⟨Cs, hCs_nn, hsch⟩ :=
      exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
        (n := 1) (α := ⟨1 / 2, by norm_num⟩)
        (show (0 : ℝ≥0) < ⟨1 / 2, by norm_num⟩ by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2))
        (show (⟨1 / 2, by norm_num⟩ : ℝ≥0) < 1 by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1))
        (lam := lam) (Lam := Lam) (M := (Ka : ℝ) * R_gap ^ ((1 / 2 : ℝ)))
    let Kp : ℝ≥0 := (Cs * (0 + R_gap ^ (-(((1 : ℝ) + 1) / 2 + 1 / 2)) * B_grad)).toNNReal
    refine ⟨Kp, fun n ↦ ?_⟩
    have hu_mid_harm : ∀ φ : TestFunction Ω_mid ℝ ⊤,
        energyFormH1 a 0 0 (W1p.restrictL hΩ_mid_le (u n)) (W1p.ofTestFunctionₗ volume Ω_mid 2 φ) =
        ∫ x in (Ω_mid : Set P2), ⟪(0 : P2 → P2) x, ∇ (φ : P2 → ℝ) x⟫_ℝ := fun φ ↦ by
      have h := energyFormH1_restrictL_eq_setIntegral hΩ_mid_le (f := 0)
        (fun w ↦ by rw [hu_harm n w]; simp)
        ⟨W1p.ofTestFunctionₗ volume Ω_mid 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
      rw [h]; simp
    have hH := hsch (KG := 0)
      (hell.mono_set (fun x hx ↦ hΩ_mid_le (hcb3 (closedBall_subset_closedBall (by linarith) hx))))
      (hKa.mono hthick)
      (fun x _ y _ ↦ by simp)
      le_rfl hu_mid_harm hR_pos (hthick.trans hcb3)
    have hmono : (Cs * ((0 : ℝ≥0) + R_gap ^ (-(((1 : ℝ) + 1) / 2 + (1 / 2 : ℝ))) *
        ‖W1p.gradient (W1p.restrictL hΩ_mid_le (u n))‖)).toNNReal ≤ Kp := by
      refine Real.toNNReal_le_toNNReal ?_
      have hgrad := hgrad_L2 n
      have hpow_nn : 0 ≤ R_gap ^ (-(((1 : ℝ) + 1) / 2 + (1 / 2 : ℝ))) := Real.rpow_nonneg hR_pos.le _
      simp only [NNReal.coe_zero, zero_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad hpow_nn) hCs_nn
    have hpr_eq : ∀ x ∈ closedBall p.val R_gap,
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.gradient (W1p.restrictL hΩ_mid_le (u n)) : P2 → P2) x = ∇ (v n) x := by
      intro x hx
      have hmem : x ∈ (Ω_mid : Set P2) := hcb3 (closedBall_subset_closedBall (by linarith) hx)
      have hae : (W1p.gradient (W1p.restrictL hΩ_mid_le (u n)) : P2 → P2) =ᵐ[volume.restrict (Ω_mid : Set P2)] ∇ (v n) :=
        (W1p.gradient_restrictL_ae hΩ_mid_le (u n)).trans (ae_restrict_of_ae_restrict_of_subset hΩ_mid_le (huv_grad n))
      have hgg : ContinuousOn (∇ (v n)) (Ω_mid : Set P2) := by
        have hfd := ((hv_smooth n).mono hΩ_mid_le).continuousOn_fderiv_of_isOpen Ω_mid.isOpen (by simp)
        refine ContinuousOn.congr (f := fun y ↦ (fderiv ℝ (v n) y p2E0) • p2E0 + (fderiv ℝ (v n) y p2E1) • p2E1)
          ((((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd).smul continuousOn_const).add
            (((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd).smul continuousOn_const))
          fun y _ ↦ by dsimp only; rw [← p2_gradient_apply_0 (v n) y, ← p2_gradient_apply_1 (v n) y, ← p2_eq_lin_comb]
      have h1 : TauCeti.MeasureTheory.preciseRepresentative volume (W1p.gradient (W1p.restrictL hΩ_mid_le (u n)) : P2 → P2) x =
          TauCeti.MeasureTheory.preciseRepresentative volume (∇ (v n)) x :=
        TauCeti.MeasureTheory.preciseRepresentative_congr_ae_nhds (Ω_mid.isOpen.mem_nhds hmem) hae
      have h2 := TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn Ω_mid.isOpen
        (hgg.locallyIntegrableOn (μ := volume) Ω_mid.isOpen.measurableSet) EventuallyEq.rfl hgg hmem
      exact h1.trans h2
    intro x hx y hy
    rw [← hpr_eq x hx, ← hpr_eq y hy]
    refine (hH x hx y hy).trans ?_
    refine mul_le_mul_left (ENNReal.coe_le_coe.mpr ?_) _
    have h1 := hmono
    refine le_trans (le_of_eq ?_) h1
    congr 1; congr 1; congr 1; congr 1; congr 1
    rw [Nat.cast_one]; rfl
  choose Kp hKp using hhold_ball
  -- Global `1/2`-Hölder & uniform norm bound for `∇ (v n)` on `K`.
  let K_glob : ℝ≥0 := S_fin.sup fun p ↦ if h : p ∈ S_fin then Kp p h else 0
  have hG_sup_ex : ∃ B_G : ℝ, 0 ≤ B_G ∧ ∀ n, ∀ z ∈ ⋃ p ∈ S_fin, ball p.val R_gap, ‖∇ (v n) z‖ ≤ B_G := by
    let B_loc : P2 → ℝ := fun p ↦
      Real.sqrt ((volume.real (ball p R_gap))⁻¹) * B_grad + (K_glob : ℝ) * (2 * R_gap) ^ ((1 / 2 : ℝ))
    have hS_ne : S_fin.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have hm : r₁ • p2E0 ∈ K := by
        have hn : ‖r₁ • p2E0‖ = r₁ := by rw [norm_smul, Real.norm_of_nonneg (hr₁'.le.trans h₁.le), p2_norm_e0, mul_one]
        exact ⟨by simp [Metric.mem_closedBall, dist_zero_right, hn, h₁₂.le],
               by simp [Metric.mem_ball, dist_zero_right, hn]⟩
      have := hS_cov hm; simp [he] at this
    let B_G : ℝ := max 0 (S_fin.sup' hS_ne fun p ↦ B_loc p.val)
    refine ⟨B_G, le_max_left _ _, fun n x hx ↦ ?_⟩
    obtain ⟨p, hpS, hxp⟩ := mem_iUnion₂.mp hx
    have hvol_pos : 0 < volume.real (ball p.val R_gap) :=
      ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume ⟨p.val, mem_ball_self hR_pos⟩)
        measure_ball_lt_top.ne
    have hB_sub_mid : ball p.val R_gap ⊆ (Ω_mid : Set P2) :=
      ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans (hR_sub p.val p.property))
    -- Pick a point `y ∈ ball p.val R_gap` where `‖∇ (v n) y‖² ≤ (vol B)⁻¹ * B_grad²`.
    have hy_ex : ∃ y ∈ ball p.val R_gap, ‖∇ (v n) y‖ ≤ Real.sqrt ((volume.real (ball p.val R_gap))⁻¹) * B_grad := by
      by_contra hno; push Not at hno
      have hpos : ∀ y ∈ ball p.val R_gap, (volume.real (ball p.val R_gap))⁻¹ * B_grad ^ 2 < ‖∇ (v n) y‖ ^ 2 := fun y hy ↦ by
        have h1 := hno y hy
        have h2 : (Real.sqrt ((volume.real (ball p.val R_gap))⁻¹) * B_grad) ^ 2 < ‖∇ (v n) y‖ ^ 2 := by
          nlinarith [mul_nonneg (Real.sqrt_nonneg (volume.real (ball p.val R_gap))⁻¹) (Real.sqrt_nonneg C_grad_sq)]
        rwa [mul_pow, Real.sq_sqrt (by positivity)] at h2
      have hmid_l2 : IntegrableOn (fun y ↦ ‖W1p.gradient (W1p.restrictL hΩ_mid_le (u n)) y‖ ^ 2)
          (Ω_mid : Set P2) volume :=
        (Lp.memLp (W1p.gradient (W1p.restrictL hΩ_mid_le (u n)))).norm.integrable_sq
      have hgg_int : IntegrableOn (fun y ↦ ‖∇ (v n) y‖ ^ 2) (ball p.val R_gap) volume :=
        (integrable_congr (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hB_sub_mid
            ((W1p.gradient_restrictL_ae hΩ_mid_le (u n)).trans (ae_restrict_of_ae_restrict_of_subset hΩ_mid_le (huv_grad n)))]
          with z hz; rw [hz])).mp (hmid_l2.mono_set hB_sub_mid)
      have hc_int : IntegrableOn (fun _y : P2 ↦ (volume.real (ball p.val R_gap))⁻¹ * B_grad ^ 2)
          (ball p.val R_gap) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have hdiff_pos : 0 < ∫ y in ball p.val R_gap,
          (‖∇ (v n) y‖ ^ 2 - (volume.real (ball p.val R_gap))⁻¹ * B_grad ^ 2) := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy ↦ sub_nonneg.mpr (hpos y hy).le)
          (hgg_int.sub hc_int)]
        have hsub_s : ball p.val R_gap ⊆ Function.support
            (fun y ↦ ‖∇ (v n) y‖ ^ 2 - (volume.real (ball p.val R_gap))⁻¹ * B_grad ^ 2) ∩
            ball p.val R_gap := fun y hy ↦
          ⟨ne_of_gt (sub_pos.mpr (hpos y hy)), hy⟩
        exact lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨p.val, mem_ball_self hR_pos⟩)
          (measure_mono hsub_s)
      have hlt : ∫ _y in ball p.val R_gap, ((volume.real (ball p.val R_gap))⁻¹ * B_grad ^ 2) <
          ∫ y in ball p.val R_gap, ‖∇ (v n) y‖ ^ 2 := by
        rw [integral_sub hgg_int hc_int] at hdiff_pos; linarith
      have hlhs : ∫ _y in ball p.val R_gap, ((volume.real (ball p.val R_gap))⁻¹ * B_grad ^ 2) = B_grad ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]; field_simp [hvol_pos.ne']
      have hrhs : ∫ y in ball p.val R_gap, ‖∇ (v n) y‖ ^ 2 ≤ B_grad ^ 2 := by
        calc ∫ y in ball p.val R_gap, ‖∇ (v n) y‖ ^ 2
            ≤ ∫ y in (Ω_mid : Set P2), ‖W1p.gradient (W1p.restrictL hΩ_mid_le (u n)) y‖ ^ 2 := by
              have h1 : ∫ y in ball p.val R_gap, ‖∇ (v n) y‖ ^ 2 =
                  ∫ y in ball p.val R_gap, ‖W1p.gradient (W1p.restrictL hΩ_mid_le (u n)) y‖ ^ 2 :=
                integral_congr_ae (by
                  filter_upwards [ae_restrict_of_ae_restrict_of_subset hB_sub_mid
                    ((W1p.gradient_restrictL_ae hΩ_mid_le (u n)).trans (ae_restrict_of_ae_restrict_of_subset hΩ_mid_le (huv_grad n)))]
                  with z hz; rw [hz])
              rw [h1]
              exact setIntegral_mono_set hmid_l2
                (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall hB_sub_mid)
          _ ≤ B_grad ^ 2 := by
              rw [← lp_norm_sq_eq_setIntegral_norm_sq]
              exact pow_le_pow_left₀ (norm_nonneg _) (hgrad_L2 n) 2
      linarith
    obtain ⟨y, hyB, hy_bd⟩ := hy_ex
    have hdiff : ‖∇ (v n) x - ∇ (v n) y‖ ≤ (Kp p hpS : ℝ) * (2 * R_gap) ^ ((1 / 2 : ℝ)) := by
      have hd := (hKp p hpS n).dist_le (ball_subset_closedBall hxp) (ball_subset_closedBall hyB)
      rw [dist_eq_norm] at hd
      refine hd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg ?_ (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _))
      calc dist x y ≤ dist x p.val + dist p.val y := dist_triangle x p.val y
        _ = dist x p.val + dist y p.val := by rw [dist_comm p.val y]
        _ ≤ R_gap + R_gap := add_le_add (mem_ball.mp hxp).le (mem_ball.mp hyB).le
        _ = 2 * R_gap := by ring
    have hK_le_sup : (Kp p hpS : ℝ) ≤ (K_glob : ℝ) := by
      exact_mod_cast (by
        have h1 : (if h : p ∈ S_fin then Kp p h else 0) ≤ K_glob :=
          Finset.le_sup (f := fun q ↦ if h : q ∈ S_fin then Kp q h else 0) hpS
        simpa [hpS] using h1)
    have htri : ‖∇ (v n) x‖ ≤ ‖∇ (v n) y‖ + ‖∇ (v n) x - ∇ (v n) y‖ := by
      have := norm_add_le (∇ (v n) y) (∇ (v n) x - ∇ (v n) y)
      simpa using this
    have hloc_le : B_loc p.val ≤ B_G :=
      (Finset.le_sup' (f := fun q : K ↦ B_loc q.val) hpS).trans (le_max_right _ _)
    calc ‖∇ (v n) x‖ ≤ ‖∇ (v n) y‖ + ‖∇ (v n) x - ∇ (v n) y‖ := htri
      _ ≤ Real.sqrt ((volume.real (ball p.val R_gap))⁻¹) * B_grad +
            (Kp p hpS : ℝ) * (2 * R_gap) ^ ((1 / 2 : ℝ)) := add_le_add hy_bd hdiff
      _ ≤ B_loc p.val := by
            dsimp only [B_loc]
            gcongr
      _ ≤ B_G := hloc_le
  -- Step 3: Apply `BoundedContinuousFunction.arzela_ascoli` to `n ↦ (v n, ∇ (v n))` on `K`.
  obtain ⟨B_G, hB_G_nn, hB_G⟩ := hG_sup_ex
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  let F : ℕ → C(K, ℝ × P2) := fun n ↦
    ⟨fun x ↦ (v n x.val, ∇ (v n) x.val),
      Continuous.prodMk
        (((hv_smooth n).continuousOn.mono (fun x hx ↦ hΩ_mid_le (hR_sub x hx (mem_closedBall_self (by linarith))))).comp_continuous continuous_subtype_val fun x ↦ x.property)
        (by
          have hfd := ((hv_smooth n).mono hΩ_mid_le).continuousOn_fderiv_of_isOpen Ω_mid.isOpen (by simp)
          have hgg : ContinuousOn (∇ (v n)) (Ω_mid : Set P2) :=
            ContinuousOn.congr (f := fun y ↦ (fderiv ℝ (v n) y p2E0) • p2E0 + (fderiv ℝ (v n) y p2E1) • p2E1)
              ((((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd).smul continuousOn_const).add
                (((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd).smul continuousOn_const))
              fun y _ ↦ by dsimp only; rw [← p2_gradient_apply_0 (v n) y, ← p2_gradient_apply_1 (v n) y, ← p2_eq_lin_comb]
          exact (hgg.mono (fun x hx ↦ hR_sub x hx (mem_closedBall_self (by linarith)))).comp_continuous continuous_subtype_val fun x ↦ x.property)⟩
  let Fb : ℕ → BoundedContinuousFunction K (ℝ × P2) := fun n ↦ BoundedContinuousFunction.mkOfCompact (F n)
  let s_tgt : Set (ℝ × P2) := closedBall (0 : ℝ × P2) (max M B_G)
  have hs_cpt : IsCompact s_tgt := isCompact_closedBall _ _
  have hFb_in : ∀ f ∈ range Fb, ∀ x : K, f x ∈ s_tgt := by
    rintro _ ⟨n, rfl⟩ x
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hxΩ : x.val ∈ (Ω : Set P2) := hΩ_mid_le (hR_sub x.val x.property (mem_closedBall_self (by linarith)))
    have hv_norm : ‖v n x.val‖ ≤ M := by
      rw [Real.norm_of_nonneg (hv_bd n x.val hxΩ).1]; exact (hv_bd n x.val hxΩ).2
    exact max_le (hv_norm.trans (le_max_left _ _))
      ((hB_G n x.val (hS_cov x.property)).trans (le_max_right _ _))
  -- Equicontinuity of `F` on `K`: `v n` is `B_G`-Lipschitz on balls of radius `R_gap`, `∇ (v n)` is `(K_glob, 1/2)`-Hölder!
  have hEq : Equicontinuous (fun (f : range Fb) ↦ (f.val : K → ℝ × P2)) := by
    intro x
    refine Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨p, hpS, hxp⟩ := mem_iUnion₂.mp (hS_cov x.property)
    let δ₁ : ℝ := R_gap - dist x.val p.val
    have hδ₁_pos : 0 < δ₁ := sub_pos.mpr (mem_ball.mp hxp)
    let δ₂ : ℝ := ε / (B_G + 1)
    let δ₃ : ℝ := (ε / ((Kp p hpS : ℝ) + 1)) ^ 2
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁_pos (lt_min (by positivity) (by positivity)), fun y hy ⟨_, n, rfl⟩ ↦ ?_⟩
    have hxy : dist x.val y.val < min δ₁ (min δ₂ δ₃) := by
      rw [Subtype.dist_eq, dist_comm] at hy; exact hy
    have hyB : y.val ∈ ball p.val R_gap := by
      rw [Metric.mem_ball]
      calc dist y.val p.val ≤ dist y.val x.val + dist x.val p.val := dist_triangle _ _ _
        _ = dist x.val y.val + dist x.val p.val := by rw [dist_comm]
        _ < δ₁ + dist x.val p.val := add_lt_add_left (hxy.trans_le (min_le_left _ _)) _
        _ = R_gap := by dsimp only [δ₁]; ring
    have hv_lip : dist (v n x.val) (v n y.val) < ε := by
      have hsub_ball : ball p.val R_gap ⊆ (Ω_mid : Set P2) :=
        ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans (hR_sub p.val p.property))
      have hfd_bd : ∀ z ∈ ball p.val R_gap, ‖fderiv ℝ (v n) z‖ ≤ B_G := by
        intro z hz
        have hfd := ((hv_smooth n).contDiffAt (Ω.isOpen.mem_nhds (hΩ_mid_le (hsub_ball hz)))).differentiableAt (by simp)
        rw [(hasGradientAt_iff_hasFDerivAt.mp hfd.hasGradientAt).fderiv,
          (InnerProductSpace.toDual ℝ P2).norm_map]
        exact hB_G n z (mem_biUnion hpS hz)
      have hmv := (convex_ball p.val R_gap).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ ((hv_smooth n).contDiffAt (Ω.isOpen.mem_nhds (hΩ_mid_le (hsub_ball hz)))).differentiableAt (by simp))
        hfd_bd hyB hxp
      rw [Real.dist_eq, ← Real.norm_eq_abs]
      calc ‖v n x.val - v n y.val‖ ≤ B_G * ‖x.val - y.val‖ := hmv
        _ = B_G * dist x.val y.val := by rw [dist_eq_norm]
        _ ≤ B_G * δ₂ := mul_le_mul_of_nonneg_left ((hxy.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le) hB_G_nn
        _ < (B_G + 1) * δ₂ := by nlinarith [show 0 < δ₂ by positivity]
        _ = ε := by dsimp only [δ₂]; field_simp [show B_G + 1 ≠ 0 by linarith]
    have hg_h : dist (∇ (v n) x.val) (∇ (v n) y.val) < ε := by
      have hd := (hKp p hpS n).dist_le (ball_subset_closedBall hxp) (ball_subset_closedBall hyB)
      have hsqrt : dist x.val y.val ^ ((1 / 2 : ℝ)) < ε / ((Kp p hpS : ℝ) + 1) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_lt' (by positivity)).mpr (hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      calc dist (∇ (v n) x.val) (∇ (v n) y.val)
          ≤ (Kp p hpS : ℝ) * dist x.val y.val ^ ((1 / 2 : ℝ)) := hd
        _ ≤ (Kp p hpS : ℝ) * (ε / ((Kp p hpS : ℝ) + 1)) := mul_le_mul_of_nonneg_left hsqrt.le (NNReal.coe_nonneg _)
        _ < ((Kp p hpS : ℝ) + 1) * (ε / ((Kp p hpS : ℝ) + 1)) := by
            have : 0 < ε / ((Kp p hpS : ℝ) + 1) := by positivity
            linarith
        _ = ε := by field_simp [show (Kp p hpS : ℝ) + 1 ≠ 0 by positivity]
    change dist (v n x.val, ∇ (v n) x.val) (v n y.val, ∇ (v n) y.val) < ε
    rw [Prod.dist_eq]
    exact max_lt hv_lip hg_h
  have hcpt_cl : IsCompact (closure (range Fb)) :=
    BoundedContinuousFunction.arzela_ascoli s_tgt hs_cpt (range Fb) (fun f x hf ↦ hFb_in f hf x) hEq
  obtain ⟨f₀, _, σ, hσ_mono, hσ_t⟩ := hcpt_cl.tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
  classical
  let v₀ : P2 → ℝ := fun x ↦ if hx : x ∈ K then (f₀ ⟨x, hx⟩).1 else 0
  let G₀ : P2 → P2 := fun x ↦ if hx : x ∈ K then (f₀ ⟨x, hx⟩).2 else 0
  refine ⟨σ, v₀, G₀, hσ_mono, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.mpr ?_
    exact (continuous_fst.comp f₀.continuous).congr fun x ↦ by
      dsimp only [Function.comp_def, Set.domRestrict_apply, v₀]; rw [dite_eq_left x.property]
  · refine continuousOn_iff_continuous_domRestrict.mpr ?_
    exact (continuous_snd.comp f₀.continuous).congr fun x ↦ by
      dsimp only [Function.comp_def, Set.domRestrict_apply, G₀]; rw [dite_eq_left x.property]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hσ_t ε hε)] with n hn x hx
    have hn' : dist (Fb (σ n)) f₀ < ε := hn
    rw [dist_comm] at hn'
    have h1 : dist (f₀ ⟨x, hx⟩) (Fb (σ n) ⟨x, hx⟩) < ε :=
      (BoundedContinuousFunction.dist_coe_le_dist (f := f₀) (g := Fb (σ n)) ⟨x, hx⟩).trans_lt hn'
    have h2 : dist (f₀ ⟨x, hx⟩).1 (v (σ n) x) ≤ dist (f₀ ⟨x, hx⟩) (Fb (σ n) ⟨x, hx⟩) :=
      le_max_left _ _
    have h3 : v₀ x = (f₀ ⟨x, hx⟩).1 := dite_eq_left hx
    rw [h3]; exact h2.trans_lt h1
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hσ_t ε hε)] with n hn x hx
    have hn' : dist (Fb (σ n)) f₀ < ε := hn
    rw [dist_comm] at hn'
    have h1 : dist (f₀ ⟨x, hx⟩) (Fb (σ n) ⟨x, hx⟩) < ε :=
      (BoundedContinuousFunction.dist_coe_le_dist (f := f₀) (g := Fb (σ n)) ⟨x, hx⟩).trans_lt hn'
    have h2 : dist (f₀ ⟨x, hx⟩).2 (∇ (v (σ n)) x) ≤ dist (f₀ ⟨x, hx⟩) (Fb (σ n) ⟨x, hx⟩) :=
      le_max_right _ _
    have h3 : G₀ x = (f₀ ⟨x, hx⟩).2 := dite_eq_left hx
    rw [h3]; exact h2.trans_lt h1

/-- Standard Cantor diagonal extraction for simultaneous uniform convergence of a pair
`(f n, g n)` on a nested family of sets `K k`. -/
private lemma exists_diagonal_subseq_of_uniform
    {K : ℕ → Set P2} (hK_mono : ∀ k, K k ⊆ K (k + 1))
    {f : ℕ → P2 → ℝ} {g : ℕ → P2 → P2}
    (hstep : ∀ k (τ : ℕ → ℕ), StrictMono τ →
      ∃ (σ : ℕ → ℕ) (f₀ : P2 → ℝ) (g₀ : P2 → P2),
        StrictMono σ ∧
        TendstoUniformlyOn (fun n ↦ f (τ (σ n))) f₀ atTop (K k) ∧
        TendstoUniformlyOn (fun n ↦ g (τ (σ n))) g₀ atTop (K k)) :
    ∃ (diag : ℕ → ℕ) (f_lim : P2 → ℝ) (g_lim : P2 → P2),
      StrictMono diag ∧
      ∀ k, TendstoUniformlyOn (fun n ↦ f (diag n)) f_lim atTop (K k) ∧
        TendstoUniformlyOn (fun n ↦ g (diag n)) g_lim atTop (K k) := by
  let S_type : ℕ → Type := fun _ ↦
    { τ : ℕ → ℕ // StrictMono τ }
  have hnext : ∀ k (p : S_type k), ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ f₀ g₀, TendstoUniformlyOn (fun n ↦ f (p.val (σ n))) f₀ atTop (K k) ∧
        TendstoUniformlyOn (fun n ↦ g (p.val (σ n))) g₀ atTop (K k) := fun k p ↦ by
    obtain ⟨σ, f₀, g₀, hm, hf, hg⟩ := hstep k p.val p.property
    exact ⟨σ, hm, f₀, g₀, hf, hg⟩
  choose σ_of hσ_mono hσ_lim using hnext
  let τSub : ∀ k : ℕ, { ρ : ℕ → ℕ // StrictMono ρ } := fun k ↦
    Nat.rec ⟨id, strictMono_id⟩
      (fun j prev ↦ ⟨prev.val ∘ σ_of j prev, prev.property.comp (hσ_mono j prev)⟩) k
  have hτ_comp : ∀ k j : ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (τSub (k + j)).val = (τSub k).val ∘ ψ := by
    intro k j
    induction j with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ j ih =>
      obtain ⟨ψ, hψ_m, hψ_eq⟩ := ih
      refine ⟨ψ ∘ σ_of (k + j) (τSub (k + j)), hψ_m.comp (hσ_mono (k + j) (τSub (k + j))), ?_⟩
      change (τSub (k + j)).val ∘ σ_of (k + j) (τSub (k + j)) = (τSub k).val ∘ (ψ ∘ _)
      rw [hψ_eq]; rfl
  let diag : ℕ → ℕ := fun n ↦ (τSub (n + 1)).val n
  have hdiag_mono : StrictMono diag := strictMono_nat_of_lt_succ fun n ↦ by
    have hge : n + 1 ≤ σ_of (n + 1) (τSub (n + 1)) (n + 1) :=
      (hσ_mono (n + 1) (τSub (n + 1))).id_le (n + 1)
    change (τSub (n + 1)).val n < (τSub (n + 1)).val (σ_of (n + 1) (τSub (n + 1)) (n + 1))
    exact (τSub (n + 1)).property (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hge)
  -- For each `k`, extract limits `(fk, gk)` on `K k` along `τSub (k + 1)`.
  have hlim_k : ∀ k, ∃ fk gk,
      TendstoUniformlyOn (fun n ↦ f ((τSub (k + 1)).val n)) fk atTop (K k) ∧
      TendstoUniformlyOn (fun n ↦ g ((τSub (k + 1)).val n)) gk atTop (K k) := fun k ↦
    hσ_lim k (τSub k)
  choose fk gk hfk hgk using hlim_k
  -- Diagonal sequence agrees with a subsequence of `τSub (k + 1)` for all `n ≥ k`.
  have hdiag_lim : ∀ k,
      TendstoUniformlyOn (fun n ↦ f (diag n)) (fk k) atTop (K k) ∧
      TendstoUniformlyOn (fun n ↦ g (diag n)) (gk k) atTop (K k) := by
    intro k
    have hidx : ∀ n, k ≤ n → ∃ m ≥ n, diag n = (τSub (k + 1)).val m := by
      intro n hkn
      obtain ⟨ψ, hψ_m, hψ_eq⟩ := hτ_comp (k + 1) (n - k)
      have heq_k : k + 1 + (n - k) = n + 1 := by omega
      refine ⟨ψ n, hψ_m.id_le n, ?_⟩
      change (τSub (n + 1)).val n = (τSub (k + 1)).val (ψ n)
      rw [← heq_k, hψ_eq]; rfl
    constructor
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hfk k) ε hε)
      refine Filter.eventually_atTop.mpr ⟨max N k, fun n hn x hx ↦ ?_⟩
      obtain ⟨m, hm, hdm⟩ := hidx n ((le_max_right N k).trans hn)
      rw [hdm]; exact hN m ((le_max_left N k).trans (hn.trans hm)) x hx
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hgk k) ε hε)
      refine Filter.eventually_atTop.mpr ⟨max N k, fun n hn x hx ↦ ?_⟩
      obtain ⟨m, hm, hdm⟩ := hidx n ((le_max_right N k).trans hn)
      rw [hdm]; exact hN m ((le_max_left N k).trans (hn.trans hm)) x hx
  -- Glue pointwise limits over `⋃ k, K k`.
  have hK_le : ∀ {i j}, i ≤ j → K i ⊆ K j := by
    intro i j hij; induction hij with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (hK_mono _)
  classical
  let f_lim : P2 → ℝ := fun x ↦
    if h : ∃ k, x ∈ K k then fk h.choose x else 0
  let g_lim : P2 → P2 := fun x ↦
    if h : ∃ k, x ∈ K k then gk h.choose x else 0
  have hf_eq : ∀ k x, x ∈ K k → f_lim x = fk k x := fun k x hx ↦ by
    have he : ∃ j, x ∈ K j := ⟨k, hx⟩
    rw [show f_lim x = fk he.choose x from dite_eq_left he]
    exact tendsto_nhds_unique ((hdiag_lim he.choose).1.tendsto_at he.choose_spec)
      ((hdiag_lim k).1.tendsto_at hx)
  have hg_eq : ∀ k x, x ∈ K k → g_lim x = gk k x := fun k x hx ↦ by
    have he : ∃ j, x ∈ K j := ⟨k, hx⟩
    rw [show g_lim x = gk he.choose x from dite_eq_left he]
    exact tendsto_nhds_unique ((hdiag_lim he.choose).2.tendsto_at he.choose_spec)
      ((hdiag_lim k).2.tendsto_at hx)
  refine ⟨diag, f_lim, g_lim, hdiag_mono, fun k ↦ ⟨?_, ?_⟩⟩
  · exact (hdiag_lim k).1.congr_right fun x hx ↦ (hf_eq k x hx).symm
  · exact (hdiag_lim k).2.congr_right fun x hx ↦ (hg_eq k x hx).symm

private lemma grad_const_mul_p2 (c : ℝ) (g : P2 → ℝ) (y : P2) :
    ∇ (fun z ↦ c * g z) y = c • ∇ g y := by
  have h := gradient_const_smul (𝕜 := ℝ) (f := g) (x := y) c
  simpa [Pi.smul_def, smul_eq_mul] using h

private lemma varDivGrad_const_mul_p2 {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set P2}
    (hU : IsOpen U) (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U)
    {g : P2 → ℝ} (hg : ContDiffOn ℝ ∞ g U) (c : ℝ) {x : P2} (hx : x ∈ U) :
    varDivGrad a (fun y ↦ c * g y) x = c * varDivGrad a g x := by
  dsimp only [varDivGrad]
  simp_rw [grad_const_mul_p2]
  have heq (i : Fin 2) : (fun y ↦ (a y *ᵥ (c • ∇ g y).ofLp) i) =
      fun y ↦ c * (a y *ᵥ (∇ g y).ofLp) i := by
    ext y
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hfd := hg.contDiffAt (hU.mem_nhds hx)
  have hgg_d : DifferentiableAt ℝ (∇ g) x := by
    have h1 := (hfd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    exact (show (∇ g) = fun y ↦ (fderiv ℝ g y p2E0) • p2E0 + (fderiv ℝ g y p2E1) • p2E1 from
      funext fun y ↦ by rw [← p2_gradient_apply_0, ← p2_gradient_apply_1, ← p2_eq_lin_comb]) ▸
      ((((ContinuousLinearMap.apply ℝ ℝ p2E0).differentiableAt.comp x h1).smul_const p2E0).add
        (((ContinuousLinearMap.apply ℝ ℝ p2E1).differentiableAt.comp x h1).smul_const p2E1))
  have hdiff_i (i : Fin 2) : DifferentiableAt ℝ (fun y ↦ (a y *ᵥ (∇ g y).ofLp) i) x := by
    have ht (j : Fin 2) : DifferentiableAt ℝ (fun y ↦ a y i j * (∇ g y).ofLp j) x :=
      (((ha i j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hgg_d)
    have heq' : (fun y ↦ (a y *ᵥ (∇ g y).ofLp) i) =
        fun y ↦ a y i 0 * (∇ g y).ofLp 0 + a y i 1 * (∇ g y).ofLp 1 := by
      ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq']; exact (ht 0).add (ht 1)
  rw [heq 0, heq 1, fderiv_const_mul (hdiff_i 0), fderiv_const_mul (hdiff_i 1)]
  simp only [smul_apply, smul_eq_mul]; ring

private lemma fluxAt_const_mul_p2 (a : P2 → Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (g : P2 → ℝ) (ρ : ℝ) :
    fluxAt a (fun y ↦ c * g y) ρ = c * fluxAt a g ρ := by
  dsimp only [fluxAt]; rw [mul_neg, ← intervalIntegral.integral_const_mul]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [grad_const_mul_p2]
  simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring

private lemma continuousOn_gradient_p2 {U : Set P2} (hU : IsOpen U) {g : P2 → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) : ContinuousOn (∇ g) U := by
  have hfd := hg.continuousOn_fderiv_of_isOpen hU (by simp)
  exact ContinuousOn.congr (f := fun y ↦ (fderiv ℝ g y p2E0) • p2E0 + (fderiv ℝ g y p2E1) • p2E1)
    ((((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd).smul continuousOn_const).add
      (((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd).smul continuousOn_const))
    fun y _ ↦ by dsimp only; rw [← p2_gradient_apply_0 g y, ← p2_gradient_apply_1 g y, ← p2_eq_lin_comb]

private lemma isConnected_sphere_p2 {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.sphere (0 : P2) r) := by
  have heq : Metric.sphere (0 : P2) r = (fun θ : ℝ ↦ r • polarDir θ) '' Icc 0 (2 * Real.pi) := by
    ext x; constructor
    · intro hx; have hn : ‖x‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      let θ₀ := Complex.arg (p2ToComplex x)
      let θ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
      refine ⟨θ, ?_, ?_⟩
      · dsimp only [θ]; split_ifs with h
        · exact ⟨h, (Complex.arg_le_pi _).trans (by linarith [Real.pi_pos])⟩
        · exact ⟨by linarith [Complex.neg_pi_lt_arg (p2ToComplex x)], by linarith⟩
      · have hcos : Real.cos θ = Real.cos θ₀ := by dsimp only [θ]; split_ifs <;> simp [Real.cos_add_two_pi]
        have hsin : Real.sin θ = Real.sin θ₀ := by dsimp only [θ]; split_ifs <;> simp [Real.sin_add_two_pi]
        have hzn : ‖p2ToComplex x‖ = r := by rw [p2ToComplex.norm_map, hn]
        ext i; fin_cases i
        · simp [polarDir, p2E0, p2E1]; rw [hcos, ← hzn, Complex.norm_mul_cos_arg]; simp [p2ToComplex]
        · simp [polarDir, p2E0, p2E1]; rw [hsin, ← hzn, Complex.norm_mul_sin_arg]; simp [p2ToComplex]
    · rintro ⟨θ, _, rfl⟩
      have hp : ‖polarDir θ‖ = 1 := by
        have hsq : ‖polarDir θ‖ ^ 2 = 1 := by rw [p2_norm_sq_eq]; simp [polarDir, Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (polarDir θ)]
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, hp, mul_one]
  rw [heq]
  have hpc : Continuous (fun θ : ℝ ↦ r • polarDir θ) := by
    dsimp only [polarDir]
    exact (continuous_const (y := r)).smul
      ((Real.continuous_cos.smul (continuous_const (y := p2E0))).add
        (Real.continuous_sin.smul (continuous_const (y := p2E1))))
  exact (isConnected_Icc (by positivity)).image _ hpc.continuousOn

private lemma exists_inner_collar_gt {ε r₁ r₀ t M : ℝ} {v : P2 → ℝ}
    (hε : 0 < ε) (hεr : ε < r₁) (htM : t < M)
    (hin : ∀ x ∈ Metric.sphere (0 : P2) ε, Tendsto v (𝓝[(annulusOpen ε r₀ : Set P2)] x) (𝓝 M)) :
    ∃ s₁ ∈ Ioo ε r₁, ∀ y ∈ (annulusOpen ε r₀ : Set P2), ‖y‖ ≤ s₁ → t < v y := by
  have hS_hi : ∀ x ∈ Metric.sphere (0 : P2) ε, ∃ δ > 0, ∀ y ∈ (annulusOpen ε r₀ : Set P2), dist y x < δ → t < v y := by
    intro x hx
    have h := (Metric.tendsto_nhds.mp (hin x hx)) (M - t) (sub_pos.mpr htM)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨δ, hδ_pos, hδ⟩ := h
    exact ⟨δ, hδ_pos, fun y hy hdy ↦ by have := hδ hdy hy; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]⟩
  choose δ_of hδ_of_pos hδ_of using hS_hi
  obtain ⟨S_c, hSc_cov⟩ := (isCompact_sphere (0 : P2) ε).elim_finite_subcover
    (fun x : Metric.sphere (0 : P2) ε ↦ ball x.val (δ_of x.val x.property / 2))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hδ_of_pos x hx))⟩)
  have hSc_ne : S_c.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    have : ε • p2E0 ∈ Metric.sphere (0 : P2) ε := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le, p2_norm_e0, mul_one]
    have := hSc_cov this; simp [he] at this
  let δ_min := S_c.inf' hSc_ne fun x ↦ δ_of x.val x.property / 2
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hSc_ne).mpr fun x _ ↦ half_pos (hδ_of_pos x.val x.property)
  let s₁ := min (ε + δ_min / 2) ((ε + r₁) / 2)
  have hs₁_gt : ε < s₁ := lt_min (lt_add_of_pos_right _ (half_pos hδ_min_pos))
    (by rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]; exact add_lt_add_right hεr ε)
  have hs₁_lt : s₁ < r₁ := lt_of_le_of_lt (min_le_right _ _)
    (by rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]; exact add_lt_add_left hεr r₁)
  refine ⟨s₁, ⟨hs₁_gt, hs₁_lt⟩, fun y hy hyn ↦ ?_⟩
  have hyn_gt : ε < ‖y‖ := (mem_annulusOpen.mp hy).1
  have hyn_pos : 0 < ‖y‖ := hε.trans hyn_gt
  let y₀ : P2 := (ε / ‖y‖) • y
  have hy₀_mem : y₀ ∈ Metric.sphere (0 : P2) ε := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (div_pos hε hyn_pos).le, div_mul_cancel₀ _ hyn_pos.ne']
  obtain ⟨x, hxS, hy₀x⟩ := mem_iUnion₂.mp (hSc_cov hy₀_mem)
  have hdyy₀ : dist y y₀ < δ_min := by
    rw [dist_eq_norm, show y - y₀ = (1 - ε / ‖y‖) • y by dsimp only [y₀]; rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hyn_pos]; exact hyn_gt.le),
      sub_mul, one_mul, div_mul_cancel₀ _ hyn_pos.ne']
    have hle_s : s₁ ≤ ε + δ_min / 2 := min_le_left _ _
    calc ‖y‖ - ε ≤ s₁ - ε := sub_le_sub_right hyn ε
      _ ≤ (ε + δ_min / 2) - ε := sub_le_sub_right hle_s ε
      _ = δ_min / 2 := by ring
      _ < δ_min := half_lt_self hδ_min_pos
  exact hδ_of x.val x.property y hy (by
    have hinf : δ_min ≤ δ_of x.val x.property / 2 :=
      Finset.inf'_le (f := fun z : Metric.sphere (0 : P2) ε ↦ δ_of z.val z.property / 2) hxS
    calc dist y x.val ≤ dist y y₀ + dist y₀ x.val := dist_triangle _ _ _
      _ < δ_min + δ_of x.val x.property / 2 := add_lt_add hdyy₀ (mem_ball.mp hy₀x)
      _ ≤ δ_of x.val x.property / 2 + δ_of x.val x.property / 2 := add_le_add_left hinf _
      _ = δ_of x.val x.property := add_halves _)

private lemma exists_outer_collar_lt {r₁ r₀ t : ℝ} {v : P2 → ℝ}
    (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀) (ht : 0 < t)
    (hout : ∀ x ∈ Metric.sphere (0 : P2) r₀, Tendsto v (𝓝[(annulusOpen r₁ r₀ : Set P2)] x) (𝓝 0)) :
    ∃ s₂ ∈ Ioo ((r₁ + r₀) / 2) r₀, ∀ y ∈ (annulusOpen r₁ r₀ : Set P2), s₂ ≤ ‖y‖ → v y < t := by
  have hr₀ : 0 < r₀ := hr₁.trans hr₁₀
  have hS_lo : ∀ x ∈ Metric.sphere (0 : P2) r₀, ∃ δ > 0, ∀ y ∈ (annulusOpen r₁ r₀ : Set P2), dist y x < δ → v y < t := by
    intro x hx
    have h := (Metric.tendsto_nhds.mp (hout x hx)) t ht
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨δ, hδ_pos, hδ⟩ := h
    exact ⟨δ, hδ_pos, fun y hy hdy ↦ by have := hδ hdy hy; rw [Real.dist_eq, sub_zero] at this; exact (abs_lt.mp this).2⟩
  choose δ_of hδ_of_pos hδ_of using hS_lo
  obtain ⟨S_c, hSc_cov⟩ := (isCompact_sphere (0 : P2) r₀).elim_finite_subcover
    (fun x : Metric.sphere (0 : P2) r₀ ↦ ball x.val (δ_of x.val x.property / 2))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hδ_of_pos x hx))⟩)
  have hSc_ne : S_c.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    have : r₀ • p2E0 ∈ Metric.sphere (0 : P2) r₀ := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr₀.le, p2_norm_e0, mul_one]
    have := hSc_cov this; simp [he] at this
  let δ_min := S_c.inf' hSc_ne fun x ↦ δ_of x.val x.property / 2
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hSc_ne).mpr fun x _ ↦ half_pos (hδ_of_pos x.val x.property)
  let s₂ := max (r₀ - δ_min / 2) (((r₁ + r₀) / 2 + r₀) / 2)
  refine ⟨s₂, ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩,
    fun y hy hyn ↦ ?_⟩
  have hyn_lt : ‖y‖ < r₀ := (mem_annulusOpen.mp hy).2
  have hyn_pos : 0 < ‖y‖ := hr₁.trans (mem_annulusOpen.mp hy).1
  let y₀ : P2 := (r₀ / ‖y‖) • y
  have hy₀_mem : y₀ ∈ Metric.sphere (0 : P2) r₀ := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (div_pos hr₀ hyn_pos).le, div_mul_cancel₀ _ hyn_pos.ne']
  obtain ⟨x, hxS, hy₀x⟩ := mem_iUnion₂.mp (hSc_cov hy₀_mem)
  have hdyy₀ : dist y y₀ < δ_min := by
    rw [dist_eq_norm, show y - y₀ = (-(r₀ / ‖y‖ - 1)) • y by dsimp only [y₀]; rw [neg_smul, sub_smul, one_smul]; abel,
      norm_smul, norm_neg, Real.norm_of_nonneg (by rw [sub_nonneg, one_le_div hyn_pos]; exact hyn_lt.le)]
    have hge_s : r₀ - δ_min / 2 ≤ s₂ := le_max_left _ _
    have hcalc : (r₀ / ‖y‖ - 1) * ‖y‖ = r₀ - ‖y‖ := by field_simp [hyn_pos.ne']
    rw [hcalc]
    calc r₀ - ‖y‖ ≤ r₀ - s₂ := sub_le_sub_left hyn r₀
      _ ≤ r₀ - (r₀ - δ_min / 2) := sub_le_sub_left hge_s r₀
      _ = δ_min / 2 := by ring
      _ < δ_min := half_lt_self hδ_min_pos
  exact hδ_of x.val x.property y hy (by
    have hinf : δ_min ≤ δ_of x.val x.property / 2 :=
      Finset.inf'_le (f := fun z : Metric.sphere (0 : P2) r₀ ↦ δ_of z.val z.property / 2) hxS
    calc dist y x.val ≤ dist y y₀ + dist y₀ x.val := dist_triangle _ _ _
      _ < δ_min + δ_of x.val x.property / 2 := add_lt_add hdyy₀ (mem_ball.mp hy₀x)
      _ ≤ δ_of x.val x.property / 2 + δ_of x.val x.property / 2 := add_le_add_left hinf _
      _ = δ_of x.val x.property := add_halves _)

/-- Step 3a (isolated): uniform upper bound `v ≤ H₁ * (2π / F_out)` on `sphere 0 r₁`. -/
private lemma annulus_sphere_ub
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {V_out V_s : Set P2} {lam_out Lam_out lam_s Lam_s : ℝ}
    {ε r₁ r₀ M F_out H₁ : ℝ}
    (_hε : 0 < ε) (hεr : ε < r₁ / 2) (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hVout_open : IsOpen V_out) (hKout_V : closedBall (0 : P2) r₀ \ ball (0 : P2) r₁ ⊆ V_out)
    (hell_Vout : UniformlyEllipticOn V_out a lam_out Lam_out)
    (ha_Vout : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) V_out)
    (_hell_Vs : UniformlyEllipticOn V_s a lam_s Lam_s)
    (_hΩs_sub : (annulusOpen (r₁ / 2) ((r₁ + r₀) / 2) : Set P2) ⊆ V_s)
    (_hΩs_meas : AEStronglyMeasurable a (volume.restrict (annulusOpen (r₁ / 2) ((r₁ + r₀) / 2) : Set P2)))
    (hH₁_ge1 : 1 ≤ H₁)
    (hH₁ : ∀ (w : W1p volume (annulusOpen (r₁ / 2) ((r₁ + r₀) / 2)) 2) (u : P2 → ℝ),
      ContinuousOn u (annulusOpen (r₁ / 2) ((r₁ + r₀) / 2) : Set P2) →
      (W1p.value w : P2 → ℝ) =ᵐ[volume.restrict (annulusOpen (r₁ / 2) ((r₁ + r₀) / 2) : Set P2)] u →
      (∀ φ : W1p0 volume (annulusOpen (r₁ / 2) ((r₁ + r₀) / 2)) 2,
        energyFormH1 a 0 0 w (φ : W1p volume (annulusOpen (r₁ / 2) ((r₁ + r₀) / 2)) 2) = 0) →
      (∀ y ∈ (annulusOpen (r₁ / 2) ((r₁ + r₀) / 2) : Set P2), 0 ≤ u y) →
      ∀ y₁ ∈ Metric.sphere (0 : P2) r₁, ∀ y₂ ∈ Metric.sphere (0 : P2) r₁, u y₂ ≤ H₁ * u y₁)
    {w_cap : W1p volume (annulusOpen r₁ r₀) 2} {g_cap : P2 → ℝ}
    (hgc_cd : ContDiffOn ℝ ∞ g_cap (annulusOpen r₁ r₀ : Set P2))
    (hwgc : (W1p.value w_cap : P2 → ℝ) =ᵐ[volume.restrict (annulusOpen r₁ r₀ : Set P2)] g_cap)
    (hgc_in : ∀ x ∈ Metric.sphere (0 : P2) r₁, Tendsto g_cap (𝓝[(annulusOpen r₁ r₀ : Set P2)] x) (𝓝 1))
    (hgc_out : ∀ x ∈ Metric.sphere (0 : P2) r₀, Tendsto g_cap (𝓝[(annulusOpen r₁ r₀ : Set P2)] x) (𝓝 0))
    (hFout_pos : 0 < F_out)
    (hdir_out : ∀ u : W1p volume (annulusOpen r₁ r₀) 2,
      u - w_cap ∈ w1p0Submodule volume (annulusOpen r₁ r₀) 2 →
      F_out ≤ energyFormH1 a 0 0 u u)
    {w_v : W1p volume (annulusOpen ε r₀) 2} {v : P2 → ℝ}
    (hM_gt : 2 * Real.pi / F_out < M)
    (hv_cd : ContDiffOn ℝ ∞ v (annulusOpen ε r₀ : Set P2))
    (hwv : (W1p.value w_v : P2 → ℝ) =ᵐ[volume.restrict (annulusOpen ε r₀ : Set P2)] v)
    (hwv_grad : (W1p.gradient w_v : P2 → P2) =ᵐ[volume.restrict (annulusOpen ε r₀ : Set P2)] ∇ v)
    (hwv_harm : ∀ φ : W1p0 volume (annulusOpen ε r₀) 2,
      energyFormH1 a 0 0 w_v (φ : W1p volume (annulusOpen ε r₀) 2) = 0)
    (hv_div : ∀ x ∈ (annulusOpen ε r₀ : Set P2), varDivGrad a v x = 0)
    (hv_nn : ∀ x ∈ (annulusOpen ε r₀ : Set P2), 0 ≤ v x)
    (hv_out : ∀ x ∈ Metric.sphere (0 : P2) r₀, Tendsto v (𝓝[(annulusOpen ε r₀ : Set P2)] x) (𝓝 0))
    (hv_flux : fluxAt a v ((r₁ + r₀) / 2) = 2 * Real.pi) :
    ∀ x ∈ Metric.sphere (0 : P2) r₁, v x ≤ H₁ * (2 * Real.pi / F_out) := by
  have hεr1 : ε < r₁ := hεr.trans (half_lt_self hr₁)
  let c_v := sInf (v '' Metric.sphere (0 : P2) r₁)
  have hS1_ne : (Metric.sphere (0 : P2) r₁).Nonempty := ⟨r₁ • p2E0, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr₁.le, p2_norm_e0, mul_one]⟩
  have hv_cont_S1 : ContinuousOn v (Metric.sphere (0 : P2) r₁) :=
    hv_cd.continuousOn.mono fun x hx ↦ by
      have hxn : ‖x‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      exact mem_annulusOpen.mpr ⟨by rw [hxn]; exact hεr1, by rw [hxn]; exact hr₁₀⟩
  obtain ⟨x_min, hx_min, hx_min_eq⟩ := (isCompact_sphere (0 : P2) r₁).exists_isMinOn hS1_ne hv_cont_S1
  have hc_eq : c_v = v x_min := le_antisymm
    (csInf_le ⟨v x_min, by rintro _ ⟨y, hy, rfl⟩; exact hx_min_eq hy⟩ ⟨x_min, hx_min, rfl⟩)
    (le_csInf (hS1_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hx_min_eq hy))
  have hc_le : c_v ≤ 2 * Real.pi / F_out := by
    by_contra hgt; push Not at hgt
    let t : ℝ := (2 * Real.pi / F_out + min c_v M) / 2
    have hmin_gt : 2 * Real.pi / F_out < min c_v M := lt_min hgt hM_gt
    have ht_gt_cap : 2 * Real.pi / F_out < t := by
      dsimp only [t]; rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
      exact add_lt_add_right hmin_gt _
    have ht_pos : 0 < t := (div_pos (by positivity) hFout_pos).trans ht_gt_cap
    have ht_lt_c : t < c_v := by
      dsimp only [t]; rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
      exact (add_lt_add_left hmin_gt _).trans_le (add_le_add (min_le_left c_v M) (min_le_left c_v M))
    let Ω_out : TopologicalSpace.Opens P2 := annulusOpen r₁ r₀
    have hΩout_le : Ω_out ≤ annulusOpen ε r₀ := fun x hx ↦
      mem_annulusOpen.mpr ⟨hεr1.trans (mem_annulusOpen.mp hx).1, (mem_annulusOpen.mp hx).2⟩
    let w_r : W1p volume Ω_out 2 := W1p.restrictL hΩout_le w_v
    have hwr_v : (W1p.value w_r : P2 → ℝ) =ᵐ[volume.restrict (Ω_out : Set P2)] v := by
      filter_upwards [W1p.value_restrictL_ae hΩout_le w_v,
        ae_restrict_of_ae_restrict_of_subset hΩout_le hwv] with x h1 h2; rw [h1, h2]
    have hwr_g : (W1p.gradient w_r : P2 → P2) =ᵐ[volume.restrict (Ω_out : Set P2)] ∇ v := by
      filter_upwards [W1p.gradient_restrictL_ae hΩout_le w_v,
        ae_restrict_of_ae_restrict_of_subset hΩout_le hwv_grad] with x h1 h2; rw [h1, h2]
    have hwr_harm : ∀ φ : W1p0 volume Ω_out 2, energyFormH1 a 0 0 w_r (φ : W1p volume Ω_out 2) = 0 := by
      intro φ
      have h2 := energyFormH1_restrictL_eq_setIntegral hΩout_le (f := 0)
        (fun ψ ↦ by rw [hwv_harm ψ]; simp) φ
      rw [h2]; simp only [Pi.zero_apply, zero_mul, integral_zero]
    have hs₁_ex : ∃ s₁ ∈ Ioo r₁ ((r₁ + r₀) / 2), ∀ x ∈ (Ω_out : Set P2), ‖x‖ ≤ s₁ → t < v x := by
      let S_hi : Set P2 := {x ∈ (annulusOpen ε r₀ : Set P2) | t < v x}
      have hS_open : IsOpen S_hi := hv_cd.continuousOn.isOpen_inter_preimage (annulusOpen ε r₀).isOpen isOpen_Ioi
      have hS1_hi : Metric.sphere (0 : P2) r₁ ⊆ S_hi := fun x hx ↦
        ⟨by have hxn : ‖x‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using hx
            exact mem_annulusOpen.mpr ⟨by rw [hxn]; exact hεr1, by rw [hxn]; exact hr₁₀⟩,
         (hc_eq ▸ ht_lt_c).trans_le (hx_min_eq hx)⟩
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := (isCompact_sphere (0 : P2) r₁).exists_thickening_subset_open hS_open hS1_hi
      let s₁ := min (r₁ + δ / 2) ((r₁ + (r₁ + r₀) / 2) / 2)
      refine ⟨s₁, ⟨lt_min (lt_add_of_pos_right _ (half_pos hδ_pos)) (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩, fun x hx hxn ↦ ?_⟩
      have hmem_t : x ∈ thickening δ (Metric.sphere (0 : P2) r₁) := by
        rw [mem_thickening_iff]
        have hxp : 0 < ‖x‖ := hr₁.trans (mem_annulusOpen.mp hx).1
        refine ⟨(r₁ / ‖x‖) • x, ?_, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (div_pos hr₁ hxp).le, div_mul_cancel₀ _ hxp.ne']
        · rw [dist_eq_norm, show x - (r₁ / ‖x‖) • x = (1 - r₁ / ‖x‖) • x by rw [sub_smul, one_smul],
            norm_smul, Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hxp]; exact (mem_annulusOpen.mp hx).1.le),
            show (1 - r₁ / ‖x‖) * ‖x‖ = ‖x‖ - r₁ by field_simp [hxp.ne']]
          have hle_s : s₁ ≤ r₁ + δ / 2 := min_le_left _ _
          calc ‖x‖ - r₁ ≤ s₁ - r₁ := sub_le_sub_right hxn r₁
            _ ≤ (r₁ + δ / 2) - r₁ := sub_le_sub_right hle_s r₁
            _ = δ / 2 := by ring
            _ < δ := half_lt_self hδ_pos
      exact (hδ_sub hmem_t).2
    obtain ⟨s₁, hs₁, hhi⟩ := hs₁_ex
    have hv_out_r : ∀ x ∈ Metric.sphere (0 : P2) r₀, Tendsto v (𝓝[(Ω_out : Set P2)] x) (𝓝 0) :=
      fun x hx ↦ (hv_out x hx).mono_left (nhdsWithin_mono x hΩout_le)
    obtain ⟨s₂, hs₂, hlo⟩ := exists_outer_collar_lt hr₁ hr₁₀ ht_pos hv_out_r
    let u_t : W1p volume Ω_out 2 := t⁻¹ • (w_r - W1p.posPartAbove (by norm_num) ht_pos.le w_r)
    have hEn : energyFormH1 a 0 0 w_r (w_r - W1p.posPartAbove (by norm_num) ht_pos.le w_r) =
        t * (2 * Real.pi) := by
      rw [← hv_flux]
      exact energyFormH1_trunc_eq_fluxAt hr₁ hr₁₀ hVout_open hKout_V hell_Vout ha_Vout
        (hv_cd.mono hΩout_le) hwr_v hwr_g hwr_harm (fun y hy ↦ hv_div y (hΩout_le hy))
        hs₁ hs₂ ht_pos hhi hlo hv_out_r ⟨by linarith, by linarith⟩
    have hE_ut : energyFormH1 a 0 0 u_t u_t = 2 * Real.pi / t := by
      have hgrad_min : (W1p.gradient (w_r - W1p.posPartAbove (by norm_num) ht_pos.le w_r) : P2 → P2) =ᵐ[volume.restrict (Ω_out : Set P2)]
          fun x ↦ if v x < t then ∇ v x else 0 := by
        have hsb : (W1p.gradient (w_r - W1p.posPartAbove (by norm_num) ht_pos.le w_r) : P2 → P2) =ᵐ[volume.restrict (Ω_out : Set P2)]
            (W1p.gradient w_r : P2 → P2) - (W1p.gradient (W1p.posPartAbove (by norm_num) ht_pos.le w_r) : P2 → P2) := by
          simpa only [← W1p.gradientL_apply, map_sub] using
            Lp.coeFn_sub (W1p.gradient w_r) (W1p.gradient (W1p.posPartAbove (by norm_num) ht_pos.le w_r))
        filter_upwards [hsb, W1p.gradient_posPartAbove_ae (by norm_num) ht_pos.le w_r,
          W1p.gradient_ae_eq_zero_on_level_set (by norm_num) w_r t, hwr_v, hwr_g] with x h1 hp hlev hvx hgx
        rw [h1, Pi.sub_apply, hp]; simp only [indicator_apply, mem_ofPred_eq, hvx, hgx]
        by_cases hlt : v x < t
        · rw [ite_eq_right (not_lt.mpr hlt.le), sub_zero, ite_eq_left hlt]
        · by_cases hgt : t < v x
          · rw [ite_eq_left hgt, sub_self, ite_eq_right hlt]
          · have heq : v x = t := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            rw [ite_eq_right hgt, sub_zero, show ∇ v x = 0 by rw [← hgx]; exact hlev (by rw [hvx, heq]), ite_eq_right hlt]
      have hgrad_ut : (W1p.gradient u_t : P2 → P2) =ᵐ[volume.restrict (Ω_out : Set P2)]
          fun x ↦ t⁻¹ • (if v x < t then ∇ v x else 0) := by
        have hsm : (W1p.gradient u_t : P2 → P2) =ᵐ[volume.restrict (Ω_out : Set P2)]
            t⁻¹ • (W1p.gradient (w_r - W1p.posPartAbove (by norm_num) ht_pos.le w_r) : P2 → P2) := by
          dsimp only [u_t]; simpa only [← W1p.gradientL_apply, map_smul] using
            Lp.coeFn_smul t⁻¹ (W1p.gradient (w_r - W1p.posPartAbove (by norm_num) ht_pos.le w_r))
        filter_upwards [hsm, hgrad_min] with x h1 h2; rw [h1, Pi.smul_apply, h2]
      have hE_eq_pair : energyFormH1 a 0 0 u_t u_t =
          t⁻¹ ^ 2 * energyFormH1 a 0 0 w_r (w_r - W1p.posPartAbove (by norm_num) ht_pos.le w_r) := by
        rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hgrad_ut, hgrad_min, hwr_g] with x h1 h2 h3
        rw [h1, h2, h3]
        by_cases hlt : v x < t
        · rw [ite_eq_left hlt]
          simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
        · rw [ite_eq_right hlt]
          simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
      rw [hE_eq_pair, hEn]; field_simp [ht_pos.ne']
    have hcap_le : F_out ≤ 2 * Real.pi / t := by
      rw [← hE_ut]
      refine hdir_out u_t ?_
      classical
      let gd : P2 → ℝ := fun x ↦ if x ∈ (Ω_out : Set P2) then t⁻¹ * (v x - max (v x - t) 0) - g_cap x else 0
      refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) (isBounded_annulusOpen _ _) (g := gd) ?_ ?_ ?_
      · intro x hx
        by_cases hxΩ : x ∈ (Ω_out : Set P2)
        · have hv_ca : ContinuousAt v x := hv_cd.continuousOn.continuousAt ((annulusOpen ε r₀).isOpen.mem_nhds (hΩout_le hxΩ))
          have hgc_ca : ContinuousAt g_cap x := hgc_cd.continuousOn.continuousAt (Ω_out.isOpen.mem_nhds hxΩ)
          have hmax_ca : ContinuousAt (fun y ↦ max (v y - t) 0) x := (hv_ca.sub continuousAt_const).max continuousAt_const
          have hc : ContinuousAt (fun y ↦ t⁻¹ * (v y - max (v y - t) 0) - g_cap y) x :=
            ((hv_ca.sub hmax_ca).const_mul t⁻¹).sub hgc_ca
          exact (ContinuousAt.congr hc (Filter.eventually_of_mem (Ω_out.isOpen.mem_nhds hxΩ) fun y hy ↦ (ite_eq_left hy).symm)).continuousWithinAt
        · have hxfr : x ∈ frontier (Ω_out : Set P2) := ⟨hx, fun hi ↦ hxΩ (interior_subset hi)⟩
          rw [ContinuousWithinAt, show gd x = 0 from ite_eq_right hxΩ]
          refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
          rw [eventually_nhdsWithin_iff]
          rcases frontier_annulusOpen_subset hr₁.le hxfr with h1 | h2
          · have hn : ‖x‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using h1
            have hnhds : {y : P2 | ‖y‖ < s₁} ∈ 𝓝 x :=
              isOpen_lt continuous_norm continuous_const |>.mem_nhds (by change ‖x‖ < s₁; rw [hn]; exact hs₁.1)
            have hgc_t := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp (hgc_in x h1) δ hδ)
            filter_upwards [hnhds, hgc_t] with y hy_s hyg _
            dsimp only [gd]; split_ifs with hyΩ
            · have hgt_y : t < v y := hhi y hyΩ hy_s.le
              rw [max_eq_left (by linarith), show t⁻¹ * (v y - (v y - t)) = 1 by field_simp [ht_pos.ne']; ring]
              have := hyg hyΩ; rw [Real.dist_eq] at this ⊢; simpa [abs_sub_comm] using this
            · simpa [Real.dist_eq] using hδ
          · have hn : ‖x‖ = r₀ := by simpa [Metric.mem_sphere, dist_zero_right] using h2
            have hnhds : {y : P2 | s₂ < ‖y‖} ∈ 𝓝 x :=
              isOpen_lt continuous_const continuous_norm |>.mem_nhds (by change s₂ < ‖x‖; rw [hn]; exact hs₂.2)
            have hvt := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp (hv_out_r x h2) (t * δ / 2) (by positivity))
            have hgt := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp (hgc_out x h2) (δ / 2) (half_pos hδ))
            filter_upwards [hnhds, hvt, hgt] with y hy_s hyv hyg _
            dsimp only [gd]; split_ifs with hyΩ
            · have hlt_y : v y < t := hlo y hyΩ hy_s.le
              rw [max_eq_right (by linarith), sub_zero]
              have h1' := hyv hyΩ; have h2' := hyg hyΩ
              rw [Real.dist_eq, sub_zero] at h1' h2' ⊢
              have htv : |t⁻¹ * v y| < δ / 2 := by
                rw [abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
                calc t⁻¹ * |v y| < t⁻¹ * (t * δ / 2) := mul_lt_mul_of_pos_left h1' (inv_pos.mpr ht_pos)
                  _ = δ / 2 := by field_simp [ht_pos.ne']
              calc |t⁻¹ * v y - g_cap y| ≤ |t⁻¹ * v y| + |g_cap y| := abs_sub _ _
                _ < δ / 2 + δ / 2 := add_lt_add htv h2'
                _ = δ := add_halves δ
            · simpa [Real.dist_eq] using hδ
      · intro x hx; exact ite_eq_right fun h ↦ hx.2 (Ω_out.isOpen.interior_eq.symm ▸ h)
      · filter_upwards [W1p.value_sub_ae u_t w_cap,
          W1p.value_smul_ae t⁻¹ (w_r - W1p.posPartAbove (by norm_num) ht_pos.le w_r),
          W1p.value_sub_ae w_r (W1p.posPartAbove (by norm_num) ht_pos.le w_r),
          W1p.value_posPartAbove_ae (by norm_num) ht_pos.le w_r,
          hwr_v, hwgc, ae_restrict_mem Ω_out.isOpen.measurableSet] with x h1 h2 h3 h4 h5 h6 hxΩ
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, h6]
        exact (ite_eq_left hxΩ).symm
    have hmul : F_out * t ≤ 2 * Real.pi := (le_div_iff₀ ht_pos).mp hcap_le
    have : t ≤ 2 * Real.pi / F_out := (le_div_iff₀ hFout_pos).mpr (by linarith)
    linarith
  have hx_le : v x_min ≤ 2 * Real.pi / F_out := hc_eq ▸ hc_le
  have hsub_s : annulusOpen (r₁ / 2) ((r₁ + r₀) / 2) ≤ annulusOpen ε r₀ := fun y hy ↦ mem_annulusOpen.mpr
    ⟨hεr.trans (mem_annulusOpen.mp hy).1, (mem_annulusOpen.mp hy).2.trans (by linarith)⟩
  intro x hx
  calc v x ≤ H₁ * v x_min := hH₁ (W1p.restrictL hsub_s w_v) v (hv_cd.continuousOn.mono hsub_s)
        (by filter_upwards [W1p.value_restrictL_ae hsub_s w_v,
              ae_restrict_of_ae_restrict_of_subset hsub_s hwv] with y h1 h2; rw [h1, h2])
        (fun φ ↦ by
          rw [energyFormH1_restrictL_eq_setIntegral hsub_s (f := 0) (fun ψ ↦ by rw [hwv_harm ψ]; simp) φ]
          simp only [Pi.zero_apply, zero_mul, integral_zero])
        (fun y hy ↦ hv_nn y (hsub_s hy)) x_min hx_min x hx
    _ ≤ H₁ * (2 * Real.pi / F_out) := mul_le_mul_of_nonneg_left hx_le (by linarith)

/-- Step 3b (isolated): uniform lower bound `∃ x ∈ sphere 0 r₁, 2π / E_η ≤ v x`. -/
private lemma annulus_sphere_lb
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {V_out V_n : Set P2} {lam_out Lam_out lam_n Lam_n : ℝ}
    {ε r₁ r₀ M E_η : ℝ} {η_r : ℝ → ℝ}
    (hε : 0 < ε) (hεr : ε < r₁) (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (_hVout_open : IsOpen V_out) (hKout_V : closedBall (0 : P2) r₀ \ ball (0 : P2) r₁ ⊆ V_out)
    (hell_Vout : UniformlyEllipticOn V_out a lam_out Lam_out)
    (ha_Vout : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) V_out)
    (ha_symm_out : ∀ x ∈ (annulusOpen r₁ r₀ : Set P2), (a x).IsSymm)
    (hVn_open : IsOpen V_n) (hKn_V : closedBall (0 : P2) r₀ \ ball (0 : P2) ε ⊆ V_n)
    (hell_Vn : UniformlyEllipticOn V_n a lam_n Lam_n)
    (ha_Vn : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) V_n)
    (hr₁_eq : r₁ = 1 / 4) (hr₀_eq : r₀ = 1 / 2)
    (hη_r_cd : ContDiff ℝ ∞ η_r)
    (hη_r_one : ∀ r ≤ (5 / 16 : ℝ), η_r r = 1)
    (hη_r_zero : ∀ r, (7 / 16 : ℝ) ≤ r → η_r r = 0)
    (hE_η_pos : 0 < E_η)
    (hE_η_eq : E_η = ∫ x in (annulusOpen r₁ r₀ : Set P2),
      matrixBilinearForm (a x) (∇ (fun y : P2 ↦ η_r ‖y‖) x) (∇ (fun y : P2 ↦ η_r ‖y‖) x))
    {w_v : W1p volume (annulusOpen ε r₀) 2} {v : P2 → ℝ}
    (hM_gt : 2 * Real.pi / E_η < M)
    (hv_cd : ContDiffOn ℝ ∞ v (annulusOpen ε r₀ : Set P2))
    (hwv : (W1p.value w_v : P2 → ℝ) =ᵐ[volume.restrict (annulusOpen ε r₀ : Set P2)] v)
    (hwv_grad : (W1p.gradient w_v : P2 → P2) =ᵐ[volume.restrict (annulusOpen ε r₀ : Set P2)] ∇ v)
    (hwv_harm : ∀ φ : W1p0 volume (annulusOpen ε r₀) 2,
      energyFormH1 a 0 0 w_v (φ : W1p volume (annulusOpen ε r₀) 2) = 0)
    (hv_div : ∀ x ∈ (annulusOpen ε r₀ : Set P2), varDivGrad a v x = 0)
    (hv_nn : ∀ x ∈ (annulusOpen ε r₀ : Set P2), 0 ≤ v x)
    (hv_in : ∀ x ∈ Metric.sphere (0 : P2) ε, Tendsto v (𝓝[(annulusOpen ε r₀ : Set P2)] x) (𝓝 M))
    (hv_out : ∀ x ∈ Metric.sphere (0 : P2) r₀, Tendsto v (𝓝[(annulusOpen ε r₀ : Set P2)] x) (𝓝 0))
    (hv_flux : ∀ ρ ∈ Ioo ε r₀, fluxAt a v ρ = 2 * Real.pi) :
    ∃ x ∈ Metric.sphere (0 : P2) r₁, 2 * Real.pi / E_η ≤ v x := by
  let Ω_n : TopologicalSpace.Opens P2 := annulusOpen ε r₀
  let Ω_out : TopologicalSpace.Opens P2 := annulusOpen r₁ r₀
  have hΩout_le : Ω_out ≤ Ω_n := fun y hy ↦ mem_annulusOpen.mpr ⟨hεr.trans (mem_annulusOpen.mp hy).1, (mem_annulusOpen.mp hy).2⟩
  let η_P2 : P2 → ℝ := fun x ↦ η_r ‖x‖
  by_contra hno; push Not at hno
  have hS1_ne : (Metric.sphere (0 : P2) r₁).Nonempty := ⟨r₁ • p2E0, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr₁.le, p2_norm_e0, mul_one]⟩
  have hv_cont_S1 : ContinuousOn v (Metric.sphere (0 : P2) r₁) :=
    hv_cd.continuousOn.mono fun x hx ↦ by
      have hxn : ‖x‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      exact mem_annulusOpen.mpr ⟨by rw [hxn]; exact hεr, by rw [hxn]; exact hr₁₀⟩
  obtain ⟨x_max, hx_max, hx_max_eq⟩ := (isCompact_sphere (0 : P2) r₁).exists_isMaxOn hS1_ne hv_cont_S1
  let T_n : ℝ := v x_max
  have hTn_nn : 0 ≤ T_n := hv_nn x_max (by
    have hxn : ‖x_max‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using hx_max
    exact mem_annulusOpen.mpr ⟨by rw [hxn]; exact hεr, by rw [hxn]; exact hr₁₀⟩)
  have hTn_lt : T_n < 2 * Real.pi / E_η := hno x_max hx_max
  let t : ℝ := (T_n + 2 * Real.pi / E_η) / 2
  have ht_pos : 0 < t := by have : 0 < 2 * Real.pi / E_η := div_pos (by positivity) hE_η_pos; dsimp only [t]; linarith
  have ht_gt_T : T_n < t := by dsimp only [t]; linarith
  have ht_lt_E : t < 2 * Real.pi / E_η := by dsimp only [t]; linarith
  have ht_lt_M : t < M := ht_lt_E.trans hM_gt
  obtain ⟨s₁, hs₁, hhi⟩ := exists_inner_collar_gt hε hεr ht_lt_M hv_in
  have hΩout_sub : (Ω_out : Set P2) ⊆ V_out := fun y hy ↦ hKout_V
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hy).2.le,
     by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hy).1.le⟩
  have hΩout_meas : AEStronglyMeasurable a (volume.restrict (Ω_out : Set P2)) :=
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (ha_Vout i j).continuousOn.mono hΩout_sub).aestronglyMeasurable
      Ω_out.isOpen.measurableSet
  have hΩout_ell : UniformlyEllipticOn (Ω_out : Set P2) a lam_out Lam_out := hell_Vout.mono_set hΩout_sub
  -- Strict bound `v y < t` on ALL of `Ω_out` via weak max principle against `t' := (T_n + t) / 2`.
  have hv_lt_t_out : ∀ y ∈ (Ω_out : Set P2), v y < t := by
    let t' : ℝ := (T_n + t) / 2
    have ht'_gt : T_n < t' := by dsimp only [t']; linarith
    have ht'_lt : t' < t := by dsimp only [t']; linarith
    have hle_t' : ∀ᵐ z ∂volume.restrict (Ω_out : Set P2), v z ≤ t' := by
      let w_r : W1p volume Ω_out 2 := W1p.restrictL hΩout_le w_v
      have hwr_v : (W1p.value w_r : P2 → ℝ) =ᵐ[volume.restrict (Ω_out : Set P2)] v := by
        filter_upwards [W1p.value_restrictL_ae hΩout_le w_v,
          ae_restrict_of_ae_restrict_of_subset hΩout_le hwv] with z h1 h2; rw [h1, h2]
      let w_t' : W1p volume Ω_out 2 := w1pOfContDiffOn (isBounded_annulusOpen r₁ r₀) isOpen_univ
        (subset_univ _) (contDiffOn_const (c := t'))
      have hwt'_v : (W1p.value w_t' : P2 → ℝ) =ᵐ[volume.restrict (Ω_out : Set P2)] fun _ ↦ t' :=
        w1pOfContDiffOn_value_ae _ _ _ _
      have hwt'_g : (W1p.gradient w_t' : P2 → P2) =ᵐ[volume.restrict (Ω_out : Set P2)] 0 := by
        filter_upwards [w1pOfContDiffOn_gradient_ae (isBounded_annulusOpen r₁ r₀) isOpen_univ
          (subset_univ _) (contDiffOn_const (c := t'))] with z hz; rw [hz]; simp [gradient]
      have hpos_mem : W1p.posPart (by norm_num) (w_r - w_t') ∈ w1p0Submodule volume Ω_out 2 := by
        classical
        let gp : P2 → ℝ := fun z ↦ if z ∈ (Ω_out : Set P2) then max (v z - t') 0 else 0
        refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) (isBounded_annulusOpen r₁ r₀) (g := gp) ?_ ?_ ?_
        · intro z hz
          by_cases hzΩ : z ∈ (Ω_out : Set P2)
          · have hv_ca := hv_cd.continuousOn.continuousAt (Ω_n.isOpen.mem_nhds (hΩout_le hzΩ))
            exact (ContinuousAt.congr ((hv_ca.sub continuousAt_const).max continuousAt_const)
              (Filter.eventually_of_mem (Ω_out.isOpen.mem_nhds hzΩ) fun u hu ↦ (ite_eq_left hu).symm)).continuousWithinAt
          · have hzfr : z ∈ frontier (Ω_out : Set P2) := ⟨hz, fun hi ↦ hzΩ (interior_subset hi)⟩
            rw [ContinuousWithinAt, show gp z = 0 from ite_eq_right hzΩ]
            refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
            rw [eventually_nhdsWithin_iff]
            rcases frontier_annulusOpen_subset hr₁.le hzfr with h1 | h2
            · have hzn : ‖z‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using h1
              have hz_in : z ∈ (Ω_n : Set P2) := mem_annulusOpen.mpr ⟨by rw [hzn]; exact hεr, by rw [hzn]; exact hr₁₀⟩
              have hgap : 0 < t' - v z := sub_pos.mpr ((hx_max_eq h1).trans_lt ht'_gt)
              have hvt := Metric.tendsto_nhds.mp (hv_cd.continuousOn.continuousAt (Ω_n.isOpen.mem_nhds hz_in)).tendsto (t' - v z) hgap
              filter_upwards [hvt] with u hu _
              dsimp only [gp]; split_ifs with huΩ
              · rw [Real.dist_eq] at hu; rw [max_eq_right (by linarith [(abs_lt.mp hu).2]), dist_self]; exact hδ
              · simpa [Real.dist_eq] using hδ
            · have hvt := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp
                ((hv_out z h2).mono_left (nhdsWithin_mono z hΩout_le)) t' (by linarith))
              filter_upwards [hvt] with u hu _
              dsimp only [gp]; split_ifs with huΩ
              · have h1' := hu huΩ; rw [Real.dist_eq, sub_zero] at h1'
                rw [max_eq_right (by linarith [(abs_lt.mp h1').2]), dist_self]; exact hδ
              · simpa [Real.dist_eq] using hδ
        · intro z hz; exact ite_eq_right fun h ↦ hz.2 (Ω_out.isOpen.interior_eq.symm ▸ h)
        · filter_upwards [W1p.value_posPart (by norm_num) (w_r - w_t') ▸ Lp.coeFn_posPart (W1p.value (w_r - w_t')),
            W1p.value_sub_ae w_r w_t', hwr_v, hwt'_v, ae_restrict_mem Ω_out.isOpen.measurableSet] with z hp hs hv ht' hzΩ
          rw [hp, hs, Pi.sub_apply, hv, ht']; exact (ite_eq_left hzΩ).symm
      have hcomp := value_le_of_energyFormH1_le_local hΩout_ell hΩout_meas
        (fun z hz ↦ by rw [Metric.mem_ball, dist_zero_right]; exact (mem_annulusOpen.mp hz).2)
        (hr₁.trans hr₁₀) hpos_mem
        (fun φ _ ↦ by
          rw [energyFormH1_restrictL_eq_setIntegral hΩout_le (f := 0) (fun ψ ↦ by rw [hwv_harm ψ]; simp) φ,
            energyFormH1_zero_zero_eq_setIntegral]
          simp only [Pi.zero_apply, zero_mul, integral_zero]
          have h0 : ∫ x in (Ω_out : Set P2), matrixBilinearForm (a x) (W1p.gradient (φ : W1p volume Ω_out 2) x) (W1p.gradient w_t' x) = 0 := by
            refine integral_eq_zero_of_ae ?_; filter_upwards [hwt'_g] with z hz; rw [hz]; simp
          rw [h0])
      filter_upwards [hcomp, hwr_v, hwt'_v] with z h1 h2 h3; rw [h2, h3] at h1; exact h1
    intro y hy
    have hy_le_t' : v y ≤ t' := by
      by_contra hlt'; push Not at hlt'
      have hopen : IsOpen ((Ω_out : Set P2) ∩ {z | t' < v z}) :=
        (hv_cd.continuousOn.mono hΩout_le).isOpen_inter_preimage Ω_out.isOpen isOpen_Ioi
      have hpos : 0 < volume.restrict (Ω_out : Set P2) {z | t' < v z} := by
        rw [Measure.restrict_apply' Ω_out.isOpen.measurableSet, inter_comm]; exact hopen.measure_pos volume ⟨y, hy, hlt'⟩
      have hzero : volume.restrict (Ω_out : Set P2) {z | t' < v z} = 0 := by
        have h : ∀ᵐ z ∂volume.restrict (Ω_out : Set P2), ¬ t' < v z := hle_t'.mono fun _ hz ↦ not_lt.mpr hz
        simpa [ae_iff] using h
      exact hpos.ne' hzero
    linarith
  have hs₁_mid : s₁ ∈ Ioo ε ((ε + r₀) / 2) := ⟨hs₁.1, hs₁.2.trans (by subst hr₁_eq hr₀_eq; linarith)⟩
  have hs₂_mid : (3 / 8 : ℝ) ∈ Ioo ((ε + r₀) / 2) r₀ := ⟨by subst hr₁_eq hr₀_eq; linarith, by subst hr₀_eq; norm_num⟩
  have hlo : ∀ y ∈ (Ω_n : Set P2), (3 / 8 : ℝ) ≤ ‖y‖ → v y < t := fun y hy hyn ↦
    hv_lt_t_out y (mem_annulusOpen.mpr ⟨by subst hr₁_eq; linarith, (mem_annulusOpen.mp hy).2⟩)
  have hEn : energyFormH1 a 0 0 w_v (w_v - W1p.posPartAbove (by norm_num) ht_pos.le w_v) = t * (2 * Real.pi) := by
    rw [← hv_flux ((r₁ + r₀) / 2) ⟨by linarith, by linarith⟩]
    exact energyFormH1_trunc_eq_fluxAt hε (hεr.trans hr₁₀) hVn_open hKn_V hell_Vn ha_Vn hv_cd
      hwv hwv_grad hwv_harm hv_div hs₁_mid hs₂_mid ht_pos hhi hlo hv_out ⟨by linarith, by linarith⟩
  have hE_out_le : ∫ y in (Ω_out : Set P2), matrixBilinearForm (a y) (∇ v y) (∇ v y) ≤ t * (2 * Real.pi) := by
    let u_min : W1p volume Ω_n 2 := w_v - W1p.posPartAbove (by norm_num) ht_pos.le w_v
    have hgrad_min : (W1p.gradient u_min : P2 → P2) =ᵐ[volume.restrict (Ω_n : Set P2)]
        fun y ↦ if v y < t then ∇ v y else 0 := by
      have hsb : (W1p.gradient u_min : P2 → P2) =ᵐ[volume.restrict (Ω_n : Set P2)]
          (W1p.gradient w_v : P2 → P2) - (W1p.gradient (W1p.posPartAbove (by norm_num) ht_pos.le w_v) : P2 → P2) := by
        dsimp only [u_min]; simpa only [← W1p.gradientL_apply, map_sub] using
          Lp.coeFn_sub (W1p.gradient w_v) (W1p.gradient (W1p.posPartAbove (by norm_num) ht_pos.le w_v))
      filter_upwards [hsb, W1p.gradient_posPartAbove_ae (by norm_num) ht_pos.le w_v,
        W1p.gradient_ae_eq_zero_on_level_set (by norm_num) w_v t, hwv, hwv_grad] with y h1 hp hlev hvy hgy
      rw [h1, Pi.sub_apply, hp]; simp only [indicator_apply, mem_ofPred_eq, hvy, hgy]
      by_cases hlt : v y < t
      · rw [ite_eq_right (not_lt.mpr hlt.le), sub_zero, ite_eq_left hlt]
      · by_cases hgt : t < v y
        · rw [ite_eq_left hgt, sub_self, ite_eq_right hlt]
        · have heq : v y = t := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          rw [ite_eq_right hgt, sub_zero, show ∇ v y = 0 by rw [← hgy]; exact hlev (by rw [hvy, heq]), ite_eq_right hlt]
    have hE_eq_n : ∫ y in (Ω_n : Set P2), matrixBilinearForm (a y) (W1p.gradient u_min y) (W1p.gradient u_min y) =
        t * (2 * Real.pi) := by
      rw [← energyFormH1_zero_zero_eq_setIntegral, ← hEn, energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
      refine integral_congr_ae ?_; filter_upwards [hgrad_min, hwv_grad] with y h1 h2
      rw [h1, h2]; by_cases hlt : v y < t
      · rw [ite_eq_left hlt]
      · rw [ite_eq_right hlt]; simp
    have hΩn_sub : (Ω_n : Set P2) ⊆ V_n := fun y hy ↦ hKn_V
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hy).2.le,
       by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hy).1.le⟩
    have hΩn_ell : UniformlyEllipticOn (Ω_n : Set P2) a lam_n Lam_n := hell_Vn.mono_set hΩn_sub
    have hint_n : IntegrableOn (fun y ↦ matrixBilinearForm (a y) (W1p.gradient u_min y) (W1p.gradient u_min y))
        (Ω_n : Set P2) volume := by
      have hgl2 : IntegrableOn (fun y ↦ ‖W1p.gradient u_min y‖ ^ 2) (Ω_n : Set P2) volume :=
        (Lp.memLp (W1p.gradient u_min)).norm.integrable_sq
      have hm_a (i j : Fin 2) : AEStronglyMeasurable (fun y ↦ a y i j) (volume.restrict (Ω_n : Set P2)) :=
        ((ha_Vn i j).continuousOn.mono hΩn_sub).aestronglyMeasurable Ω_n.isOpen.measurableSet
      have hm_g (i : Fin 2) : AEStronglyMeasurable (fun y ↦ (W1p.gradient u_min y) i) (volume.restrict (Ω_n : Set P2)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient u_min))
      have ht (i j : Fin 2) : AEStronglyMeasurable (fun y ↦ (W1p.gradient u_min y) i * a y i j * (W1p.gradient u_min y) j)
          (volume.restrict (Ω_n : Set P2)) := ((hm_g i).mul (hm_a i j)).mul (hm_g j)
      have hmq : AEStronglyMeasurable (fun y ↦ matrixBilinearForm (a y) (W1p.gradient u_min y) (W1p.gradient u_min y))
          (volume.restrict (Ω_n : Set P2)) :=
        (((ht 0 0).add (ht 0 1)).add ((ht 1 0).add (ht 1 1))).congr (Eventually.of_forall fun y ↦ by
          simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.add_apply]; ring)
      refine (hgl2.const_mul Lam_n).mono' hmq ?_
      filter_upwards [ae_restrict_mem Ω_n.isOpen.measurableSet] with y hy
      have hnn : 0 ≤ matrixBilinearForm (a y) (W1p.gradient u_min y) (W1p.gradient u_min y) := by
        have h1 := hΩn_ell.lower_bound hy (W1p.gradient u_min y); rw [Matrix.toQuadraticForm'_apply] at h1
        exact (mul_nonneg hΩn_ell.pos.le (sq_nonneg _)).trans (by simpa [matrixBilinearForm_apply] using h1)
      rw [Real.norm_of_nonneg hnn]
      have hb := hΩn_ell.upper_bound hy (W1p.gradient u_min y) (W1p.gradient u_min y)
      calc matrixBilinearForm (a y) (W1p.gradient u_min y) (W1p.gradient u_min y)
          ≤ |matrixBilinearForm (a y) (W1p.gradient u_min y) (W1p.gradient u_min y)| := le_abs_self _
        _ ≤ Lam_n * ‖W1p.gradient u_min y‖ * ‖W1p.gradient u_min y‖ := by simpa [matrixBilinearForm_apply] using hb
        _ = Lam_n * ‖W1p.gradient u_min y‖ ^ 2 := by ring
    have hnn_n : ∀ᵐ y ∂volume.restrict (Ω_n : Set P2),
        0 ≤ matrixBilinearForm (a y) (W1p.gradient u_min y) (W1p.gradient u_min y) := by
      filter_upwards [ae_restrict_mem Ω_n.isOpen.measurableSet] with y hy
      have h1 := hΩn_ell.lower_bound hy (W1p.gradient u_min y); rw [Matrix.toQuadraticForm'_apply] at h1
      exact (mul_nonneg hΩn_ell.pos.le (sq_nonneg _)).trans (by simpa [matrixBilinearForm_apply] using h1)
    have hcongr_out : ∫ y in (Ω_out : Set P2), matrixBilinearForm (a y) (∇ v y) (∇ v y) =
        ∫ y in (Ω_out : Set P2), matrixBilinearForm (a y) (W1p.gradient u_min y) (W1p.gradient u_min y) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩout_le hgrad_min,
        ae_restrict_mem Ω_out.isOpen.measurableSet] with y h1 hy
      rw [h1, ite_eq_left (hv_lt_t_out y hy)]
    rw [hcongr_out]
    exact (setIntegral_mono_set hint_n hnn_n (Eventually.of_forall hΩout_le)).trans_eq hE_eq_n
  have hfl_int : ∫ y in (Ω_out : Set P2), matrixBilinearForm (a y) (∇ η_P2 y) (∇ v y) = 2 * Real.pi := by
    have h1 := setIntegral_radial_mul_fluxAt hr₁ hr₁₀ (a := a) (g := v) (η := η_r)
      (fun i j ↦ ((ha_Vout i j).of_le (by simp)).mono hΩout_sub)
      ((hv_cd.of_le (by simp)).mono hΩout_le)
      (fun y hy ↦ hv_div y (hΩout_le hy)) (hη_r_cd.of_le (by simp))
      (ρ := 3 / 8) (by subst hr₁_eq hr₀_eq; norm_num) (s₁ := 5 / 16) (s₂ := 7 / 16)
      (by subst hr₁_eq; norm_num) (by norm_num) (by subst hr₀_eq; norm_num)
      (fun r hr ↦ by rw [hη_r_one r hr, hη_r_one (5 / 16) le_rfl])
      (fun r hr ↦ by rw [hη_r_zero r hr, hη_r_zero (7 / 16) le_rfl])
    rw [h1, hη_r_one (5 / 16) le_rfl, hη_r_zero (7 / 16) le_rfl, sub_zero, one_mul,
      hv_flux (3 / 8) ⟨hεr.trans (by subst hr₁_eq; norm_num), by subst hr₀_eq; norm_num⟩]
  have hη_l2 : IntegrableOn (fun y ↦ ‖∇ η_P2 y‖ ^ 2) (Ω_out : Set P2) volume := by
    have hcl_sub : closure (Ω_out : Set P2) ⊆ (annulusOpen (r₁ / 2) (2 * r₀) : Set P2) := fun y hy ↦ by
      have h1 := closure_annulusOpen_subset hr₁.le hy
      have hle : ‖y‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using h1.1
      have hge : r₁ ≤ ‖y‖ := by have := h1.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; exact this
      exact mem_annulusOpen.mpr ⟨by linarith, by linarith⟩
    have hη_big : ContDiffOn ℝ ∞ η_P2 (annulusOpen (r₁ / 2) (2 * r₀) : Set P2) := fun y hy ↦
      (hη_r_cd.contDiffAt.comp y (contDiffAt_norm ℝ (norm_pos_iff.mp ((half_pos hr₁).trans (mem_annulusOpen.mp hy).1)))).contDiffWithinAt
    let w_η := w1pOfContDiffOn (isBounded_annulusOpen r₁ r₀) (annulusOpen _ _).isOpen hcl_sub (hη_big.of_le (by simp))
    exact (integrable_congr (by filter_upwards [w1pOfContDiffOn_gradient_ae (isBounded_annulusOpen r₁ r₀) (annulusOpen _ _).isOpen hcl_sub (hη_big.of_le (by simp))] with y hy; rw [hy])).mp
      (Lp.memLp (W1p.gradient w_η)).norm.integrable_sq
  have hv_l2 : IntegrableOn (fun y ↦ ‖∇ v y‖ ^ 2) (Ω_out : Set P2) volume := by
    have hga : (W1p.gradient (W1p.restrictL hΩout_le w_v) : P2 → P2) =ᵐ[volume.restrict (Ω_out : Set P2)] ∇ v := by
      filter_upwards [W1p.gradient_restrictL_ae hΩout_le w_v,
        ae_restrict_of_ae_restrict_of_subset hΩout_le hwv_grad] with y h1 h2; rw [h1, h2]
    exact (integrable_congr (by filter_upwards [hga] with y hy; rw [hy])).mp
      (Lp.memLp (W1p.gradient (W1p.restrictL hΩout_le w_v))).norm.integrable_sq
  have hη_cont_g : ContinuousOn (∇ η_P2) (Ω_out : Set P2) :=
    continuousOn_gradient_p2 Ω_out.isOpen fun y hy ↦
      (hη_r_cd.contDiffAt.comp y (contDiffAt_norm ℝ (norm_pos_iff.mp (hr₁.trans (mem_annulusOpen.mp hy).1)))).contDiffWithinAt
  have hv_cont_g : ContinuousOn (∇ v) (Ω_out : Set P2) :=
    continuousOn_gradient_p2 Ω_out.isOpen (hv_cd.mono hΩout_le)
  have hint_mk (ξ η : P2 → P2)
      (hξm : AEStronglyMeasurable ξ (volume.restrict (Ω_out : Set P2)))
      (hηm : AEStronglyMeasurable η (volume.restrict (Ω_out : Set P2)))
      (hξl2 : IntegrableOn (fun y ↦ ‖ξ y‖ ^ 2) (Ω_out : Set P2) volume)
      (hηl2 : IntegrableOn (fun y ↦ ‖η y‖ ^ 2) (Ω_out : Set P2) volume) :
      IntegrableOn (fun y ↦ matrixBilinearForm (a y) (ξ y) (η y)) (Ω_out : Set P2) volume := by
    have hma (i j : Fin 2) : AEStronglyMeasurable (fun y ↦ a y i j) (volume.restrict (Ω_out : Set P2)) :=
      ((ha_Vout i j).continuousOn.mono hΩout_sub).aestronglyMeasurable Ω_out.isOpen.measurableSet
    have ht (i j : Fin 2) : AEStronglyMeasurable (fun y ↦ (ξ y) i * a y i j * (η y) j) (volume.restrict (Ω_out : Set P2)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hξm).mul (hma i j)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hηm)
    have hmq : AEStronglyMeasurable (fun y ↦ matrixBilinearForm (a y) (ξ y) (η y)) (volume.restrict (Ω_out : Set P2)) :=
      (((ht 0 0).add (ht 0 1)).add ((ht 1 0).add (ht 1 1))).congr (Eventually.of_forall fun y ↦ by
        simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.add_apply]; ring)
    refine ((hξl2.add hηl2).const_mul Lam_out).mono' hmq ?_
    filter_upwards [ae_restrict_mem Ω_out.isOpen.measurableSet] with y hy
    have hb := hΩout_ell.upper_bound hy (ξ y) (η y); rw [Real.norm_eq_abs]
    calc |matrixBilinearForm (a y) (ξ y) (η y)|
        ≤ Lam_out * ‖ξ y‖ * ‖η y‖ := by simpa [matrixBilinearForm_apply] using hb
      _ ≤ Lam_out * (‖ξ y‖ ^ 2 + ‖η y‖ ^ 2) := by
          have := sq_nonneg (‖ξ y‖ - ‖η y‖)
          nlinarith [hΩout_ell.upper_nonneg, norm_nonneg (ξ y), norm_nonneg (η y)]
  have hcs := setIntegral_matrixBilinearForm_sq_le ha_symm_out
    (fun y hy u ↦ by
      have h1 := hΩout_ell.lower_bound hy u; rw [Matrix.toQuadraticForm'_apply] at h1
      exact (mul_nonneg hΩout_ell.pos.le (sq_nonneg _)).trans (by simpa [matrixBilinearForm_apply] using h1))
    Ω_out.isOpen.measurableSet
    (hint_mk (∇ η_P2) (∇ η_P2) (hη_cont_g.aestronglyMeasurable Ω_out.isOpen.measurableSet)
      (hη_cont_g.aestronglyMeasurable Ω_out.isOpen.measurableSet) hη_l2 hη_l2)
    (hint_mk (∇ η_P2) (∇ v) (hη_cont_g.aestronglyMeasurable Ω_out.isOpen.measurableSet)
      (hv_cont_g.aestronglyMeasurable Ω_out.isOpen.measurableSet) hη_l2 hv_l2)
    (hint_mk (∇ v) (∇ v) (hv_cont_g.aestronglyMeasurable Ω_out.isOpen.measurableSet)
      (hv_cont_g.aestronglyMeasurable Ω_out.isOpen.measurableSet) hv_l2 hv_l2)
  rw [hfl_int, ← hE_η_eq] at hcs
  have hsq_le : (2 * Real.pi) ^ 2 ≤ E_η * (t * (2 * Real.pi)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hE_out_le hE_η_pos.le)
  have h2pi_le : 2 * Real.pi ≤ E_η * t := by nlinarith [Real.pi_pos]
  have hle_t : 2 * Real.pi / E_η ≤ t := (div_le_iff₀ hE_η_pos).mpr (by linarith)
  linarith

/-- Step 3c (isolated): outer cap comparison `v x ≤ K₁ * g_cap x` on `annulusOpen r₁ r₀`. -/
private lemma annulus_outer_le
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {V_out : Set P2} {lam_out Lam_out : ℝ}
    {ε r₁ r₀ K₁ : ℝ}
    (hεr : ε < r₁) (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hKout_V : closedBall (0 : P2) r₀ \ ball (0 : P2) r₁ ⊆ V_out)
    (hell_Vout : UniformlyEllipticOn V_out a lam_out Lam_out)
    (ha_Vout : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) V_out)
    {w_cap : W1p volume (annulusOpen r₁ r₀) 2} {g_cap : P2 → ℝ}
    (hgc_cd : ContDiffOn ℝ ∞ g_cap (annulusOpen r₁ r₀ : Set P2))
    (hwgc : (W1p.value w_cap : P2 → ℝ) =ᵐ[volume.restrict (annulusOpen r₁ r₀ : Set P2)] g_cap)
    (hwcap_harm : ∀ φ : W1p0 volume (annulusOpen r₁ r₀) 2,
      energyFormH1 a 0 0 w_cap (φ : W1p volume (annulusOpen r₁ r₀) 2) = 0)
    (hgc_in : ∀ x ∈ Metric.sphere (0 : P2) r₁, Tendsto g_cap (𝓝[(annulusOpen r₁ r₀ : Set P2)] x) (𝓝 1))
    (hgc_out : ∀ x ∈ Metric.sphere (0 : P2) r₀, Tendsto g_cap (𝓝[(annulusOpen r₁ r₀ : Set P2)] x) (𝓝 0))
    {w_v : W1p volume (annulusOpen ε r₀) 2} {v : P2 → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (annulusOpen ε r₀ : Set P2))
    (hwv : (W1p.value w_v : P2 → ℝ) =ᵐ[volume.restrict (annulusOpen ε r₀ : Set P2)] v)
    (hwv_harm : ∀ φ : W1p0 volume (annulusOpen ε r₀) 2,
      energyFormH1 a 0 0 w_v (φ : W1p volume (annulusOpen ε r₀) 2) = 0)
    (hv_out : ∀ x ∈ Metric.sphere (0 : P2) r₀, Tendsto v (𝓝[(annulusOpen ε r₀ : Set P2)] x) (𝓝 0))
    (hS1_ub : ∀ x ∈ Metric.sphere (0 : P2) r₁, v x ≤ K₁) :
    ∀ x ∈ (annulusOpen r₁ r₀ : Set P2), v x ≤ K₁ * g_cap x := by
  let Ω_out : TopologicalSpace.Opens P2 := annulusOpen r₁ r₀
  have hΩout_le : Ω_out ≤ annulusOpen ε r₀ := fun y hy ↦ mem_annulusOpen.mpr ⟨hεr.trans (mem_annulusOpen.mp hy).1, (mem_annulusOpen.mp hy).2⟩
  have hΩout_sub : (Ω_out : Set P2) ⊆ V_out := fun y hy ↦ hKout_V
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hy).2.le,
     by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hy).1.le⟩
  have hΩout_meas : AEStronglyMeasurable a (volume.restrict (Ω_out : Set P2)) :=
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (ha_Vout i j).continuousOn.mono hΩout_sub).aestronglyMeasurable
      Ω_out.isOpen.measurableSet
  have hΩout_ell : UniformlyEllipticOn (Ω_out : Set P2) a lam_out Lam_out := hell_Vout.mono_set hΩout_sub
  have hcoeff_out := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) hΩout_ell.upper_nonneg hΩout_meas
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hy η ξ ↦ hΩout_ell.upper_bound hy η ξ)
    (beta := (0 : ℝ)) (fun _ _ ↦ by simp) (gamma := (0 : ℝ)) (fun _ _ ↦ by simp)
  let w_r : W1p volume Ω_out 2 := W1p.restrictL hΩout_le w_v
  have hwr_v : (W1p.value w_r : P2 → ℝ) =ᵐ[volume.restrict (Ω_out : Set P2)] v := by
    filter_upwards [W1p.value_restrictL_ae hΩout_le w_v,
      ae_restrict_of_ae_restrict_of_subset hΩout_le hwv] with y h1 h2; rw [h1, h2]
  have hpos_mem : W1p.posPart (by norm_num) (w_r - K₁ • w_cap) ∈ w1p0Submodule volume Ω_out 2 := by
    classical
    let gp : P2 → ℝ := fun y ↦ if y ∈ (Ω_out : Set P2) then max (v y - K₁ * g_cap y) 0 else 0
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) (isBounded_annulusOpen r₁ r₀) (g := gp) ?_ ?_ ?_
    · intro y hy
      by_cases hyΩ : y ∈ (Ω_out : Set P2)
      · have hv_ca := hv_cd.continuousOn.continuousAt ((annulusOpen ε r₀).isOpen.mem_nhds (hΩout_le hyΩ))
        have hgc_ca := ((continuousOn_const (c := K₁)).mul hgc_cd.continuousOn).continuousAt (Ω_out.isOpen.mem_nhds hyΩ)
        exact (ContinuousAt.congr ((hv_ca.sub hgc_ca).max continuousAt_const)
          (Filter.eventually_of_mem (Ω_out.isOpen.mem_nhds hyΩ) fun z hz ↦ (ite_eq_left hz).symm)).continuousWithinAt
      · have hyfr : y ∈ frontier (Ω_out : Set P2) := ⟨hy, fun hi ↦ hyΩ (interior_subset hi)⟩
        rw [ContinuousWithinAt, show gp y = 0 from ite_eq_right hyΩ]
        refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
        rw [eventually_nhdsWithin_iff]
        rcases frontier_annulusOpen_subset hr₁.le hyfr with h1 | h2
        · have hyn : ‖y‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using h1
          have hy_in : y ∈ (annulusOpen ε r₀ : Set P2) := mem_annulusOpen.mpr ⟨by rw [hyn]; exact hεr, by rw [hyn]; exact hr₁₀⟩
          have hvt := Metric.tendsto_nhds.mp (hv_cd.continuousOn.continuousAt ((annulusOpen ε r₀).isOpen.mem_nhds hy_in)).tendsto (δ / 2) (half_pos hδ)
          have hgt := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp ((hgc_in y h1).const_mul K₁) (δ / 2) (half_pos hδ))
          filter_upwards [hvt, hgt] with z hzv hzg _
          dsimp only [gp]; split_ifs with hzΩ
          · have hz1 := hzg hzΩ; rw [Real.dist_eq] at hzv hz1 ⊢
            have hv_le := hS1_ub y h1
            have hdiff : v z - K₁ * g_cap z < δ := by
              have := (abs_lt.mp hzv).2; have := (abs_lt.mp hz1).1; linarith
            simp only [sub_zero]; rw [abs_of_nonneg (le_max_right _ _)]; exact max_lt hdiff hδ
          · simpa [Real.dist_eq] using hδ
        · have hvt := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp
            ((hv_out y h2).mono_left (nhdsWithin_mono y hΩout_le)) (δ / 2) (half_pos hδ))
          have hgt := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp
            ((hgc_out y h2).const_mul K₁) (δ / 2) (half_pos hδ))
          filter_upwards [hvt, hgt] with z hzv hzg _
          dsimp only [gp]; split_ifs with hzΩ
          · have hz1 := hzv hzΩ; have hz2 := hzg hzΩ
            rw [Real.dist_eq, sub_zero] at hz1
            rw [Real.dist_eq, mul_zero, sub_zero] at hz2
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
            exact max_lt (by linarith only [(abs_lt.mp hz1).2, (abs_lt.mp hz2).1]) hδ
          · simpa [Real.dist_eq] using hδ
    · intro y hy; exact ite_eq_right fun h ↦ hy.2 (Ω_out.isOpen.interior_eq.symm ▸ h)
    · filter_upwards [W1p.value_posPart (by norm_num) (w_r - K₁ • w_cap) ▸ Lp.coeFn_posPart (W1p.value (w_r - K₁ • w_cap)),
        W1p.value_sub_ae w_r (K₁ • w_cap), W1p.value_smul_ae K₁ w_cap,
        hwr_v, hwgc, ae_restrict_mem Ω_out.isOpen.measurableSet] with y hp hs hsm hv hg hyΩ
      rw [hp, hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hv, hg]; exact (ite_eq_left hyΩ).symm
  have hae_le := value_le_of_energyFormH1_le_local hΩout_ell hΩout_meas
    (fun y hy ↦ by rw [Metric.mem_ball, dist_zero_right]; exact (mem_annulusOpen.mp hy).2)
    (hr₁.trans hr₁₀) hpos_mem
    (fun φ _ ↦ by
      rw [energyFormH1_restrictL_eq_setIntegral hΩout_le (f := 0) (fun ψ ↦ by rw [hwv_harm ψ]; simp) φ,
        ← energyFormH1L_apply hcoeff_out]
      simp only [Pi.zero_apply, zero_mul, integral_zero]
      change 0 ≤ (energyFormH1L hcoeff_out (K₁ • w_cap)) (φ : W1p volume Ω_out 2)
      rw [map_smul, smul_apply, smul_eq_mul, energyFormH1L_apply, hwcap_harm φ, mul_zero])
  have hae_v : ∀ᵐ y ∂volume.restrict (Ω_out : Set P2), v y ≤ K₁ * g_cap y := by
    filter_upwards [hae_le, hwr_v, W1p.value_smul_ae K₁ w_cap, hwgc] with y h1 h2 h3 h4
    rw [h2, h3, Pi.smul_apply, smul_eq_mul, h4] at h1; exact h1
  intro x hx
  by_contra hgt; push Not at hgt
  have hopen : IsOpen ((Ω_out : Set P2) ∩ {y | K₁ * g_cap y < v y}) := by
    have hcont_d : ContinuousOn (fun y ↦ v y - K₁ * g_cap y) (Ω_out : Set P2) :=
      (hv_cd.continuousOn.mono hΩout_le).sub (continuousOn_const.mul hgc_cd.continuousOn)
    have h := hcont_d.isOpen_inter_preimage Ω_out.isOpen (isOpen_Ioi (a := (0 : ℝ)))
    have heq : (Ω_out : Set P2) ∩ {y | K₁ * g_cap y < v y} =
        (Ω_out : Set P2) ∩ (fun y ↦ v y - K₁ * g_cap y) ⁻¹' Ioi 0 := by
      ext y; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, sub_pos]
    rw [heq]; exact h
  have hpos : 0 < volume.restrict (Ω_out : Set P2) {y | K₁ * g_cap y < v y} := by
    rw [Measure.restrict_apply' Ω_out.isOpen.measurableSet, inter_comm]
    exact hopen.measure_pos volume ⟨x, hx, hgt⟩
  have hzero : volume.restrict (Ω_out : Set P2) {y | K₁ * g_cap y < v y} = 0 := by
    have h : ∀ᵐ y ∂volume.restrict (Ω_out : Set P2), ¬ K₁ * g_cap y < v y := hae_v.mono fun _ hy ↦ not_lt.mpr hy
    simpa [ae_iff] using h
  exact hpos.ne' hzero

set_option maxHeartbeats 800000 in
/-- **Limit harmonic potential on the punctured disc `A(0, 1/2)`** for the pullback Hodge matrix
`a = hodgeMatrix f` of a smooth radial immersion `f` with quadratic area bound.
Produces a sequence of Dirichlet potentials `g_seq n` on `A(ε_seq n, 1/2)` with fluxes
`F_seq n → 0⁺`, normalized potentials `v_seq n = (2π / F_seq n) g_seq n`, and a smooth positive
`a`-harmonic limit `v` on `A(0, 1/2)` with constant flux `2π`, vanishing on `|x| = 1/2`, such
that `(v_seq, ∇ v_seq) → (v, ∇ v)` uniformly on every exhausting compact sub-annulus `K_k`. -/
public lemma exists_harmonic_potential_on_punctured_disc
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : P2 → E} {c : E} {r_end A₀ : ℝ}
    (hr_end : 0 < r_end) (hA₀ : 0 ≤ A₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (ball (0 : P2) 1 \ {0}))
    (hf_imm : ∀ x ∈ ball (0 : P2) 1 \ {0}, Injective (fderiv ℝ f x))
    (hf_rad : ∀ x ∈ ball (0 : P2) 1 \ {0}, ‖f x - c‖ = r_end * ‖x‖)
    (harea : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫⁻ x in ball (0 : P2) r \ {0}, ENNReal.ofReal (pbAreaDensity f x) ≤
        ENNReal.ofReal (A₀ * r ^ 2)) :
    let a := hodgeMatrix f
    let r₀ : ℝ := 1 / 2
    let r₁ : ℝ := 1 / 4
    let K : ℕ → Set P2 := fun k ↦
      closedBall (0 : P2) (r₀ - r₁ / ((k : ℝ) + 4)) \ ball (0 : P2) (r₁ / ((k : ℝ) + 2))
    ∃ (ε_seq : ℕ → ℝ) (g_seq : ℕ → P2 → ℝ) (F_seq : ℕ → ℝ) (v : P2 → ℝ),
      (∀ n, 0 < ε_seq n ∧ ε_seq n < r₁) ∧
      Tendsto ε_seq atTop (𝓝 0) ∧
      (∀ n, 0 < F_seq n) ∧
      Tendsto F_seq atTop (𝓝 0) ∧
      (∀ n, ContDiffOn ℝ ∞ (g_seq n) (annulusOpen (ε_seq n) r₀ : Set P2)) ∧
      (∀ n, ∀ x ∈ (annulusOpen (ε_seq n) r₀ : Set P2),
        varDivGrad a (g_seq n) x = 0 ∧ 0 ≤ g_seq n x ∧ g_seq n x ≤ 1) ∧
      (∀ n, ∀ x ∈ Metric.sphere (0 : P2) (ε_seq n),
        Tendsto (g_seq n) (𝓝[(annulusOpen (ε_seq n) r₀ : Set P2)] x) (𝓝 1)) ∧
      (∀ n, ∀ x ∈ Metric.sphere (0 : P2) r₀,
        Tendsto (g_seq n) (𝓝[(annulusOpen (ε_seq n) r₀ : Set P2)] x) (𝓝 0)) ∧
      (∀ n, ∀ ρ ∈ Ioo (ε_seq n) r₀, fluxAt a (g_seq n) ρ = F_seq n) ∧
      (∀ n, ∫ x in (annulusOpen (ε_seq n) r₀ : Set P2),
        matrixBilinearForm (a x) (∇ (g_seq n) x) (∇ (g_seq n) x) = F_seq n) ∧
      ContDiffOn ℝ ∞ v (annulusOpen 0 r₀ : Set P2) ∧
      (∀ x ∈ (annulusOpen 0 r₀ : Set P2), varDivGrad a v x = 0 ∧ 0 < v x) ∧
      (∀ ρ ∈ Ioo (0 : ℝ) r₀, fluxAt a v ρ = 2 * Real.pi) ∧
      (∀ x ∈ Metric.sphere (0 : P2) r₀,
        Tendsto v (𝓝[(annulusOpen 0 r₀ : Set P2)] x) (𝓝 0)) ∧
      (∀ k, TendstoUniformlyOn (fun n x ↦ (2 * Real.pi / F_seq n) * g_seq n x) v atTop (K k) ∧
        TendstoUniformlyOn (fun n x ↦ ∇ (fun y ↦ (2 * Real.pi / F_seq n) * g_seq n y) x)
          (∇ v) atTop (K k)) := by
  intro a r₀ r₁ K
  have ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) (ball (0 : P2) 1 \ {0}) :=
    (contDiffOn_pb_and_hodgeMatrix (isOpen_ball.sdiff isClosed_singleton) hf_smooth hf_imm).2.2.2.2.2
  have ha_symm : ∀ x ∈ ball (0 : P2) 1 \ {0}, (a x).IsSymm := fun x _ ↦ hodgeMatrix_isSymm f x
  have ha_ell_sub : ∀ {s₁ s₂ : ℝ}, 0 < s₁ → s₁ < s₂ → s₂ < 1 →
      ∃ (V : Set P2) (lam Lam : ℝ),
        IsOpen V ∧ V ⊆ ball (0 : P2) 1 \ {0} ∧
        closedBall (0 : P2) s₂ \ ball (0 : P2) s₁ ⊆ V ∧
        UniformlyEllipticOn V a lam Lam := by
    intro s₁ s₂ hs₁ hs₁₂ hs₂
    let V : Set P2 := annulusOpen (s₁ / 2) ((s₂ + 1) / 2)
    have hV_sub : V ⊆ ball (0 : P2) 1 \ {0} := fun x hx ↦ by
      have h1 := mem_annulusOpen.mp hx
      refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, fun h0 ↦ ?_⟩
      rw [mem_singleton_iff] at h0; rw [h0, norm_zero] at h1; linarith
    have hcl_sub : closure V ⊆ ball (0 : P2) 1 \ {0} := fun x hx ↦ by
      have h1 := closure_annulusOpen_subset (by linarith : 0 ≤ s₁ / 2) hx
      have hle : ‖x‖ ≤ (s₂ + 1) / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using h1.1
      have hge : s₁ / 2 ≤ ‖x‖ := by
        have := h1.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; exact this
      refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, fun h0 ↦ ?_⟩
      rw [mem_singleton_iff] at h0; rw [h0, norm_zero] at hge; linarith
    have hK_V : closedBall (0 : P2) s₂ \ ball (0 : P2) s₁ ⊆ V := fun x ⟨h1, h2⟩ ↦ by
      have hle : ‖x‖ ≤ s₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using h1
      have hge : s₁ ≤ ‖x‖ := by simp only [Metric.mem_ball, dist_zero_right, not_lt] at h2; exact h2
      exact mem_annulusOpen.mpr ⟨by linarith, by linarith⟩
    have hcl_cpt : IsCompact (closure V) :=
      (isCompact_closedBall (0 : P2) ((s₂ + 1) / 2)).of_isClosed_subset isClosed_closure
        ((closure_annulusOpen_subset (by linarith)).trans sdiff_subset)
    obtain ⟨lam, Lam, hell_cl⟩ :=
      exists_uniformlyEllipticOn_hodgeMatrix_of_isCompact
        (isOpen_ball.sdiff isClosed_singleton) hf_smooth hf_imm hcl_cpt hcl_sub
    exact ⟨V, lam, Lam, (annulusOpen _ _).isOpen, hV_sub, hK_V, hell_cl.mono_set subset_closure⟩
  -- Step 1: Build Dirichlet potentials `(w₀ n, g₀ n, F₀ n)` on `A(ε₀ n, r₀)`.
  let ε₀ : ℕ → ℝ := fun n ↦ r₁ / ((n : ℝ) + 4)
  have hε₀_pos : ∀ n, 0 < ε₀ n := fun n ↦ by dsimp only [ε₀, r₁]; positivity
  have hε₀_lt : ∀ n, ε₀ n < r₁ := fun n ↦ by
    dsimp only [ε₀, r₁]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hε₀_tendsto : Tendsto ε₀ atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)
    have h1' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
      h1.congr fun n ↦ by dsimp only [Function.comp_def]; push_cast; ring_nf
    simpa [ε₀, div_eq_mul_inv] using h1'.const_mul r₁
  have hpot_ex : ∀ n, ∃ (w : W1p volume (annulusOpen (ε₀ n) r₀) 2) (g : P2 → ℝ) (F : ℝ),
      ContDiffOn ℝ ∞ g (annulusOpen (ε₀ n) r₀ : Set P2) ∧
      (W1p.value w : P2 → ℝ) =ᵐ[volume.restrict (annulusOpen (ε₀ n) r₀ : Set P2)] g ∧
      (W1p.gradient w : P2 → P2) =ᵐ[volume.restrict (annulusOpen (ε₀ n) r₀ : Set P2)] ∇ g ∧
      (∀ v : W1p0 volume (annulusOpen (ε₀ n) r₀) 2,
        energyFormH1 a 0 0 w (v : W1p volume (annulusOpen (ε₀ n) r₀) 2) = 0) ∧
      (∀ x ∈ (annulusOpen (ε₀ n) r₀ : Set P2), varDivGrad a g x = 0) ∧
      (∀ x ∈ (annulusOpen (ε₀ n) r₀ : Set P2), 0 ≤ g x ∧ g x ≤ 1) ∧
      (∀ x ∈ Metric.sphere (0 : P2) (ε₀ n), Tendsto g (𝓝[(annulusOpen (ε₀ n) r₀ : Set P2)] x) (𝓝 1)) ∧
      (∀ x ∈ Metric.sphere (0 : P2) r₀, Tendsto g (𝓝[(annulusOpen (ε₀ n) r₀ : Set P2)] x) (𝓝 0)) ∧
      F = energyFormH1 a 0 0 w w ∧ 0 < F ∧
      (∀ ρ ∈ Ioo (ε₀ n) r₀, fluxAt a g ρ = F) ∧
      (∀ u : W1p volume (annulusOpen (ε₀ n) r₀) 2,
        u - w ∈ w1p0Submodule volume (annulusOpen (ε₀ n) r₀) 2 →
        F ≤ energyFormH1 a 0 0 u u) := by
    intro n
    obtain ⟨V, lam, Lam, hV_open, hV_sub, hK_V, hell_V⟩ :=
      ha_ell_sub (s₂ := r₀) (hε₀_pos n) ((hε₀_lt n).trans (by norm_num [r₀, r₁])) (by norm_num [r₀])
    exact exists_dirichletPotential_on_annulus (hε₀_pos n) ((hε₀_lt n).trans (by norm_num [r₀, r₁]))
      hV_open hK_V hell_V (fun x hx ↦ ha_symm x (hV_sub hx))
      (fun i j ↦ (ha_smooth i j).mono hV_sub)
  choose w₀ g₀ F₀ hg₀_cd hwg₀ hwg₀_grad hw₀_harm hg₀_div hg₀_bd hg₀_in hg₀_out
    hF₀_eq hF₀_pos hflux₀ hdir₀ using hpot_ex
  -- Step 2: `F₀ n → 0⁺` via `dyadic_log_capacity_le` and Dirichlet principle.
  let C_cap : ℝ := 8 * A₀ / (r_end ^ 2 * Real.log 2)
  have hF₀_le : ∀ n, F₀ n ≤ C_cap / Real.log (r₀ / ε₀ n) := by
    intro n
    let Ω_n := annulusOpen (ε₀ n) r₀
    let ψ : P2 → ℝ := fun x ↦ Real.log (r₀ / ‖x‖) / Real.log (r₀ / ε₀ n)
    have hεn : 0 < ε₀ n := hε₀_pos n
    have hεnr : ε₀ n < r₀ := (hε₀_lt n).trans (by norm_num [r₀, r₁])
    have hL_pos : 0 < Real.log (r₀ / ε₀ n) := Real.log_pos (by
      rw [one_lt_div hεn]; exact hεnr)
    have hψ_cd : ContDiffOn ℝ ∞ ψ (annulusOpen (ε₀ n / 2) (2 * r₀) : Set P2) := fun x hx ↦ by
      have hn_pos : 0 < ‖x‖ := (half_pos hεn).trans (mem_annulusOpen.mp hx).1
      exact (((contDiffWithinAt_const (c := r₀)).div
        ((contDiffAt_norm ℝ (norm_pos_iff.mp hn_pos)).contDiffWithinAt) hn_pos.ne').log
        (div_pos (by norm_num [r₀]) hn_pos).ne').div_const _
    have hcl_V : closure (Ω_n : Set P2) ⊆ (annulusOpen (ε₀ n / 2) (2 * r₀) : Set P2) := fun x hx ↦ by
      have h1 := closure_annulusOpen_subset hεn.le hx
      have hle : ‖x‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using h1.1
      have hge : ε₀ n ≤ ‖x‖ := by
        have := h1.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; exact this
      exact mem_annulusOpen.mpr ⟨by linarith, by linarith⟩
    let w_ψ : W1p volume Ω_n 2 :=
      w1pOfContDiffOn (isBounded_annulusOpen _ _) (annulusOpen _ _).isOpen hcl_V (hψ_cd.of_le (by simp))
    -- `w_ψ - w₀ n ∈ H¹₀(Ω_n)` because both equal `1` on `|x| = ε₀ n` and `0` on `|x| = r₀`.
    classical
    let g_diff : P2 → ℝ := fun x ↦ if x ∈ (Ω_n : Set P2) then ψ x - g₀ n x else 0
    have hdiff_mem : w_ψ - w₀ n ∈ w1p0Submodule volume Ω_n 2 := by
      refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) (isBounded_annulusOpen _ _) (g := g_diff) ?_ ?_ ?_
      · intro x hx
        by_cases hxΩ : x ∈ (Ω_n : Set P2)
        · have hc := ((hψ_cd.continuousOn.continuousAt ((annulusOpen _ _).isOpen.mem_nhds (hcl_V (subset_closure hxΩ)))).sub
            ((hg₀_cd n).continuousOn.continuousAt (Ω_n.isOpen.mem_nhds hxΩ)))
          exact (hc.congr (Filter.eventually_of_mem (Ω_n.isOpen.mem_nhds hxΩ) fun y hy ↦ (ite_eq_left hy).symm)).continuousWithinAt
        · have hxfr : x ∈ frontier (Ω_n : Set P2) := ⟨hx, fun hi ↦ hxΩ (interior_subset hi)⟩
          have hgx0 : g_diff x = 0 := ite_eq_right hxΩ
          rw [ContinuousWithinAt, hgx0]
          refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
          rw [eventually_nhdsWithin_iff]
          rcases frontier_annulusOpen_subset hεn.le hxfr with h1 | h2
          · have hn : ‖x‖ = ε₀ n := by simpa [Metric.mem_sphere, dist_zero_right] using h1
            have hψx : ψ x = 1 := by dsimp only [ψ]; rw [hn, div_self hL_pos.ne']
            have hψ_t := Metric.tendsto_nhds.mp (hψx ▸ (hψ_cd.continuousOn.continuousAt
              ((annulusOpen _ _).isOpen.mem_nhds (hcl_V hx))).tendsto) (δ / 2) (half_pos hδ)
            have hg_t := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp (hg₀_in n x h1) (δ / 2) (half_pos hδ))
            filter_upwards [hψ_t, hg_t] with y hyψ hyg _
            dsimp only [g_diff]; split_ifs with hyΩ
            · rw [Real.dist_eq] at hyψ hyg ⊢
              have := hyg hyΩ
              calc |ψ y - g₀ n y - 0| = |(ψ y - 1) - (g₀ n y - 1)| := by ring_nf
                _ ≤ |ψ y - 1| + |g₀ n y - 1| := abs_sub _ _
                _ < δ / 2 + δ / 2 := add_lt_add hyψ this
                _ = δ := add_halves δ
            · simpa [Real.dist_eq] using hδ
          · have hn : ‖x‖ = r₀ := by simpa [Metric.mem_sphere, dist_zero_right] using h2
            have hψx : ψ x = 0 := by dsimp only [ψ]; rw [hn, div_self (by norm_num [r₀]), Real.log_one, zero_div]
            have hψ_t := Metric.tendsto_nhds.mp (hψx ▸ (hψ_cd.continuousOn.continuousAt
              ((annulusOpen _ _).isOpen.mem_nhds (hcl_V hx))).tendsto) (δ / 2) (half_pos hδ)
            have hg_t := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp (hg₀_out n x h2) (δ / 2) (half_pos hδ))
            filter_upwards [hψ_t, hg_t] with y hyψ hyg _
            dsimp only [g_diff]; split_ifs with hyΩ
            · rw [Real.dist_eq] at hyψ hyg ⊢
              have := hyg hyΩ
              calc |ψ y - g₀ n y - 0| ≤ |ψ y - 0| + |g₀ n y - 0| := by simpa using abs_sub (ψ y) (g₀ n y)
                _ < δ / 2 + δ / 2 := add_lt_add hyψ this
                _ = δ := add_halves δ
            · simpa [Real.dist_eq] using hδ
      · intro x hx; exact ite_eq_right fun h ↦ hx.2 (Ω_n.isOpen.interior_eq.symm ▸ h)
      · filter_upwards [W1p.value_sub_ae w_ψ (w₀ n),
          w1pOfContDiffOn_value_ae (isBounded_annulusOpen _ _) (annulusOpen _ _).isOpen hcl_V (hψ_cd.of_le (by simp)),
          hwg₀ n, ae_restrict_mem Ω_n.isOpen.measurableSet] with x hsb hψv hgv hxΩ
        rw [hsb, Pi.sub_apply, hψv, hgv]; exact (ite_eq_left hxΩ).symm
    have hE_le := hdir₀ n w_ψ hdiff_mem
    have hE_eq : energyFormH1 a 0 0 w_ψ w_ψ =
        ∫ x in (ball (0 : P2) r₀ \ closedBall (0 : P2) (ε₀ n)),
          dotProduct (∇ ψ x).ofLp (a x *ᵥ (∇ ψ x).ofLp) := by
      rw [energyFormH1_zero_zero_eq_setIntegral]
      have h1 : ∫ x in (Ω_n : Set P2), matrixBilinearForm (a x) (W1p.gradient w_ψ x) (W1p.gradient w_ψ x) =
          ∫ x in (Ω_n : Set P2), dotProduct (∇ ψ x).ofLp (a x *ᵥ (∇ ψ x).ofLp) := by
        refine integral_congr_ae ?_
        filter_upwards [w1pOfContDiffOn_gradient_ae (isBounded_annulusOpen _ _) (annulusOpen _ _).isOpen hcl_V (hψ_cd.of_le (by simp))]
          with x hx; rw [hx, matrixBilinearForm_apply]
      rw [h1]
      -- `Ω_n` and `ball 0 r₀ \ closedBall 0 (ε₀ n)` differ by the null sphere `sphere 0 (ε₀ n)`.
      refine setIntegral_congr_set ?_
      have hsym : (Ω_n : Set P2) =ᵐ[volume] ball (0 : P2) r₀ \ closedBall (0 : P2) (ε₀ n) := by
        have hs_null : volume (Metric.sphere (0 : P2) (ε₀ n)) = 0 :=
          Measure.addHaar_sphere volume 0 (ε₀ n)
        refine Filter.eventuallyEqSet_iff.mpr ?_
        rw [ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) hs_null
        rw [Metric.mem_sphere, dist_zero_right]
        by_contra hne
        apply hx
        constructor
        · intro h1; have h := mem_annulusOpen.mp h1
          exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using h.2,
                 by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using h.1⟩
        · intro ⟨h1, h2⟩
          exact mem_annulusOpen.mpr ⟨by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using h2,
            by simpa [Metric.mem_ball, dist_zero_right] using h1⟩
      exact hsym
    have hcap := dyadic_log_capacity_le (r₀ := r₀) (ε := ε₀ n) hr_end hA₀ (by norm_num [r₀]) (by norm_num [r₀])
      hεn (by dsimp only [r₀, r₁] at *; linarith [hε₀_lt n]) hf_smooth hf_imm hf_rad harea
    exact hE_le.trans (hE_eq ▸ hcap)
  have hF₀_tendsto : Tendsto F₀ atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ (hF₀_pos n).le) hF₀_le
    have hlog_t : Tendsto (fun n : ℕ ↦ Real.log (r₀ / ε₀ n)) atTop atTop :=
      Real.tendsto_log_atTop.comp (by
        have h : ∀ n, r₀ / ε₀ n = 2 * ((n : ℝ) + 4) := fun n ↦ by
          dsimp only [ε₀, r₀, r₁]; field_simp; ring
        simp_rw [h]
        exact ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)))
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hlog_t).const_mul C_cap
  let M₀ : ℕ → ℝ := fun n ↦ 2 * Real.pi / F₀ n
  let v₀ : ℕ → P2 → ℝ := fun n x ↦ M₀ n * g₀ n x
  have hM₀_pos : ∀ n, 0 < M₀ n := fun n ↦ div_pos (by positivity) (hF₀_pos n)
  have hM₀_tendsto : Tendsto M₀ atTop atTop := by
    have hinv : Tendsto (fun n ↦ (F₀ n)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hF₀_tendsto
        (Eventually.of_forall hF₀_pos))
    simpa [M₀, div_eq_mul_inv] using hinv.const_mul_atTop (by positivity : 0 < 2 * Real.pi)
  -- Step 3: Uniform two-sided bounds on `|x| = r₁` and outer barrier on `A(r₁, r₀)`.
  obtain ⟨V_out, lam_out, Lam_out, hVout_open, hVout_sub, hKout_V, hell_Vout⟩ :=
    ha_ell_sub (s₂ := r₀) (by norm_num [r₁] : (0 : ℝ) < r₁) (by norm_num [r₀, r₁] : r₁ < r₀) (by norm_num [r₀])
  obtain ⟨w_cap, g_cap, F_out, hgc_cd, hwgc, _, hwcap_harm, _, _, hgc_in, hgc_out, _, hFout_pos, _, hdir_out⟩ :=
    exists_dirichletPotential_on_annulus (by norm_num [r₁] : (0 : ℝ) < r₁) (by norm_num [r₀, r₁] : r₁ < r₀)
      hVout_open hKout_V hell_Vout (fun x hx ↦ ha_symm x (hVout_sub hx))
      (fun i j ↦ (ha_smooth i j).mono hVout_sub)
  -- Fixed Harnack constant on `sphere 0 r₁`.
  obtain ⟨V_s, lam_s, Lam_s, hVs_open, hVs_sub, hKs_V, hell_Vs⟩ :=
    ha_ell_sub (s₂ := (r₁ + r₀) / 2) (by norm_num [r₁] : (0 : ℝ) < r₁ / 2) (by norm_num [r₀, r₁] : r₁ / 2 < (r₁ + r₀) / 2) (by norm_num [r₀, r₁])
  let Ω_s : TopologicalSpace.Opens P2 := annulusOpen (r₁ / 2) ((r₁ + r₀) / 2)
  have hΩ_s_sub : (Ω_s : Set P2) ⊆ V_s := fun x hx ↦
    hKs_V ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hx).2.le,
           by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hx).1.le⟩
  have hΩ_s_meas : AEStronglyMeasurable a (volume.restrict (Ω_s : Set P2)) :=
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (ha_smooth i j).continuousOn.mono
      (hΩ_s_sub.trans hVs_sub)).aestronglyMeasurable Ω_s.isOpen.measurableSet
  have hS1_conn : IsConnected (Metric.sphere (0 : P2) r₁) :=
    isConnected_sphere_p2 (by norm_num [r₁])
  have hS1_sub : Metric.sphere (0 : P2) r₁ ⊆ (Ω_s : Set P2) := fun x hx ↦ by
    have hn : ‖x‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    exact mem_annulusOpen.mpr ⟨by norm_num [r₁, hn], by norm_num [r₀, r₁, hn]⟩
  obtain ⟨H₁, hH₁_ge1, hH₁⟩ := exists_harnack_const_of_isCompact_isConnected
    (isCompact_sphere 0 r₁) hS1_conn hS1_sub (hell_Vs.mono_set hΩ_s_sub) hΩ_s_meas
  let K₁ : ℝ := H₁ * (2 * Real.pi / F_out)
  have hK₁_pos : 0 < K₁ := mul_pos (lt_of_lt_of_le zero_lt_one hH₁_ge1) (div_pos (by positivity) hFout_pos)
  let η_r : ℝ → ℝ := fun r ↦ 1 - Real.smoothTransition ((r - (5 / 16 : ℝ)) / ((7 / 16 : ℝ) - (5 / 16 : ℝ)))
  have hη_r_cd : ContDiff ℝ ∞ η_r :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hη_r_one : ∀ r ≤ (5 / 16 : ℝ), η_r r = 1 := fun r hr ↦ by
    have hle : (r - (5 / 16 : ℝ)) / ((7 / 16 : ℝ) - (5 / 16 : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (by norm_num)
    show 1 - Real.smoothTransition ((r - (5 / 16 : ℝ)) / ((7 / 16 : ℝ) - (5 / 16 : ℝ))) = 1
    rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]
  have hη_r_zero : ∀ r, (7 / 16 : ℝ) ≤ r → η_r r = 0 := fun r hr ↦ by
    have hge : 1 ≤ (r - (5 / 16 : ℝ)) / ((7 / 16 : ℝ) - (5 / 16 : ℝ)) := (one_le_div (by norm_num)).mpr (by linarith)
    show 1 - Real.smoothTransition ((r - (5 / 16 : ℝ)) / ((7 / 16 : ℝ) - (5 / 16 : ℝ))) = 0
    rw [Real.smoothTransition.one_of_one_le hge, sub_self]
  let η_P2 : P2 → ℝ := fun x ↦ η_r ‖x‖
  let E_η : ℝ := ∫ x in (annulusOpen r₁ r₀ : Set P2), matrixBilinearForm (a x) (∇ η_P2 x) (∇ η_P2 x)
  have hE_η_pos : 0 < E_η := by
    have hη_cd : ContDiffOn ℝ ∞ η_P2 (annulusOpen r₁ r₀ : Set P2) := fun x hx ↦
      (hη_r_cd.contDiffAt.comp x (contDiffAt_norm ℝ (norm_pos_iff.mp
        ((by norm_num [r₁] : (0 : ℝ) < r₁).trans (mem_annulusOpen.mp hx).1)))).contDiffWithinAt
    have hgg : ContinuousOn (∇ η_P2) (annulusOpen r₁ r₀ : Set P2) :=
      continuousOn_gradient_p2 (annulusOpen r₁ r₀).isOpen hη_cd
    have hcont_q : ContinuousOn (fun x ↦ matrixBilinearForm (a x) (∇ η_P2 x) (∇ η_P2 x))
        (annulusOpen r₁ r₀ : Set P2) := by
      have ht (i j : Fin 2) : ContinuousOn (fun x : P2 ↦ (∇ η_P2 x) i * a x i j * (∇ η_P2 x) j) (annulusOpen r₁ r₀ : Set P2) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hgg).mul
          ((ha_smooth i j).continuousOn.mono (fun x hx ↦ hVout_sub (hKout_V
            ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hx).2.le,
             by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hx).1.le⟩)))).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hgg)
      refine (((ht 0 0).add (ht 0 1)).add ((ht 1 0).add (ht 1 1))).congr fun x _ ↦ ?_
      simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.add_apply]; ring
    have hnn : ∀ x ∈ (annulusOpen r₁ r₀ : Set P2), 0 ≤ matrixBilinearForm (a x) (∇ η_P2 x) (∇ η_P2 x) := fun x hx ↦ by
      have h1 := hell_Vout.lower_bound (hKout_V ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hx).2.le,
        by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hx).1.le⟩) (∇ η_P2 x)
      rw [Matrix.toQuadraticForm'_apply] at h1
      exact (mul_nonneg hell_Vout.pos.le (sq_nonneg _)).trans (by simpa [matrixBilinearForm_apply] using h1)
    have hint : IntegrableOn (fun x ↦ matrixBilinearForm (a x) (∇ η_P2 x) (∇ η_P2 x))
        (annulusOpen r₁ r₀ : Set P2) volume := by
      have hcl_sub : closure (annulusOpen r₁ r₀ : Set P2) ⊆ (annulusOpen (r₁ / 2) (2 * r₀) : Set P2) := fun x hx ↦ by
        have h1 := closure_annulusOpen_subset (by norm_num [r₁]) hx
        have hle : ‖x‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using h1.1
        have hge : r₁ ≤ ‖x‖ := by have := h1.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; exact this
        exact mem_annulusOpen.mpr ⟨by dsimp only [r₁] at *; linarith, by dsimp only [r₀] at *; linarith⟩
      have hη_big : ContDiffOn ℝ ∞ η_P2 (annulusOpen (r₁ / 2) (2 * r₀) : Set P2) := fun x hx ↦
        (hη_r_cd.contDiffAt.comp x (contDiffAt_norm ℝ (norm_pos_iff.mp
          ((by norm_num [r₁] : (0 : ℝ) < r₁ / 2).trans (mem_annulusOpen.mp hx).1)))).contDiffWithinAt
      let w_η := w1pOfContDiffOn (isBounded_annulusOpen r₁ r₀) (annulusOpen _ _).isOpen hcl_sub (hη_big.of_le (by simp))
      have hg_l2 : IntegrableOn (fun x ↦ ‖∇ η_P2 x‖ ^ 2) (annulusOpen r₁ r₀ : Set P2) volume :=
        (integrable_congr (by filter_upwards [w1pOfContDiffOn_gradient_ae (isBounded_annulusOpen r₁ r₀) (annulusOpen _ _).isOpen hcl_sub (hη_big.of_le (by simp))] with x hx; rw [hx])).mp
          (Lp.memLp (W1p.gradient w_η)).norm.integrable_sq
      refine (hg_l2.const_mul Lam_out).mono' (hcont_q.aestronglyMeasurable (annulusOpen r₁ r₀).isOpen.measurableSet) ?_
      filter_upwards [ae_restrict_mem (annulusOpen r₁ r₀).isOpen.measurableSet] with x hx
      rw [Real.norm_of_nonneg (hnn x hx)]
      have hb := hell_Vout.upper_bound (hKout_V ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hx).2.le,
        by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hx).1.le⟩) (∇ η_P2 x) (∇ η_P2 x)
      calc matrixBilinearForm (a x) (∇ η_P2 x) (∇ η_P2 x)
          ≤ |matrixBilinearForm (a x) (∇ η_P2 x) (∇ η_P2 x)| := le_abs_self _
        _ ≤ Lam_out * ‖∇ η_P2 x‖ * ‖∇ η_P2 x‖ := by simpa [matrixBilinearForm_apply] using hb
        _ = Lam_out * ‖∇ η_P2 x‖ ^ 2 := by ring
    rw [show E_η = _ from rfl, setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem (annulusOpen r₁ r₀).isOpen.measurableSet hnn) hint]
    have hex_nz : ∃ x ∈ (annulusOpen r₁ r₀ : Set P2), ∇ η_P2 x ≠ 0 := by
      by_contra hno; push Not at hno
      have hconst : η_r (5 / 16) = η_r (7 / 16) :=
        (convex_Ioo r₁ r₀).is_const_of_fderivWithin_eq_zero
          (fun r _ ↦ (hη_r_cd.differentiable (by simp)).differentiableAt.differentiableWithinAt)
          (fun r hr ↦ by
            have hm : r • p2E0 ∈ (annulusOpen r₁ r₀ : Set P2) := mem_annulusOpen.mpr
              ⟨by rw [norm_smul, Real.norm_of_nonneg ((by norm_num [r₁] : (0 : ℝ) < r₁).trans hr.1).le, p2_norm_e0, mul_one]; exact hr.1,
               by rw [norm_smul, Real.norm_of_nonneg ((by norm_num [r₁] : (0 : ℝ) < r₁).trans hr.1).le, p2_norm_e0, mul_one]; exact hr.2⟩
            have h0 := hno (r • p2E0) hm
            have hrpos : 0 < r := (by norm_num [r₁] : (0 : ℝ) < r₁).trans hr.1
            have hder : HasDerivAt η_r (deriv η_r r) r := (hη_r_cd.differentiable (by simp)).differentiableAt.hasDerivAt
            have heq_ev : (fun t : ℝ ↦ η_P2 (t • p2E0)) =ᶠ[𝓝 r] η_r := by
              filter_upwards [isOpen_Ioi.mem_nhds hrpos] with t ht
              dsimp only [η_P2]; rw [norm_smul, Real.norm_of_nonneg ht.le, p2_norm_e0, mul_one]
            have hfd_η := (hη_cd.contDiffAt ((annulusOpen r₁ r₀).isOpen.mem_nhds hm)).differentiableAt (by simp) |>.hasGradientAt
            have hfd_comp := (hasGradientAt_iff_hasFDerivAt.mp hfd_η).comp_hasDerivAt r
              (by simpa using (hasDerivAt_id r).smul_const p2E0)
            have hd0 : deriv η_r r = 0 := by
              have h1 := (hfd_comp.congr_of_eventuallyEq heq_ev.symm).unique hder
              rw [h0] at h1; simpa using h1.symm
            rw [fderivWithin_of_isOpen isOpen_Ioo hr, hder.hasFDerivAt.fderiv, hd0]; simp)
          (by norm_num [r₁, r₀]) (by norm_num [r₁, r₀])
      rw [hη_r_one (5 / 16) le_rfl, hη_r_zero (7 / 16) le_rfl] at hconst; norm_num at hconst
    obtain ⟨x₀, hx₀, hgx₀⟩ := hex_nz
    have hq_pos : 0 < matrixBilinearForm (a x₀) (∇ η_P2 x₀) (∇ η_P2 x₀) := by
      have h1 := hell_Vout.lower_bound (hKout_V ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hx₀).2.le,
        by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hx₀).1.le⟩) (∇ η_P2 x₀)
      rw [Matrix.toQuadraticForm'_apply] at h1
      exact lt_of_lt_of_le (mul_pos hell_Vout.pos (sq_pos_of_pos (norm_pos_iff.mpr hgx₀)))
        (by simpa [matrixBilinearForm_apply] using h1)
    have hopen : IsOpen ((annulusOpen r₁ r₀ : Set P2) ∩ {x | 0 < matrixBilinearForm (a x) (∇ η_P2 x) (∇ η_P2 x)}) :=
      hcont_q.isOpen_inter_preimage (annulusOpen r₁ r₀).isOpen isOpen_Ioi
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨x₀, hx₀, hq_pos⟩)
      (measure_mono fun x ⟨hx1, hx2⟩ ↦ ⟨ne_of_gt hx2, hx1⟩)
  have grad_const_mul := grad_const_mul_p2
  have hv₀_v_ae : ∀ n, (W1p.value (M₀ n • w₀ n) : P2 → ℝ) =ᵐ[volume.restrict (annulusOpen (ε₀ n) r₀ : Set P2)] v₀ n := fun n ↦ by
    filter_upwards [W1p.value_smul_ae (M₀ n) (w₀ n), hwg₀ n] with x h1 h2; rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hv₀_g_ae : ∀ n, (W1p.gradient (M₀ n • w₀ n) : P2 → P2) =ᵐ[volume.restrict (annulusOpen (ε₀ n) r₀ : Set P2)] ∇ (v₀ n) := fun n ↦ by
    have hsm : (W1p.gradient (M₀ n • w₀ n) : P2 → P2) =ᵐ[volume.restrict (annulusOpen (ε₀ n) r₀ : Set P2)]
        M₀ n • (W1p.gradient (w₀ n) : P2 → P2) := by
      simpa only [← W1p.gradientL_apply, map_smul] using Lp.coeFn_smul (M₀ n) (W1p.gradient (w₀ n))
    filter_upwards [hsm, hwg₀_grad n] with x h1 h2; rw [h1, Pi.smul_apply, h2, grad_const_mul_p2]
  have hv₀_div_all : ∀ n, ∀ x ∈ (annulusOpen (ε₀ n) r₀ : Set P2), varDivGrad a (v₀ n) x = 0 := fun n x hx ↦ by
    have hsub_in : (annulusOpen (ε₀ n) r₀ : Set P2) ⊆ ball (0 : P2) 1 \ {0} := fun y hy ↦
      ⟨by rw [Metric.mem_ball, dist_zero_right]; exact (mem_annulusOpen.mp hy).2.trans (by norm_num [r₀]),
       fun h0 ↦ by rw [mem_singleton_iff] at h0; have := (mem_annulusOpen.mp hy).1; rw [h0, norm_zero] at this; linarith [hε₀_pos n]⟩
    rw [show v₀ n = fun y ↦ M₀ n * g₀ n y from rfl,
      varDivGrad_const_mul_p2 (annulusOpen _ _).isOpen (fun i j ↦ (ha_smooth i j).mono hsub_in) (hg₀_cd n) (M₀ n) hx,
      hg₀_div n x hx, mul_zero]
  have hv₀_flux_all : ∀ n, ∀ ρ ∈ Ioo (ε₀ n) r₀, fluxAt a (v₀ n) ρ = 2 * Real.pi := fun n ρ hρ ↦ by
    rw [show v₀ n = fun y ↦ M₀ n * g₀ n y from rfl, fluxAt_const_mul_p2, hflux₀ n ρ hρ]
    dsimp only [M₀]; field_simp [(hF₀_pos n).ne']
  have hv₀_out_all : ∀ n, ∀ x ∈ Metric.sphere (0 : P2) r₀,
      Tendsto (v₀ n) (𝓝[(annulusOpen (ε₀ n) r₀ : Set P2)] x) (𝓝 0) := fun n x hx ↦ by
    simpa [v₀] using (hg₀_out n x hx).const_mul (M₀ n)
  have hv₀_in_all : ∀ n, ∀ x ∈ Metric.sphere (0 : P2) (ε₀ n),
      Tendsto (v₀ n) (𝓝[(annulusOpen (ε₀ n) r₀ : Set P2)] x) (𝓝 (M₀ n)) := fun n x hx ↦ by
    simpa [v₀] using (hg₀_in n x hx).const_mul (M₀ n)
  have hv₀_w_harm : ∀ n (U : TopologicalSpace.Opens P2) (hU : U ≤ annulusOpen (ε₀ n) r₀)
      {lam Lam : ℝ} (hellU : UniformlyEllipticOn (U : Set P2) a lam Lam)
      (haU : AEStronglyMeasurable a (volume.restrict (U : Set P2)))
      (φ : W1p0 volume U 2),
      energyFormH1 a 0 0 (M₀ n • W1p.restrictL hU (w₀ n)) (φ : W1p volume U 2) = 0 := by
    intro n U hU lam Lam hellU haU φ
    have hcoeffU := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) hellU.upper_nonneg haU
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx η ξ ↦ hellU.upper_bound hx η ξ)
      (beta := (0 : ℝ)) (fun _ _ ↦ by simp) (gamma := (0 : ℝ)) (fun _ _ ↦ by simp)
    rw [← energyFormH1L_apply hcoeffU, map_smul, smul_apply, smul_eq_mul, energyFormH1L_apply,
      energyFormH1_restrictL_eq_setIntegral hU (f := 0) (fun ψ ↦ by rw [hw₀_harm n ψ]; simp) φ]
    simp
  have hv₀_harm_n : ∀ n (φ : W1p0 volume (annulusOpen (ε₀ n) r₀) 2),
      energyFormH1 a 0 0 (M₀ n • w₀ n) (φ : W1p volume (annulusOpen (ε₀ n) r₀) 2) = 0 := by
    intro n φ
    obtain ⟨V_n, lam_n, Lam_n, _, hVn_sub, hKn_V, hell_Vn⟩ :=
      ha_ell_sub (s₂ := r₀) (hε₀_pos n) ((hε₀_lt n).trans (by norm_num [r₀, r₁])) (by norm_num [r₀])
    have hΩn_sub : (annulusOpen (ε₀ n) r₀ : Set P2) ⊆ V_n := fun y hy ↦ hKn_V
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hy).2.le,
       by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hy).1.le⟩
    have hΩn_meas : AEStronglyMeasurable a (volume.restrict (annulusOpen (ε₀ n) r₀ : Set P2)) :=
      (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (ha_smooth i j).continuousOn.mono
        (hΩn_sub.trans hVn_sub)).aestronglyMeasurable (annulusOpen _ _).isOpen.measurableSet
    have hcoeff_n := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (hell_Vn.mono_set hΩn_sub).upper_nonneg hΩn_meas
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hy η ξ ↦ (hell_Vn.mono_set hΩn_sub).upper_bound hy η ξ)
      (beta := (0 : ℝ)) (fun _ _ ↦ by simp) (gamma := (0 : ℝ)) (fun _ _ ↦ by simp)
    rw [← energyFormH1L_apply hcoeff_n, map_smul, smul_apply, smul_eq_mul, energyFormH1L_apply, hw₀_harm n φ, mul_zero]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hM₀_tendsto.eventually_gt_atTop (2 * Real.pi / F_out))
  have hS1_ub : ∀ n ≥ N₀, ∀ x ∈ Metric.sphere (0 : P2) r₁, v₀ n x ≤ K₁ := fun n hn ↦
    annulus_sphere_ub (hε₀_pos n) (by dsimp only [ε₀, r₁]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
      (by norm_num [r₁]) (by norm_num [r₀, r₁]) hVout_open hKout_V hell_Vout
      (fun i j ↦ (ha_smooth i j).mono hVout_sub) hell_Vs hΩ_s_sub hΩ_s_meas hH₁_ge1 hH₁
      hgc_cd hwgc hgc_in hgc_out hFout_pos hdir_out (hN₀ n hn)
      (contDiffOn_const.mul (hg₀_cd n)) (hv₀_v_ae n) (hv₀_g_ae n) (hv₀_harm_n n)
      (hv₀_div_all n) (fun x hx ↦ mul_nonneg (hM₀_pos n).le (hg₀_bd n x hx).1)
      (hv₀_out_all n) (hv₀_flux_all n ((r₁ + r₀) / 2) ⟨(hε₀_lt n).trans (by norm_num [r₀, r₁]), by norm_num [r₀, r₁]⟩)
  obtain ⟨N₁', hN₁'⟩ := Filter.eventually_atTop.mp (hM₀_tendsto.eventually_gt_atTop (2 * Real.pi / E_η))
  let N₁ : ℕ := max N₀ N₁'
  have hS1_lb : ∀ n ≥ N₁, ∃ x ∈ Metric.sphere (0 : P2) r₁, 2 * Real.pi / E_η ≤ v₀ n x := fun n hn ↦ by
    obtain ⟨V_n, lam_n, Lam_n, hVn_open, hVn_sub, hKn_V, hell_Vn⟩ :=
      ha_ell_sub (s₂ := r₀) (hε₀_pos n) ((hε₀_lt n).trans (by norm_num [r₀, r₁])) (by norm_num [r₀])
    exact annulus_sphere_lb (hε₀_pos n) (hε₀_lt n) (by norm_num [r₁]) (by norm_num [r₀, r₁])
      hVout_open hKout_V hell_Vout (fun i j ↦ (ha_smooth i j).mono hVout_sub)
      (fun x hx ↦ ha_symm x (hVout_sub (hKout_V ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hx).2.le,
        by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hx).1.le⟩)))
      hVn_open hKn_V hell_Vn (fun i j ↦ (ha_smooth i j).mono hVn_sub) rfl rfl
      hη_r_cd hη_r_one hη_r_zero hE_η_pos rfl (hN₁' n ((le_max_right N₀ N₁').trans hn))
      (contDiffOn_const.mul (hg₀_cd n)) (hv₀_v_ae n) (hv₀_g_ae n) (hv₀_harm_n n)
      (hv₀_div_all n) (fun x hx ↦ mul_nonneg (hM₀_pos n).le (hg₀_bd n x hx).1)
      (hv₀_in_all n) (hv₀_out_all n) (hv₀_flux_all n)
  have houter_le : ∀ n ≥ N₀, ∀ x ∈ (annulusOpen r₁ r₀ : Set P2), v₀ n x ≤ K₁ * g_cap x := fun n hn ↦
    annulus_outer_le (hε₀_lt n) (by norm_num [r₁]) (by norm_num [r₀, r₁])
      hKout_V hell_Vout (fun i j ↦ (ha_smooth i j).mono hVout_sub)
      hgc_cd hwgc hwcap_harm hgc_in hgc_out
      (contDiffOn_const.mul (hg₀_cd n)) (hv₀_v_ae n) (hv₀_harm_n n)
      (hv₀_out_all n) (hS1_ub n hn)
  -- Step 4: Two-sided Harnack bounds on any compact sub-annulus `closedBall 0 s₂ \ ball 0 s₁`.
  have hbounds_sub : ∀ {s₁ s₂ : ℝ}, 0 < s₁ → s₁ < r₁ → r₁ < s₂ → s₂ < r₀ →
      ∃ (N : ℕ) (m M : ℝ), 0 < m ∧ 0 ≤ M ∧
        ∀ n ≥ N, ∀ x ∈ closedBall (0 : P2) s₂ \ ball (0 : P2) s₁,
          m ≤ v₀ n x ∧ v₀ n x ≤ M := by
    intro s₁ s₂ hs₁ hs₁r hr₁s hs₂
    have hmid_lt : (s₂ + r₀) / 2 < r₀ := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
      exact add_lt_add_left hs₂ r₀
    have hs₂_lt_mid : s₂ < (s₂ + r₀) / 2 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
      exact add_lt_add_right hs₂ s₂
    have hhalf_lt_mid : s₁ / 2 < (s₂ + r₀) / 2 :=
      ((half_lt_self hs₁).trans (hs₁r.trans hr₁s)).trans hs₂_lt_mid
    obtain ⟨V_h, lam_h, Lam_h, hVh_open, hVh_sub, hKh_V, hell_Vh⟩ :=
      ha_ell_sub (s₂ := (s₂ + r₀) / 2) (half_pos hs₁) hhalf_lt_mid
        (hmid_lt.trans (by norm_num [r₀]))
    let Ω_h : TopologicalSpace.Opens P2 := annulusOpen (s₁ / 2) ((s₂ + r₀) / 2)
    have hΩh_sub : (Ω_h : Set P2) ⊆ V_h := fun y hy ↦ hKh_V
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hy).2.le,
       by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hy).1.le⟩
    have hΩh_meas : AEStronglyMeasurable a (volume.restrict (Ω_h : Set P2)) :=
      (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (ha_smooth i j).continuousOn.mono
        (hΩh_sub.trans hVh_sub)).aestronglyMeasurable Ω_h.isOpen.measurableSet
    have hK_sub_h : closedBall (0 : P2) s₂ \ ball (0 : P2) s₁ ⊆ (Ω_h : Set P2) := fun y ⟨h1, h2⟩ ↦ by
      have hle : ‖y‖ ≤ s₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using h1
      have hge : s₁ ≤ ‖y‖ := by simp only [Metric.mem_ball, dist_zero_right, not_lt] at h2; exact h2
      exact mem_annulusOpen.mpr ⟨(half_lt_self hs₁).trans_le hge, hle.trans_lt hs₂_lt_mid⟩
    obtain ⟨H_k, hHk_ge1, hHk⟩ := exists_harnack_const_of_isCompact_isConnected
      ((isCompact_closedBall 0 s₂).diff isOpen_ball) (isConnected_closedAnnulus hs₁ (hs₁r.trans hr₁s).le)
      hK_sub_h (hell_Vh.mono_set hΩh_sub) hΩh_meas
    obtain ⟨N_e, hNe⟩ := Filter.eventually_atTop.mp (hε₀_tendsto.eventually (gt_mem_nhds (half_pos hs₁)))
    let N := max N₁ N_e
    refine ⟨N, (2 * Real.pi / E_η) / H_k, H_k * K₁,
      div_pos (div_pos (by positivity) hE_η_pos) (lt_of_lt_of_le zero_lt_one hHk_ge1),
      mul_nonneg (lt_of_lt_of_le zero_lt_one hHk_ge1).le hK₁_pos.le, fun n hn x hx ↦ ?_⟩
    have hε_lt : ε₀ n < s₁ / 2 := hNe n ((le_max_right N₁ N_e).trans hn)
    have hsub_h : Ω_h ≤ annulusOpen (ε₀ n) r₀ := fun y hy ↦ mem_annulusOpen.mpr
      ⟨hε_lt.trans (mem_annulusOpen.mp hy).1, (mem_annulusOpen.mp hy).2.trans hmid_lt⟩
    have hH_app : ∀ y₁ ∈ closedBall (0 : P2) s₂ \ ball (0 : P2) s₁,
        ∀ y₂ ∈ closedBall (0 : P2) s₂ \ ball (0 : P2) s₁, v₀ n y₂ ≤ H_k * v₀ n y₁ := fun y₁ hy₁ y₂ hy₂ ↦
      hHk (M₀ n • W1p.restrictL hsub_h (w₀ n)) (v₀ n)
        ((continuousOn_const.mul (hg₀_cd n).continuousOn).mono hsub_h)
        (by filter_upwards [W1p.value_smul_ae (M₀ n) (W1p.restrictL hsub_h (w₀ n)), W1p.value_restrictL_ae hsub_h (w₀ n),
              ae_restrict_of_ae_restrict_of_subset hsub_h (hwg₀ n)] with z h1 h2 h3
            rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3])
        (hv₀_w_harm n Ω_h hsub_h (hell_Vh.mono_set hΩh_sub) hΩh_meas)
        (fun z hz ↦ mul_nonneg (hM₀_pos n).le (hg₀_bd n z (hsub_h hz)).1) y₁ hy₁ y₂ hy₂
    obtain ⟨x_max, hx_max, hlb_max⟩ := hS1_lb n ((le_max_left N₁ N_e).trans hn)
    have hx_max_K : x_max ∈ closedBall (0 : P2) s₂ \ ball (0 : P2) s₁ := by
      have hn' : ‖x_max‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using hx_max
      exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hn']; exact hr₁s.le,
             by rw [Metric.mem_ball, dist_zero_right, not_lt, hn']; exact hs₁r.le⟩
    constructor
    · rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hHk_ge1)]
      calc 2 * Real.pi / E_η ≤ v₀ n x_max := hlb_max
        _ ≤ H_k * v₀ n x := hH_app x hx x_max hx_max_K
        _ = v₀ n x * H_k := mul_comm _ _
    · exact (hH_app x_max hx_max_K x hx).trans (mul_le_mul_of_nonneg_left
        (hS1_ub n ((le_max_left N₀ N₁').trans ((le_max_left N₁ N_e).trans hn)) x_max hx_max)
        (lt_of_lt_of_le zero_lt_one hHk_ge1).le)
  -- Step 5: Cantor diagonal extraction over the exhaustion `K k`.
  have hK_mono : ∀ k, K k ⊆ K (k + 1) := fun k x ⟨h1, h2⟩ ↦ by
    have hle : ‖x‖ ≤ r₀ - r₁ / ((k : ℝ) + 4) := by simpa [Metric.mem_closedBall, dist_zero_right] using h1
    have hge : r₁ / ((k : ℝ) + 2) ≤ ‖x‖ := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at h2; exact h2
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hd : r₁ / (((k + 1 : ℕ) : ℝ) + 4) ≤ r₁ / ((k : ℝ) + 4) :=
        div_le_div_of_nonneg_left (by norm_num [r₁]) (by positivity)
          (by rw [Nat.cast_add, Nat.cast_one, add_assoc]; exact add_le_add_right (by norm_num : (4 : ℝ) ≤ 1 + 4) (k : ℝ))
      exact hle.trans (sub_le_sub_left hd r₀)
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      have hd : r₁ / (((k + 1 : ℕ) : ℝ) + 2) ≤ r₁ / ((k : ℝ) + 2) :=
        div_le_div_of_nonneg_left (by norm_num [r₁]) (by positivity)
          (by rw [Nat.cast_add, Nat.cast_one, add_assoc]; exact add_le_add_right (by norm_num : (2 : ℝ) ≤ 1 + 2) (k : ℝ))
      exact hd.trans hge
  have hdiag_ex : ∃ (diag : ℕ → ℕ) (v_lim : P2 → ℝ) (G_lim : P2 → P2),
      StrictMono diag ∧
      ∀ k, TendstoUniformlyOn (fun n ↦ v₀ (diag n)) v_lim atTop (K k) ∧
        TendstoUniformlyOn (fun n ↦ ∇ (v₀ (diag n))) G_lim atTop (K k) := by
    refine exists_diagonal_subseq_of_uniform hK_mono (f := v₀) (g := fun n ↦ ∇ (v₀ n)) ?_
    intro k τ hτ
    let s₁ : ℝ := r₁ / ((k : ℝ) + 2)
    let s₂ : ℝ := r₀ - r₁ / ((k : ℝ) + 4)
    let s₁' : ℝ := r₁ / ((k : ℝ) + 3)
    let s₂' : ℝ := r₀ - r₁ / ((k : ℝ) + 5)
    have hr₁_pos : 0 < r₁ := by norm_num [r₁]
    have hs₁'_pos : 0 < s₁' := div_pos hr₁_pos (by positivity)
    have hs₁'_lt : s₁' < s₁ :=
      div_lt_div_of_pos_left hr₁_pos (by positivity) (add_lt_add_right (by norm_num : (2 : ℝ) < 3) (k : ℝ))
    have hs₁_lt_r₁ : s₁ < r₁ :=
      div_lt_self hr₁_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_add_of_nonneg_left (Nat.cast_nonneg k)))
    have hr₁_lt_s₂ : r₁ < s₂ := by
      have hd : r₁ / ((k : ℝ) + 4) ≤ r₁ / 4 :=
        div_le_div_of_nonneg_left hr₁_pos.le (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg k))
      have hgap : r₁ < r₀ - r₁ / 4 := by norm_num [r₀, r₁]
      exact hgap.trans_le (sub_le_sub_left hd r₀)
    have hs₂_lt_s₂' : s₂ < s₂' := by
      dsimp only [s₂, s₂']
      exact sub_lt_sub_left
        (div_lt_div_of_pos_left hr₁_pos (by positivity) (add_lt_add_right (by norm_num : (4 : ℝ) < 5) (k : ℝ))) r₀
    have hs₂'_lt_r₀ : s₂' < r₀ :=
      sub_lt_self r₀ (div_pos hr₁_pos (by positivity))
    obtain ⟨N_b, m_b, M_b, hm_b_pos, hMb_nn, hMb⟩ := hbounds_sub hs₁'_pos (hs₁'_lt.trans hs₁_lt_r₁) (hr₁_lt_s₂.trans hs₂_lt_s₂') hs₂'_lt_r₀
    obtain ⟨N_e, hNe⟩ := Filter.eventually_atTop.mp (hε₀_tendsto.eventually (gt_mem_nhds hs₁'_pos))
    let N_sh := max N_b N_e
    obtain ⟨V_k, lam_k, Lam_k, hVk_open, hVk_sub, hKk_V, hell_Vk⟩ :=
      ha_ell_sub (s₂ := s₂') hs₁'_pos ((hs₁'_lt.trans (hs₁_lt_r₁.trans hr₁_lt_s₂)).trans hs₂_lt_s₂') (hs₂'_lt_r₀.trans (by norm_num [r₀]))
    let Ω_k : TopologicalSpace.Opens P2 := annulusOpen s₁' s₂'
    have hΩk_sub : (Ω_k : Set P2) ⊆ V_k := fun y hy ↦ hKk_V
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hy).2.le,
       by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hy).1.le⟩
    have hΩk_meas : AEStronglyMeasurable a (volume.restrict (Ω_k : Set P2)) :=
      (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (ha_smooth i j).continuousOn.mono
        (hΩk_sub.trans hVk_sub)).aestronglyMeasurable Ω_k.isOpen.measurableSet
    have hsub_k (m : ℕ) : Ω_k ≤ annulusOpen (ε₀ (τ (m + N_sh))) r₀ := fun y hy ↦ mem_annulusOpen.mpr
      ⟨(hNe (τ (m + N_sh)) ((le_max_right N_b N_e).trans (le_trans (Nat.le_add_left N_sh m) (hτ.id_le _)))).trans
          (mem_annulusOpen.mp hy).1,
       (mem_annulusOpen.mp hy).2.trans hs₂'_lt_r₀⟩
    obtain ⟨σ₀, f₀, g₀, hσ₀_mono, _, _, hf₀, hg₀⟩ := exists_annulus_C1_subseq hs₁'_pos hs₁'_lt
      (hs₁_lt_r₁.trans hr₁_lt_s₂) hs₂_lt_s₂' (hell_Vk.mono_set hΩk_sub)
      (fun i j ↦ (ha_smooth i j).mono (hΩk_sub.trans hVk_sub)) hMb_nn
      (u := fun m ↦ M₀ (τ (m + N_sh)) • W1p.restrictL (hsub_k m) (w₀ (τ (m + N_sh))))
      (v := fun m ↦ v₀ (τ (m + N_sh)))
      (fun m ↦ (contDiffOn_const.mul (hg₀_cd (τ (m + N_sh)))).mono (hsub_k m))
      (fun m ↦ by
        filter_upwards [W1p.value_smul_ae (M₀ (τ (m + N_sh))) (W1p.restrictL (hsub_k m) (w₀ (τ (m + N_sh)))),
          W1p.value_restrictL_ae (hsub_k m) (w₀ (τ (m + N_sh))),
          ae_restrict_of_ae_restrict_of_subset (hsub_k m) (hwg₀ (τ (m + N_sh)))] with y h1 h2 h3
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3])
      (fun m ↦ by
        have hsm : (W1p.gradient (M₀ (τ (m + N_sh)) • W1p.restrictL (hsub_k m) (w₀ (τ (m + N_sh)))) : P2 → P2) =ᵐ[volume.restrict (Ω_k : Set P2)]
            M₀ (τ (m + N_sh)) • (W1p.gradient (W1p.restrictL (hsub_k m) (w₀ (τ (m + N_sh)))) : P2 → P2) := by
          simpa only [← W1p.gradientL_apply, map_smul] using
            Lp.coeFn_smul (M₀ (τ (m + N_sh))) (W1p.gradient (W1p.restrictL (hsub_k m) (w₀ (τ (m + N_sh)))))
        filter_upwards [hsm, W1p.gradient_restrictL_ae (hsub_k m) (w₀ (τ (m + N_sh))),
          ae_restrict_of_ae_restrict_of_subset (hsub_k m) (hwg₀_grad (τ (m + N_sh)))] with y h1 h2 h3
        rw [h1, Pi.smul_apply, h2, h3]; exact (grad_const_mul (M₀ (τ (m + N_sh))) (g₀ (τ (m + N_sh))) y).symm)
      (fun m φ ↦ hv₀_w_harm (τ (m + N_sh)) Ω_k (hsub_k m) (hell_Vk.mono_set hΩk_sub) hΩk_meas φ)
      (fun m y hy ↦ by
        have hmem_cl : y ∈ closedBall (0 : P2) s₂' \ ball (0 : P2) s₁' :=
          ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hy).2.le,
           by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hy).1.le⟩
        have hb := hMb (τ (m + N_sh)) ((le_max_left N_b N_e).trans (le_trans (Nat.le_add_left N_sh m) (hτ.id_le _))) y hmem_cl
        exact ⟨hm_b_pos.le.trans hb.1, hb.2⟩)
    exact ⟨fun m ↦ σ₀ m + N_sh, f₀, g₀, fun _ _ hlt ↦ Nat.add_lt_add_right (hσ₀_mono hlt) N_sh, hf₀, hg₀⟩
  obtain ⟨diag, v_lim, G_lim, hdiag_mono, hdiag_lim⟩ := hdiag_ex
  let ε_seq : ℕ → ℝ := fun n ↦ ε₀ (diag n)
  let g_seq : ℕ → P2 → ℝ := fun n ↦ g₀ (diag n)
  let F_seq : ℕ → ℝ := fun n ↦ F₀ (diag n)
  -- Helper: every `x ∈ annulusOpen 0 r₀` lies in `annulusOpen (r₁/(k+2)) (r₀ - r₁/(k+4)) ⊆ K k` for large `k`.
  have hex_k : ∀ x ∈ (annulusOpen 0 r₀ : Set P2), ∃ k : ℕ,
      x ∈ (annulusOpen (r₁ / ((k : ℝ) + 2)) (r₀ - r₁ / ((k : ℝ) + 4)) : Set P2) := by
    intro x hx
    obtain ⟨hxp, hxr⟩ := mem_annulusOpen.mp hx
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt (r₁ / ‖x‖)
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt (r₁ / (r₀ - ‖x‖))
    refine ⟨max k₁ k₂, mem_annulusOpen.mpr ⟨?_, ?_⟩⟩
    · rw [div_lt_iff₀ (by positivity)]
      have h1 : r₁ / ‖x‖ < ((max k₁ k₂ : ℕ) : ℝ) + 2 :=
        hk₁.trans (by exact_mod_cast (le_max_left k₁ k₂).trans_lt (by omega : max k₁ k₂ < max k₁ k₂ + 2))
      have h2 : r₁ < (((max k₁ k₂ : ℕ) : ℝ) + 2) * ‖x‖ := (div_lt_iff₀ hxp).mp h1
      rwa [mul_comm] at h2
    · have h1 : r₁ / (r₀ - ‖x‖) < ((max k₁ k₂ : ℕ) : ℝ) + 4 :=
        hk₂.trans (by exact_mod_cast (le_max_right k₁ k₂).trans_lt (by omega : max k₁ k₂ < max k₁ k₂ + 4))
      have h2 : r₁ < (((max k₁ k₂ : ℕ) : ℝ) + 4) * (r₀ - ‖x‖) := (div_lt_iff₀ (sub_pos.mpr hxr)).mp h1
      have h3 : r₁ / (((max k₁ k₂ : ℕ) : ℝ) + 4) < r₀ - ‖x‖ := (div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm])
      exact lt_sub_iff_add_lt.mpr (by rw [add_comm]; exact lt_sub_iff_add_lt.mp h3)
  -- Step 5a: `HasFDerivAt v_lim ((toDual ℝ P2) (G_lim x)) x`, so `∇ v_lim = G_lim` and `v_lim` is `C¹`.
  have hv_fderiv : ∀ x ∈ (annulusOpen 0 r₀ : Set P2),
      HasFDerivAt v_lim ((InnerProductSpace.toDual ℝ P2) (G_lim x)) x := by
    intro x hx
    obtain ⟨k, hxk⟩ := hex_k x hx
    let U_k : Set P2 := annulusOpen (r₁ / ((k : ℝ) + 2)) (r₀ - r₁ / ((k : ℝ) + 4))
    have hUk_sub : U_k ⊆ K k := fun y hy ↦
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hy).2.le,
       by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hy).1.le⟩
    have hsh_in : ∀ m : ℕ, ∀ y ∈ U_k, y ∈ (annulusOpen (ε₀ (diag (m + k))) r₀ : Set P2) := fun m y hy ↦ by
      have hε_lt : ε₀ (diag (m + k)) < r₁ / ((k : ℝ) + 2) := by
        dsimp only [ε₀, r₁]
        have : (k : ℝ) + 2 < (diag (m + k) : ℝ) + 4 := by
          have := (Nat.le_add_left k m).trans (hdiag_mono.id_le (m + k)); exact_mod_cast (by omega : k + 2 < diag (m + k) + 4)
        exact div_lt_div_of_pos_left (by norm_num) (by positivity) this
      exact mem_annulusOpen.mpr ⟨hε_lt.trans (mem_annulusOpen.mp hy).1,
        (mem_annulusOpen.mp hy).2.trans (sub_lt_self r₀ (div_pos (by norm_num [r₁]) (by positivity)))⟩
    have hfd_unif : TendstoUniformlyOn (fun m y ↦ fderiv ℝ (v₀ (diag (m + k))) y)
        (fun y ↦ (InnerProductSpace.toDual ℝ P2) (G_lim y)) atTop U_k := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hG_sh := Metric.tendstoUniformlyOn_iff.mp ((hdiag_lim k).2.mono hUk_sub) ε hε
      filter_upwards [(tendsto_add_atTop_nat k).eventually hG_sh] with m hm y hy
      have hdiff_y : DifferentiableAt ℝ (v₀ (diag (m + k))) y :=
        ((contDiffOn_const.mul (hg₀_cd (diag (m + k)))).contDiffAt
          ((annulusOpen (ε₀ (diag (m + k))) r₀).isOpen.mem_nhds (hsh_in m y hy))).differentiableAt (by simp)
      have heq_fd : fderiv ℝ (v₀ (diag (m + k))) y = (InnerProductSpace.toDual ℝ P2) (∇ (v₀ (diag (m + k))) y) :=
        hdiff_y.hasGradientAt.hasFDerivAt.fderiv
      rw [heq_fd, dist_eq_norm, ← map_sub, (InnerProductSpace.toDual ℝ P2).norm_map]
      simpa [dist_eq_norm] using hm y hy
    have hpt : ∀ m : ℕ, ∀ y ∈ U_k, HasFDerivAt (v₀ (diag (m + k))) (fderiv ℝ (v₀ (diag (m + k))) y) y := fun m y hy ↦
      ((contDiffOn_const.mul (hg₀_cd (diag (m + k)))).contDiffAt
        ((annulusOpen (ε₀ (diag (m + k))) r₀).isOpen.mem_nhds (hsh_in m y hy))).differentiableAt (by simp) |>.hasFDerivAt
    exact hasFDerivAt_of_tendstoLocallyUniformlyOn (annulusOpen _ _).isOpen
      hfd_unif.tendstoLocallyUniformlyOn hpt
      (fun y hy ↦ (((hdiag_lim k).1.mono hUk_sub).tendsto_at hy).comp (tendsto_add_atTop_nat k)) hxk
  have hv_grad_eq : ∀ x ∈ (annulusOpen 0 r₀ : Set P2), ∇ v_lim x = G_lim x := fun x hx ↦ by
    have h := (hasGradientAt_iff_hasFDerivAt.mpr (hv_fderiv x hx)).gradient; exact h
  have hv_cont_G : ContinuousOn G_lim (annulusOpen 0 r₀ : Set P2) := fun x hx ↦ by
    obtain ⟨k, hxk⟩ := hex_k x hx
    let U_k : Set P2 := annulusOpen (r₁ / ((k : ℝ) + 2)) (r₀ - r₁ / ((k : ℝ) + 4))
    have hUk_sub : U_k ⊆ K k := fun y hy ↦
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hy).2.le,
       by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hy).1.le⟩
    have hc : ContinuousOn G_lim U_k :=
      ((hdiag_lim k).2.mono hUk_sub).continuousOn ((Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ by
        have hε_lt : ε₀ (diag n) < r₁ / ((k : ℝ) + 2) := by
          dsimp only [ε₀, r₁]
          have : (k : ℝ) + 2 < (diag n : ℝ) + 4 := by
            have := hn.trans (hdiag_mono.id_le n); exact_mod_cast (by omega : k + 2 < diag n + 4)
          exact div_lt_div_of_pos_left (by norm_num) (by positivity) this
        have hsub : U_k ⊆ (annulusOpen (ε₀ (diag n)) r₀ : Set P2) := fun y hy ↦ mem_annulusOpen.mpr
          ⟨hε_lt.trans (mem_annulusOpen.mp hy).1,
           (mem_annulusOpen.mp hy).2.trans (sub_lt_self r₀ (div_pos (by norm_num [r₁]) (by positivity)))⟩
        exact continuousOn_gradient_p2 (annulusOpen _ _).isOpen
          ((contDiffOn_const.mul (hg₀_cd (diag n))).mono hsub)⟩).frequently)
    exact (hc.continuousAt ((annulusOpen _ _).isOpen.mem_nhds hxk)).continuousWithinAt
  have hv_c1 : ContDiffOn ℝ 1 v_lim (annulusOpen 0 r₀ : Set P2) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_fderivWithin (annulusOpen 0 r₀).isOpen.uniqueDiffOn]
    refine ⟨fun x hx ↦ (hv_fderiv x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    exact ((InnerProductSpace.toDual ℝ P2).continuous.comp_continuousOn hv_cont_G).congr fun x hx ↦ by
      rw [fderivWithin_of_isOpen (annulusOpen 0 r₀).isOpen hx, (hv_fderiv x hx).fderiv]; rfl
  -- Step 5b: Weak `a`-harmonicity & `C^∞` smoothness on each `U_k`, hence on `annulusOpen 0 r₀`.
  have hv_cinf_and_div : ContDiffOn ℝ ∞ v_lim (annulusOpen 0 r₀ : Set P2) ∧
      ∀ x ∈ (annulusOpen 0 r₀ : Set P2), varDivGrad a v_lim x = 0 := by
    have hloc : ∀ k : ℕ,
        let U_k : TopologicalSpace.Opens P2 := annulusOpen (r₁ / ((k : ℝ) + 2)) (r₀ - r₁ / ((k : ℝ) + 4))
        ContDiffOn ℝ ∞ v_lim (U_k : Set P2) ∧ ∀ x ∈ (U_k : Set P2), varDivGrad a v_lim x = 0 := by
      intro k U_k
      have hcl_sub : closure (U_k : Set P2) ⊆ (annulusOpen (r₁ / ((k : ℝ) + 3)) (r₀ - r₁ / ((k : ℝ) + 5)) : Set P2) := by
        intro y hy
        have h1 := closure_annulusOpen_subset (by dsimp only [r₁]; positivity) hy
        have hle : ‖y‖ ≤ r₀ - r₁ / ((k : ℝ) + 4) := by simpa [Metric.mem_closedBall, dist_zero_right] using h1.1
        have hge : r₁ / ((k : ℝ) + 2) ≤ ‖y‖ := by
          have := h1.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; exact this
        refine mem_annulusOpen.mpr ⟨?_, ?_⟩
        · exact lt_of_lt_of_le (div_lt_div_of_pos_left (by norm_num [r₁]) (by positivity) (by linarith)) hge
        · have : r₁ / ((k : ℝ) + 5) < r₁ / ((k : ℝ) + 4) :=
            div_lt_div_of_pos_left (by norm_num [r₁]) (by positivity) (by linarith)
          linarith
      have hU'_sub : (annulusOpen (r₁ / ((k : ℝ) + 3)) (r₀ - r₁ / ((k : ℝ) + 5)) : Set P2) ⊆ (annulusOpen 0 r₀ : Set P2) :=
        fun y hy ↦ mem_annulusOpen.mpr
          ⟨(by dsimp only [r₁]; positivity : (0 : ℝ) < r₁ / ((k : ℝ) + 3)).trans (mem_annulusOpen.mp hy).1,
           (mem_annulusOpen.mp hy).2.trans (by linarith [show 0 < r₁ / ((k : ℝ) + 5) by dsimp only [r₁]; positivity])⟩
      let w_lim : W1p volume U_k 2 :=
        w1pOfContDiffOn (isBounded_annulusOpen _ _) (annulusOpen _ _).isOpen hcl_sub (hv_c1.mono hU'_sub)
      have hwl_v : (W1p.value w_lim : P2 → ℝ) =ᵐ[volume.restrict (U_k : Set P2)] v_lim :=
        w1pOfContDiffOn_value_ae _ _ _ _
      have hwl_g : (W1p.gradient w_lim : P2 → P2) =ᵐ[volume.restrict (U_k : Set P2)] ∇ v_lim :=
        w1pOfContDiffOn_gradient_ae _ _ _ _
      obtain ⟨V_k, lam_k, Lam_k, hVk_open, hVk_sub, hKk_V, hell_Vk⟩ :=
        ha_ell_sub (s₂ := r₀ - r₁ / ((k : ℝ) + 4)) (div_pos (by norm_num [r₁]) (by positivity) : (0 : ℝ) < r₁ / ((k : ℝ) + 2))
          (by have h1 : r₁ / ((k : ℝ) + 4) ≤ r₁ / 4 :=
                div_le_div_of_nonneg_left (by norm_num [r₁]) (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg k))
              have h2 : r₁ / ((k : ℝ) + 2) ≤ r₁ / 2 :=
                div_le_div_of_nonneg_left (by norm_num [r₁]) (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg k))
              calc r₁ / ((k : ℝ) + 2) ≤ r₁ / 2 := h2
                _ < r₀ - r₁ / 4 := by norm_num [r₀, r₁]
                _ ≤ r₀ - r₁ / ((k : ℝ) + 4) := sub_le_sub_left h1 r₀)
          ((sub_lt_self r₀ (div_pos (by norm_num [r₁]) (by positivity))).trans (by norm_num [r₀]))
      have hUk_sub_K : (U_k : Set P2) ⊆ K k := fun y hy ↦
        ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hy).2.le,
         by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hy).1.le⟩
      have hUk_ell : UniformlyEllipticOn (U_k : Set P2) a lam_k Lam_k :=
        hell_Vk.mono_set (hUk_sub_K.trans hKk_V)
      have hUk_meas : AEStronglyMeasurable a (volume.restrict (U_k : Set P2)) :=
        (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (ha_smooth i j).continuousOn.mono
          (hUk_sub_K.trans (hKk_V.trans hVk_sub))).aestronglyMeasurable U_k.isOpen.measurableSet
      have hwl_harm : ∀ φ : W1p0 volume U_k 2, energyFormH1 a 0 0 w_lim (φ : W1p volume U_k 2) = 0 := by
        intro φ
        rw [energyFormH1_zero_zero_eq_setIntegral]
        have hlim_int : Tendsto (fun n ↦ ∫ y in (U_k : Set P2),
              matrixBilinearForm (a y) (∇ (v₀ (diag n)) y) (W1p.gradient (φ : W1p volume U_k 2) y))
            atTop (𝓝 (∫ y in (U_k : Set P2),
              matrixBilinearForm (a y) (W1p.gradient w_lim y) (W1p.gradient (φ : W1p volume U_k 2) y))) := by
          have hfin_m : volume (U_k : Set P2) < ⊤ :=
            (measure_mono (fun y hy ↦ by
              rw [Metric.mem_ball, dist_zero_right]
              exact (mem_annulusOpen.mp hy).2.trans
                ((sub_lt_self r₀ (div_pos (by norm_num [r₁]) (by positivity))).trans (by norm_num [r₀])))).trans_lt
              (measure_ball_lt_top (x := (0 : P2)) (r := 1))
          have : IsFiniteMeasure (volume.restrict (U_k : Set P2)) := ⟨by simp [hfin_m]⟩
          have hφ_l1 : IntegrableOn (fun y ↦ ‖W1p.gradient (φ : W1p volume U_k 2) y‖) (U_k : Set P2) volume :=
            ((Lp.memLp (W1p.gradient (φ : W1p volume U_k 2))).mono_exponent (by norm_num)).norm.integrable le_rfl
          have hG_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ y ∈ (U_k : Set P2), ‖∇ (v₀ (diag n)) y‖ ≤ B := by
            have hcG : ContinuousOn G_lim (K k) := hv_cont_G.mono fun y hy ↦ mem_annulusOpen.mpr
              ⟨(div_pos (by norm_num [r₁]) (by positivity) : (0 : ℝ) < r₁ / ((k : ℝ) + 2)).trans_le
                 (by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hy.2),
               lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hy.1)
                 (sub_lt_self r₀ (div_pos (by norm_num [r₁]) (by positivity)))⟩
            obtain ⟨B₀, hB₀⟩ := ((isCompact_closedBall (0 : P2) _).diff isOpen_ball).exists_bound_of_continuousOn hcG
            refine ⟨max B₀ 0 + 1, by positivity, ?_⟩
            filter_upwards [Metric.tendstoUniformlyOn_iff.mp ((hdiag_lim k).2.mono hUk_sub_K) 1 zero_lt_one] with n hn y hy
            have h1 : ‖G_lim y - ∇ (v₀ (diag n)) y‖ < 1 := by
              have := hn y hy; rwa [dist_eq_norm] at this
            have h2 := norm_le_norm_add_norm_sub (G_lim y) (∇ (v₀ (diag n)) y)
            have h3 : ‖G_lim y‖ ≤ B₀ := hB₀ y (hUk_sub_K hy)
            calc ‖∇ (v₀ (diag n)) y‖ ≤ ‖G_lim y‖ + ‖G_lim y - ∇ (v₀ (diag n)) y‖ := h2
              _ ≤ B₀ + 1 := add_le_add h3 h1.le
              _ ≤ max B₀ 0 + 1 := add_le_add_left (le_max_left B₀ 0) 1
          obtain ⟨B, hB_nn, hB_ev⟩ := hG_bd
          refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ Lam_k * B * ‖W1p.gradient (φ : W1p volume U_k 2) y‖) ?_ ?_ (hφ_l1.const_mul _) ?_
          · filter_upwards [Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ hn⟩] with n hn
            have hε_lt : ε₀ (diag n) < r₁ / ((k : ℝ) + 2) := by
              dsimp only [ε₀, r₁]
              have : (k : ℝ) + 2 < (diag n : ℝ) + 4 := by
                have := hn.trans (hdiag_mono.id_le n); exact_mod_cast (by omega : k + 2 < diag n + 4)
              exact div_lt_div_of_pos_left (by norm_num) (by positivity) this
            have hsub : (U_k : Set P2) ⊆ (annulusOpen (ε₀ (diag n)) r₀ : Set P2) := fun y hy ↦ mem_annulusOpen.mpr
              ⟨hε_lt.trans (mem_annulusOpen.mp hy).1, (mem_annulusOpen.mp hy).2.trans (by linarith [show 0 < r₁ / ((k : ℝ) + 4) by dsimp only [r₁]; positivity])⟩
            have hcl_n : closure (U_k : Set P2) ⊆ (annulusOpen (ε₀ (diag n)) r₀ : Set P2) := fun y hy ↦ by
              have h1 := closure_annulusOpen_subset (by dsimp only [r₁]; positivity) hy
              exact mem_annulusOpen.mpr ⟨hε_lt.trans_le (by simpa [Metric.mem_ball, dist_zero_right, not_lt] using h1.2),
                lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using h1.1)
                  (by linarith [show 0 < r₁ / ((k : ℝ) + 4) by dsimp only [r₁]; positivity])⟩
            have hm_a (i j : Fin 2) : AEStronglyMeasurable (fun y ↦ a y i j) (volume.restrict (U_k : Set P2)) :=
              ((ha_smooth i j).continuousOn.mono (hUk_sub_K.trans (hKk_V.trans hVk_sub))).aestronglyMeasurable
                U_k.isOpen.measurableSet
            have hfd_n : ContinuousOn (fderiv ℝ (v₀ (diag n))) (U_k : Set P2) :=
              (((contDiffOn_const (c := M₀ (diag n))).mul (hg₀_cd (diag n))).mono hsub).continuousOn_fderiv_of_isOpen
                U_k.isOpen (by simp)
            have hg_n : ContinuousOn (∇ (v₀ (diag n))) (U_k : Set P2) :=
              ContinuousOn.congr (f := fun y ↦ (fderiv ℝ (v₀ (diag n)) y p2E0) • p2E0 + (fderiv ℝ (v₀ (diag n)) y p2E1) • p2E1)
                ((((ContinuousLinearMap.apply ℝ ℝ p2E0).continuous.comp_continuousOn hfd_n).smul continuousOn_const).add
                  (((ContinuousLinearMap.apply ℝ ℝ p2E1).continuous.comp_continuousOn hfd_n).smul continuousOn_const))
                fun y _ ↦ by dsimp only; rw [← p2_gradient_apply_0 (v₀ (diag n)) y, ← p2_gradient_apply_1 (v₀ (diag n)) y, ← p2_eq_lin_comb]
            have hm_gn (i : Fin 2) : AEStronglyMeasurable (fun y ↦ (∇ (v₀ (diag n)) y) i) (volume.restrict (U_k : Set P2)) :=
              ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hg_n).aestronglyMeasurable
                U_k.isOpen.measurableSet
            have hm_gφ (j : Fin 2) : AEStronglyMeasurable (fun y ↦ (W1p.gradient (φ : W1p volume U_k 2) y) j) (volume.restrict (U_k : Set P2)) :=
              (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable
                (Lp.aestronglyMeasurable (W1p.gradient (φ : W1p volume U_k 2)))
            have ht (i j : Fin 2) : AEStronglyMeasurable
                (fun y ↦ (∇ (v₀ (diag n)) y) i * a y i j * (W1p.gradient (φ : W1p volume U_k 2) y) j)
                (volume.restrict (U_k : Set P2)) :=
              ((hm_gn i).mul (hm_a i j)).mul (hm_gφ j)
            exact (((ht 0 0).add (ht 0 1)).add ((ht 1 0).add (ht 1 1))).congr (Eventually.of_forall fun y ↦ by
              simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.add_apply]; ring)
          · filter_upwards [hB_ev] with n hn
            filter_upwards [ae_restrict_mem U_k.isOpen.measurableSet] with y hy
            have hb := hUk_ell.upper_bound hy (∇ (v₀ (diag n)) y) (W1p.gradient (φ : W1p volume U_k 2) y)
            calc ‖matrixBilinearForm (a y) (∇ (v₀ (diag n)) y) (W1p.gradient (φ : W1p volume U_k 2) y)‖
                ≤ Lam_k * ‖∇ (v₀ (diag n)) y‖ * ‖W1p.gradient (φ : W1p volume U_k 2) y‖ := by
                  simpa [Real.norm_eq_abs, matrixBilinearForm_apply] using hb
              _ ≤ Lam_k * B * ‖W1p.gradient (φ : W1p volume U_k 2) y‖ := by
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hn y hy) hUk_ell.upper_nonneg) (norm_nonneg _)
          · filter_upwards [hwl_g, ae_restrict_mem U_k.isOpen.measurableSet] with y hgy hy
            rw [hgy, hv_grad_eq y (hU'_sub (hcl_sub (subset_closure hy)))]
            have htG : Tendsto (fun n ↦ ∇ (v₀ (diag n)) y) atTop (𝓝 (G_lim y)) :=
              ((hdiag_lim k).2.mono hUk_sub_K).tendsto_at hy
            have ht_lin : Continuous (fun ξ : P2 ↦ matrixBilinearForm (a y) ξ (W1p.gradient (φ : W1p volume U_k 2) y)) := by
              have : (fun ξ : P2 ↦ matrixBilinearForm (a y) ξ (W1p.gradient (φ : W1p volume U_k 2) y)) =
                  fun ξ ↦ ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a y i j * (W1p.gradient (φ : W1p volume U_k 2) y) j := by
                ext ξ; simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
              rw [this]; fun_prop
            exact (ht_lin.continuousAt.tendsto.comp htG)
        have hseq_zero : ∀ᶠ n in atTop, ∫ y in (U_k : Set P2),
            matrixBilinearForm (a y) (∇ (v₀ (diag n)) y) (W1p.gradient (φ : W1p volume U_k 2) y) = 0 := by
          filter_upwards [Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ hn⟩] with n hn
          have hε_lt : ε₀ (diag n) < r₁ / ((k : ℝ) + 2) := by
            dsimp only [ε₀, r₁]
            have : (k : ℝ) + 2 < (diag n : ℝ) + 4 := by
              have := hn.trans (hdiag_mono.id_le n); exact_mod_cast (by omega : k + 2 < diag n + 4)
            exact div_lt_div_of_pos_left (by norm_num) (by positivity) this
          have hsub : U_k ≤ annulusOpen (ε₀ (diag n)) r₀ := fun y hy ↦ mem_annulusOpen.mpr
            ⟨hε_lt.trans (mem_annulusOpen.mp hy).1,
             (mem_annulusOpen.mp hy).2.trans (sub_lt_self r₀ (div_pos (by norm_num [r₁]) (by positivity)))⟩
          have hz := hv₀_w_harm (diag n) U_k hsub hUk_ell hUk_meas φ
          rw [energyFormH1_zero_zero_eq_setIntegral] at hz
          rw [← hz]; refine integral_congr_ae ?_
          have hsm : (W1p.gradient (M₀ (diag n) • W1p.restrictL hsub (w₀ (diag n))) : P2 → P2) =ᵐ[volume.restrict (U_k : Set P2)]
              ∇ (v₀ (diag n)) := by
            have h1 : (W1p.gradient (M₀ (diag n) • W1p.restrictL hsub (w₀ (diag n))) : P2 → P2) =ᵐ[volume.restrict (U_k : Set P2)]
                M₀ (diag n) • (W1p.gradient (W1p.restrictL hsub (w₀ (diag n))) : P2 → P2) := by
              simpa only [← W1p.gradientL_apply, map_smul] using Lp.coeFn_smul (M₀ (diag n)) (W1p.gradient (W1p.restrictL hsub (w₀ (diag n))))
            filter_upwards [h1, W1p.gradient_restrictL_ae hsub (w₀ (diag n)),
              ae_restrict_of_ae_restrict_of_subset hsub (hwg₀_grad (diag n))] with y h1' h2' h3'
            rw [h1', Pi.smul_apply, h2', h3']; exact (grad_const_mul (M₀ (diag n)) (g₀ (diag n)) y).symm
          filter_upwards [hsm, ae_restrict_mem U_k.isOpen.measurableSet] with y hy hyU
          rw [hy]
          have hs : a y 1 0 = a y 0 1 := by
            have := congrFun (congrFun (ha_symm y (hVk_sub (hKk_V (hUk_sub_K hyU)))) 0) 1
            simpa [Matrix.transpose_apply] using this
          simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hs]; ring
        have hlim_zero : ∫ y in (U_k : Set P2),
            matrixBilinearForm (a y) (W1p.gradient w_lim y) (W1p.gradient (φ : W1p volume U_k 2) y) = 0 :=
          tendsto_nhds_unique hlim_int (tendsto_const_nhds.congr' (hseq_zero.mono fun _ h ↦ h.symm))
        rw [← hlim_zero]; refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem U_k.isOpen.measurableSet] with y hyU
        have hs : a y 1 0 = a y 0 1 := by
          have := congrFun (congrFun (ha_symm y (hVk_sub (hKk_V (hUk_sub_K hyU)))) 0) 1
          simpa [Matrix.transpose_apply] using this
        simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hs]; ring
      obtain ⟨v_sm, hv_sm_cd, hv_sm_ae⟩ := hUk_ell.exists_contDiffOn_ae_eq_of_contDiffOn
        (fun i j ↦ (ha_smooth i j).mono (hUk_sub_K.trans (hKk_V.trans hVk_sub)))
        (b := 0) (c := 0) contDiffOn_const contDiffOn_const (f := 0)
        (fun y hy ↦ ⟨U_k, hy, fun m ↦ ⟨0, by
          rw [← Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero _ _ _⟩⟩)
        (fun φ ↦ by rw [hwl_harm φ]; simp)
      have hv_sm_eq : EqOn v_sm v_lim (U_k : Set P2) :=
        MeasureTheory.Measure.eqOn_open_of_ae_eq (hv_sm_ae.symm.trans hwl_v) U_k.isOpen
          hv_sm_cd.continuousOn (hv_c1.continuousOn.mono fun y hy ↦ hU'_sub (hcl_sub (subset_closure hy)))
      have hv_cd_k : ContDiffOn ℝ ∞ v_lim (U_k : Set P2) := hv_sm_cd.congr fun y hy ↦ (hv_sm_eq hy).symm
      have hv_div_k : ∀ x ∈ (U_k : Set P2), varDivGrad a v_lim x = 0 :=
        varDivGrad_eq_zero_of_weak (fun i j ↦ ((ha_smooth i j).of_le (by simp)).mono (hUk_sub_K.trans (hKk_V.trans hVk_sub)))
          (hv_cd_k.of_le (by simp)) hwl_v hwl_harm
      exact ⟨hv_cd_k, hv_div_k⟩
    constructor
    · intro x hx; obtain ⟨k, hxk⟩ := hex_k x hx
      exact ((hloc k).1.contDiffAt ((annulusOpen _ _).isOpen.mem_nhds hxk)).contDiffWithinAt
    · intro x hx; obtain ⟨k, hxk⟩ := hex_k x hx; exact (hloc k).2 x hxk
  -- Step 5c: Positivity, flux `2π`, outer boundary limit `0`, and uniform convergence.
  have hv_pos : ∀ x ∈ (annulusOpen 0 r₀ : Set P2), 0 < v_lim x := by
    intro x hx; obtain ⟨k, hxk⟩ := hex_k x hx
    let s₁ : ℝ := r₁ / ((k : ℝ) + 2)
    let s₂ : ℝ := r₀ - r₁ / ((k : ℝ) + 4)
    have hUk_sub : (annulusOpen s₁ s₂ : Set P2) ⊆ K k := fun y hy ↦
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hy).2.le,
       by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hy).1.le⟩
    have hr₁_pos : 0 < r₁ := by norm_num [r₁]
    have hs₁_lt_r₁ : s₁ < r₁ :=
      div_lt_self hr₁_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_add_of_nonneg_left (Nat.cast_nonneg k)))
    have hr₁_lt_s₂ : r₁ < s₂ := by
      have hd : r₁ / ((k : ℝ) + 4) ≤ r₁ / 4 :=
        div_le_div_of_nonneg_left hr₁_pos.le (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg k))
      exact (by norm_num [r₀, r₁] : r₁ < r₀ - r₁ / 4).trans_le (sub_le_sub_left hd r₀)
    obtain ⟨N_b, m_b, _, hm_pos, _, hMb⟩ := hbounds_sub (div_pos hr₁_pos (by positivity))
      hs₁_lt_r₁ hr₁_lt_s₂ (sub_lt_self r₀ (div_pos hr₁_pos (by positivity)))
    have ht : Tendsto (fun n ↦ v₀ (diag n) x) atTop (𝓝 (v_lim x)) := (hdiag_lim k).1.tendsto_at (hUk_sub hxk)
    have hge : m_b ≤ v_lim x := ge_of_tendsto ht (Filter.eventually_atTop.mpr ⟨N_b, fun n hn ↦
      (hMb (diag n) (hn.trans (hdiag_mono.id_le n)) x (hUk_sub hxk)).1⟩)
    exact hm_pos.trans_le hge
  have hv_flux : ∀ ρ ∈ Ioo (0 : ℝ) r₀, fluxAt a v_lim ρ = 2 * Real.pi := by
    intro ρ hρ
    obtain ⟨k, hxk⟩ := hex_k (ρ • p2E0) (mem_annulusOpen.mpr
      ⟨by rw [norm_smul, Real.norm_of_nonneg hρ.1.le, p2_norm_e0, mul_one]; exact hρ.1,
       by rw [norm_smul, Real.norm_of_nonneg hρ.1.le, p2_norm_e0, mul_one]; exact hρ.2⟩)
    have hρ_lo : r₁ / ((k : ℝ) + 2) < ρ := by
      have := (mem_annulusOpen.mp hxk).1
      rwa [norm_smul, Real.norm_of_nonneg hρ.1.le, p2_norm_e0, mul_one] at this
    have hρ_hi : ρ < r₀ - r₁ / ((k : ℝ) + 4) := by
      have := (mem_annulusOpen.mp hxk).2
      rwa [norm_smul, Real.norm_of_nonneg hρ.1.le, p2_norm_e0, mul_one] at this
    have hpol_mem : ∀ θ : ℝ, ρ • polarDir θ ∈ K k := fun θ ↦ by
      have hp : ‖polarDir θ‖ = 1 := by
        have hsq : ‖polarDir θ‖ ^ 2 = 1 := by rw [p2_norm_sq_eq]; simp [polarDir, Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (polarDir θ)]
      have hn : ‖ρ • polarDir θ‖ = ρ := by rw [norm_smul, Real.norm_of_nonneg hρ.1.le, hp, mul_one]
      exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hn]; exact hρ_hi.le,
             by rw [Metric.mem_ball, dist_zero_right, not_lt, hn]; exact hρ_lo.le⟩
    have hpol_in : ∀ θ : ℝ, ρ • polarDir θ ∈ (annulusOpen 0 r₀ : Set P2) := fun θ ↦ by
      have hp : ‖polarDir θ‖ = 1 := by
        have hsq : ‖polarDir θ‖ ^ 2 = 1 := by rw [p2_norm_sq_eq]; simp [polarDir, Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (polarDir θ)]
      have hn : ‖ρ • polarDir θ‖ = ρ := by rw [norm_smul, Real.norm_of_nonneg hρ.1.le, hp, mul_one]
      exact mem_annulusOpen.mpr ⟨by rw [hn]; exact hρ.1, by rw [hn]; exact hρ.2⟩
    let fn (n : ℕ) (θ : ℝ) : ℝ :=
      ρ * matrixBilinearForm (a (ρ • polarDir θ)) (polarDir θ) (∇ (v₀ (diag n)) (ρ • polarDir θ))
    let fl (θ : ℝ) : ℝ :=
      ρ * matrixBilinearForm (a (ρ • polarDir θ)) (polarDir θ) (∇ v_lim (ρ • polarDir θ))
    have hunif : TendstoUniformlyOn fn fl atTop (uIcc (0 : ℝ) (2 * Real.pi)) := by
      obtain ⟨Ca, hCa_nn, hCa⟩ : ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ θ : ℝ, ∀ ξ : P2,
          |matrixBilinearForm (a (ρ • polarDir θ)) (polarDir θ) ξ| ≤ Ca * ‖ξ‖ := by
        have hc : Continuous (fun θ : ℝ ↦ ∑ i : Fin 2, ∑ j : Fin 2, |a (ρ • polarDir θ) i j|) := by
          have hc_a (i j : Fin 2) : Continuous (fun θ : ℝ ↦ |a (ρ • polarDir θ) i j|) := by
            have hpol_c : Continuous (fun θ : ℝ ↦ ρ • polarDir θ) :=
              (continuous_const (y := ρ)).smul
                ((Real.continuous_cos.smul (continuous_const (y := p2E0))).add
                  (Real.continuous_sin.smul (continuous_const (y := p2E1))))
            exact continuous_abs.comp ((ha_smooth i j).continuousOn.comp_continuous hpol_c fun θ ↦ by
              have h1 := mem_annulusOpen.mp (hpol_in θ)
              exact ⟨by rw [Metric.mem_ball, dist_zero_right]; exact h1.2.trans (by norm_num [r₀]),
                fun h0 ↦ by rw [mem_singleton_iff] at h0; rw [h0, norm_zero] at h1; exact h1.1.false⟩)
          have heq : (fun θ : ℝ ↦ ∑ i : Fin 2, ∑ j : Fin 2, |a (ρ • polarDir θ) i j|) =
              fun θ ↦ (|a (ρ • polarDir θ) 0 0| + |a (ρ • polarDir θ) 0 1|) +
                (|a (ρ • polarDir θ) 1 0| + |a (ρ • polarDir θ) 1 1|) := by
            ext θ; simp [Fin.sum_univ_two]
          rw [heq]; exact ((hc_a 0 0).add (hc_a 0 1)).add ((hc_a 1 0).add (hc_a 1 1))
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn (s := Icc 0 (2 * Real.pi))
        refine ⟨max M 0, le_max_right _ _, fun θ ξ ↦ ?_⟩
        have hsum_le : ∑ i : Fin 2, ∑ j : Fin 2, |a (ρ • polarDir θ) i j| ≤ max M 0 := by
          let m_fl : ℤ := ⌊θ / (2 * Real.pi)⌋
          let θ' := θ - (2 * Real.pi) * (m_fl : ℝ)
          have hθ'_mem : θ' ∈ Icc 0 (2 * Real.pi) := by
            have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
            constructor
            · have h1 : (m_fl : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
              have h2 := (le_div_iff₀ h2pi).mp h1
              exact sub_nonneg.mpr (by linarith only [h2])
            · have h1 : θ / (2 * Real.pi) < (m_fl : ℝ) + 1 := Int.lt_floor_add_one _
              have h2 := (div_lt_iff₀ h2pi).mp h1
              exact sub_le_iff_le_add.mpr (by linarith only [h2])
          have hpeq : polarDir θ' = polarDir θ := by
            dsimp only [polarDir, θ']
            have hrew : θ - 2 * Real.pi * (m_fl : ℝ) = θ + ((-m_fl : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; ring
            rw [hrew, Real.cos_add_int_mul_two_pi θ (-m_fl), Real.sin_add_int_mul_two_pi θ (-m_fl)]
          rw [← hpeq]; exact (le_abs_self _).trans ((hM θ' hθ'_mem).trans (le_max_left M 0))
        have hp : ‖polarDir θ‖ = 1 := by
          have hsq : ‖polarDir θ‖ ^ 2 = 1 := by rw [p2_norm_sq_eq]; simp [polarDir, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (polarDir θ)]
        have hp_le (i : Fin 2) : |polarDir θ i| ≤ 1 := by simpa [hp] using PiLp.norm_apply_le (polarDir θ) i
        have hξ_le (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ j
        have ht (i j : Fin 2) : |polarDir θ i * (a (ρ • polarDir θ) i j * ξ j)| ≤ |a (ρ • polarDir θ) i j| * ‖ξ‖ := by
          rw [abs_mul, abs_mul]
          calc |polarDir θ i| * (|a (ρ • polarDir θ) i j| * |ξ j|)
              ≤ 1 * (|a (ρ • polarDir θ) i j| * ‖ξ‖) :=
                mul_le_mul (hp_le i) (mul_le_mul_of_nonneg_left (hξ_le j) (abs_nonneg _)) (by positivity) zero_le_one
            _ = _ := one_mul _
        simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hsum_le ⊢
        calc |polarDir θ 0 * (a (ρ • polarDir θ) 0 0 * ξ 0 + a (ρ • polarDir θ) 0 1 * ξ 1) +
              polarDir θ 1 * (a (ρ • polarDir θ) 1 0 * ξ 0 + a (ρ • polarDir θ) 1 1 * ξ 1)|
            = |(polarDir θ 0 * (a (ρ • polarDir θ) 0 0 * ξ 0) + polarDir θ 0 * (a (ρ • polarDir θ) 0 1 * ξ 1)) +
              (polarDir θ 1 * (a (ρ • polarDir θ) 1 0 * ξ 0) + polarDir θ 1 * (a (ρ • polarDir θ) 1 1 * ξ 1))| := by
                congr 1; ring
          _ ≤ |polarDir θ 0 * (a (ρ • polarDir θ) 0 0 * ξ 0) + polarDir θ 0 * (a (ρ • polarDir θ) 0 1 * ξ 1)| +
              |polarDir θ 1 * (a (ρ • polarDir θ) 1 0 * ξ 0) + polarDir θ 1 * (a (ρ • polarDir θ) 1 1 * ξ 1)| :=
                abs_add_le _ _
          _ ≤ (|polarDir θ 0 * (a (ρ • polarDir θ) 0 0 * ξ 0)| + |polarDir θ 0 * (a (ρ • polarDir θ) 0 1 * ξ 1)|) +
              (|polarDir θ 1 * (a (ρ • polarDir θ) 1 0 * ξ 0)| + |polarDir θ 1 * (a (ρ • polarDir θ) 1 1 * ξ 1)|) :=
                add_le_add (abs_add_le _ _) (abs_add_le _ _)
          _ ≤ (|a (ρ • polarDir θ) 0 0| * ‖ξ‖ + |a (ρ • polarDir θ) 0 1| * ‖ξ‖) +
              (|a (ρ • polarDir θ) 1 0| * ‖ξ‖ + |a (ρ • polarDir θ) 1 1| * ‖ξ‖) :=
                add_le_add (add_le_add (ht 0 0) (ht 0 1)) (add_le_add (ht 1 0) (ht 1 1))
          _ = (|a (ρ • polarDir θ) 0 0| + |a (ρ • polarDir θ) 0 1| + (|a (ρ • polarDir θ) 1 0| + |a (ρ • polarDir θ) 1 1|)) * ‖ξ‖ := by
                ring
          _ ≤ max M 0 * ‖ξ‖ := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg ξ)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hpos_cr : 0 < (Ca + 1) * ρ := mul_pos (by linarith only [hCa_nn]) hρ.1
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hdiag_lim k).2 (ε / ((Ca + 1) * ρ)) (div_pos hε hpos_cr)] with n hn θ _
      rw [Real.dist_eq]; dsimp only [fn, fl]; rw [hv_grad_eq _ (hpol_in θ)]
      have hsub : ρ * matrixBilinearForm (a (ρ • polarDir θ)) (polarDir θ) (G_lim (ρ • polarDir θ)) -
          ρ * matrixBilinearForm (a (ρ • polarDir θ)) (polarDir θ) (∇ (v₀ (diag n)) (ρ • polarDir θ)) =
          ρ * matrixBilinearForm (a (ρ • polarDir θ)) (polarDir θ)
            (G_lim (ρ • polarDir θ) - ∇ (v₀ (diag n)) (ρ • polarDir θ)) := by
        rw [map_sub]; ring
      rw [hsub, abs_mul, abs_of_pos hρ.1]
      calc ρ * |matrixBilinearForm (a (ρ • polarDir θ)) (polarDir θ)
              (G_lim (ρ • polarDir θ) - ∇ (v₀ (diag n)) (ρ • polarDir θ))|
          ≤ ρ * (Ca * ‖G_lim (ρ • polarDir θ) - ∇ (v₀ (diag n)) (ρ • polarDir θ)‖) :=
            mul_le_mul_of_nonneg_left (hCa θ _) hρ.1.le
        _ ≤ (Ca + 1) * ρ * dist (G_lim (ρ • polarDir θ)) (∇ (v₀ (diag n)) (ρ • polarDir θ)) := by
            rw [dist_eq_norm]; nlinarith [norm_nonneg (G_lim (ρ • polarDir θ) - ∇ (v₀ (diag n)) (ρ • polarDir θ)), hρ.1]
        _ < (Ca + 1) * ρ * (ε / ((Ca + 1) * ρ)) := mul_lt_mul_of_pos_left (hn _ (hpol_mem θ)) hpos_cr
        _ = ε := mul_div_cancel₀ _ hpos_cr.ne'
    have hcont_fl : Continuous fl := by
      have hpol_c : Continuous (fun θ : ℝ ↦ ρ • polarDir θ) :=
        (continuous_const (y := ρ)).smul
          ((Real.continuous_cos.smul (continuous_const (y := p2E0))).add
            (Real.continuous_sin.smul (continuous_const (y := p2E1))))
      have hg_c : ContinuousOn (∇ v_lim) (annulusOpen 0 r₀ : Set P2) :=
        continuousOn_gradient_p2 (annulusOpen 0 r₀).isOpen hv_cinf_and_div.1
      have hc_a (i j : Fin 2) : Continuous (fun θ : ℝ ↦ a (ρ • polarDir θ) i j) :=
        (ha_smooth i j).continuousOn.comp_continuous hpol_c fun θ ↦ by
          have h1 := mem_annulusOpen.mp (hpol_in θ)
          exact ⟨by rw [Metric.mem_ball, dist_zero_right]; exact h1.2.trans (by norm_num [r₀]),
            fun h0 ↦ by rw [mem_singleton_iff] at h0; rw [h0, norm_zero] at h1; exact h1.1.false⟩
      have hc_g (j : Fin 2) : Continuous (fun θ : ℝ ↦ (∇ v_lim (ρ • polarDir θ)) j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hg_c.comp_continuous hpol_c hpol_in)
      have heq : fl = fun θ ↦ ρ * (Real.cos θ * (a (ρ • polarDir θ) 0 0 * (∇ v_lim (ρ • polarDir θ)) 0 +
          a (ρ • polarDir θ) 0 1 * (∇ v_lim (ρ • polarDir θ)) 1) +
          Real.sin θ * (a (ρ • polarDir θ) 1 0 * (∇ v_lim (ρ • polarDir θ)) 0 +
          a (ρ • polarDir θ) 1 1 * (∇ v_lim (ρ • polarDir θ)) 1)) := by
        ext θ; simp [fl, matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, polarDir, p2E0, p2E1]
      rw [heq]
      exact continuous_const.mul
        ((Real.continuous_cos.mul (((hc_a 0 0).mul (hc_g 0)).add ((hc_a 0 1).mul (hc_g 1)))).add
          (Real.continuous_sin.mul (((hc_a 1 0).mul (hc_g 0)).add ((hc_a 1 1).mul (hc_g 1)))))
    have hfl_tend : Tendsto (fun n ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, fn n θ) atTop
        (𝓝 (∫ θ in (0 : ℝ)..2 * Real.pi, fl θ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hunif (ε / (4 * Real.pi)) (div_pos hε (by positivity)))
      refine ⟨max k N₁, fun n hn ↦ ?_⟩
      have hε_lt : ε₀ (diag n) < ρ := by
        have h1 : ε₀ (diag n) < r₁ / ((k : ℝ) + 2) := by
          dsimp only [ε₀, r₁]
          have : (k : ℝ) + 2 < (diag n : ℝ) + 4 := by
            have := ((le_max_left k N₁).trans hn).trans (hdiag_mono.id_le n); exact_mod_cast (by omega : k + 2 < diag n + 4)
          exact div_lt_div_of_pos_left (by norm_num) (by positivity) this
        exact h1.trans hρ_lo
      have hcont_n : Continuous (fn n) := by
        have hpol_c : Continuous (fun θ : ℝ ↦ ρ • polarDir θ) :=
          (continuous_const (y := ρ)).smul
            ((Real.continuous_cos.smul (continuous_const (y := p2E0))).add
              (Real.continuous_sin.smul (continuous_const (y := p2E1))))
        have hg_c : ContinuousOn (∇ (v₀ (diag n))) (annulusOpen (ε₀ (diag n)) r₀ : Set P2) :=
          continuousOn_gradient_p2 (annulusOpen _ _).isOpen (contDiffOn_const.mul (hg₀_cd (diag n)))
        have hmem_n : ∀ θ : ℝ, ρ • polarDir θ ∈ (annulusOpen (ε₀ (diag n)) r₀ : Set P2) := fun θ ↦ by
          have hp : ‖polarDir θ‖ = 1 := by
            have hsq : ‖polarDir θ‖ ^ 2 = 1 := by rw [p2_norm_sq_eq]; simp [polarDir, Real.cos_sq_add_sin_sq]
            nlinarith [norm_nonneg (polarDir θ)]
          have hn' : ‖ρ • polarDir θ‖ = ρ := by rw [norm_smul, Real.norm_of_nonneg hρ.1.le, hp, mul_one]
          exact mem_annulusOpen.mpr ⟨by rw [hn']; exact hε_lt, by rw [hn']; exact hρ.2⟩
        have hc_a (i j : Fin 2) : Continuous (fun θ : ℝ ↦ a (ρ • polarDir θ) i j) :=
          (ha_smooth i j).continuousOn.comp_continuous hpol_c fun θ ↦ by
            have h1 := mem_annulusOpen.mp (hpol_in θ)
            exact ⟨by rw [Metric.mem_ball, dist_zero_right]; exact h1.2.trans (by norm_num [r₀]),
              fun h0 ↦ by rw [mem_singleton_iff] at h0; rw [h0, norm_zero] at h1; exact h1.1.false⟩
        have hc_g (j : Fin 2) : Continuous (fun θ : ℝ ↦ (∇ (v₀ (diag n)) (ρ • polarDir θ)) j) :=
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hg_c.comp_continuous hpol_c hmem_n)
        have heq : fn n = fun θ ↦ ρ * (Real.cos θ * (a (ρ • polarDir θ) 0 0 * (∇ (v₀ (diag n)) (ρ • polarDir θ)) 0 +
            a (ρ • polarDir θ) 0 1 * (∇ (v₀ (diag n)) (ρ • polarDir θ)) 1) +
            Real.sin θ * (a (ρ • polarDir θ) 1 0 * (∇ (v₀ (diag n)) (ρ • polarDir θ)) 0 +
            a (ρ • polarDir θ) 1 1 * (∇ (v₀ (diag n)) (ρ • polarDir θ)) 1)) := by
          ext θ; simp [fn, matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, polarDir, p2E0, p2E1]
        rw [heq]
        exact continuous_const.mul
          ((Real.continuous_cos.mul (((hc_a 0 0).mul (hc_g 0)).add ((hc_a 0 1).mul (hc_g 1)))).add
            (Real.continuous_sin.mul (((hc_a 1 0).mul (hc_g 0)).add ((hc_a 1 1).mul (hc_g 1)))))
      rw [Real.dist_eq, ← intervalIntegral.integral_sub (hcont_n.intervalIntegrable _ _) (hcont_fl.intervalIntegrable _ _)]
      have hbd : ‖∫ θ in (0 : ℝ)..2 * Real.pi, (fn n θ - fl θ)‖ ≤ (ε / (4 * Real.pi)) * |2 * Real.pi - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ by
          have hmem : θ ∈ uIcc (0 : ℝ) (2 * Real.pi) :=
            ⟨(min_eq_left h2pi.le).symm ▸ hθ.1.le, (max_eq_right h2pi.le).symm ▸ hθ.2⟩
          have hd := hN₁ n ((le_max_right k N₁).trans hn) θ hmem
          rw [Real.dist_eq] at hd; rw [Real.norm_eq_abs, abs_sub_comm]; exact hd.le
      rw [Real.norm_eq_abs] at hbd
      calc |∫ θ in (0 : ℝ)..2 * Real.pi, (fn n θ - fl θ)|
          ≤ (ε / (4 * Real.pi)) * |2 * Real.pi - 0| := hbd
        _ = ε / 2 := by rw [sub_zero, abs_of_pos h2pi]; field_simp [Real.pi_pos.ne']; ring
        _ < ε := half_lt_self hε
    have hconst : ∀ᶠ n in atTop, ∫ θ in (0 : ℝ)..2 * Real.pi, fn n θ = -(2 * Real.pi) := by
      filter_upwards [Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ hn⟩] with n hn
      have hε_lt : ε₀ (diag n) < ρ := by
        have h1 : ε₀ (diag n) < r₁ / ((k : ℝ) + 2) := by
          dsimp only [ε₀, r₁]
          have : (k : ℝ) + 2 < (diag n : ℝ) + 4 := by
            have := hn.trans (hdiag_mono.id_le n); exact_mod_cast (by omega : k + 2 < diag n + 4)
          exact div_lt_div_of_pos_left (by norm_num) (by positivity) this
        exact h1.trans hρ_lo
      have := hv₀_flux_all (diag n) ρ ⟨hε_lt, hρ.2⟩
      dsimp only [fluxAt] at this
      have heq_f : ∫ θ in (0 : ℝ)..2 * Real.pi, fn n θ =
          ∫ θ in (0 : ℝ)..2 * Real.pi, ρ * dotProduct (polarDir θ).ofLp (a (ρ • polarDir θ) *ᵥ (∇ (v₀ (diag n)) (ρ • polarDir θ)).ofLp) :=
        intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [fn]; rw [matrixBilinearForm_apply]
      rw [heq_f]; linarith
    have hfl_eq : fluxAt a v_lim ρ = -∫ θ in (0 : ℝ)..2 * Real.pi, fl θ := by
      dsimp only [fluxAt]; congr 1
      exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [fl]; rw [matrixBilinearForm_apply]
    rw [hfl_eq, tendsto_nhds_unique hfl_tend (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)), neg_neg]
  have hv_out_zero : ∀ x ∈ Metric.sphere (0 : P2) r₀,
      Tendsto v_lim (𝓝[(annulusOpen 0 r₀ : Set P2)] x) (𝓝 0) := by
    intro x hx
    have hle_ev : ∀ᶠ y in 𝓝[(annulusOpen 0 r₀ : Set P2)] x, 0 ≤ v_lim y ∧ v_lim y ≤ K₁ * g_cap y := by
      have hnhds : {y : P2 | r₁ < ‖y‖} ∈ 𝓝 x :=
        isOpen_lt continuous_const continuous_norm |>.mem_nhds (by
          change r₁ < ‖x‖; rw [show ‖x‖ = r₀ by simpa [Metric.mem_sphere, dist_zero_right] using hx]; norm_num [r₀, r₁])
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with y hy_r hy_Ω
      refine ⟨(hv_pos y hy_Ω).le, ?_⟩
      obtain ⟨k, hxk⟩ := hex_k y hy_Ω
      have hy_K : y ∈ K k := ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusOpen.mp hxk).2.le,
        by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (mem_annulusOpen.mp hxk).1.le⟩
      exact le_of_tendsto ((hdiag_lim k).1.tendsto_at hy_K) (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦
        houter_le (diag n) (hn.trans (hdiag_mono.id_le n)) y (mem_annulusOpen.mpr ⟨hy_r, (mem_annulusOpen.mp hy_Ω).2⟩)⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (hle_ev.mono fun _ h ↦ h.1) (hle_ev.mono fun _ h ↦ h.2)
    have hsub_ev : 𝓝[(annulusOpen 0 r₀ : Set P2)] x ≤ 𝓝[(annulusOpen r₁ r₀ : Set P2)] x :=
      le_inf (nhdsWithin_le_nhds) (le_principal_iff.mpr (by
        have hnhds : {y : P2 | r₁ < ‖y‖} ∈ 𝓝 x :=
          isOpen_lt continuous_const continuous_norm |>.mem_nhds (by
            change r₁ < ‖x‖; rw [show ‖x‖ = r₀ by simpa [Metric.mem_sphere, dist_zero_right] using hx]; norm_num [r₀, r₁])
        filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with y hy1 hy2
        exact mem_annulusOpen.mpr ⟨hy1, (mem_annulusOpen.mp hy2).2⟩))
    simpa using ((hgc_out x hx).mono_left hsub_ev).const_mul K₁
  have hflux_seq : ∀ n, ∀ ρ ∈ Ioo (ε_seq n) r₀, fluxAt a (g_seq n) ρ = F_seq n := fun n ↦ hflux₀ (diag n)
  have hE_seq : ∀ n, ∫ x in (annulusOpen (ε_seq n) r₀ : Set P2),
      matrixBilinearForm (a x) (∇ (g_seq n) x) (∇ (g_seq n) x) = F_seq n := fun n ↦ by
    dsimp only [F_seq, g_seq, ε_seq]
    rw [hF₀_eq (diag n), energyFormH1_zero_zero_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [hwg₀_grad (diag n)] with x hx; rw [hx]
  exact ⟨ε_seq, g_seq, F_seq, v_lim,
    fun n ↦ ⟨hε₀_pos (diag n), hε₀_lt (diag n)⟩,
    hε₀_tendsto.comp hdiag_mono.tendsto_atTop,
    fun n ↦ hF₀_pos (diag n),
    hF₀_tendsto.comp hdiag_mono.tendsto_atTop,
    fun n ↦ hg₀_cd (diag n),
    fun n x hx ↦ ⟨hg₀_div (diag n) x hx, hg₀_bd (diag n) x hx⟩,
    fun n ↦ hg₀_in (diag n),
    fun n ↦ hg₀_out (diag n),
    hflux_seq, hE_seq, hv_cinf_and_div.1,
    fun x hx ↦ ⟨hv_cinf_and_div.2 x hx, hv_pos x hx⟩,
    hv_flux, hv_out_zero, fun k ↦ ⟨(hdiag_lim k).1,
      (hdiag_lim k).2.congr_right fun x hx ↦
        (hv_grad_eq x (mem_annulusOpen.mpr
          ⟨(div_pos (by norm_num [r₁]) (by positivity) : (0 : ℝ) < r₁ / ((k : ℝ) + 2)).trans_le
             (by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx.2),
           lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1)
             (sub_lt_self r₀ (div_pos (by norm_num [r₁]) (by positivity)))⟩)).symm⟩⟩

end LimitPotential

/-! ## Section 5: Isothermal charts, harmonic conjugate exponential, and uniformization -/

section IsothermalCharts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Real-linear normalizer `L₀ : ℂ ≃L[ℝ] ℂ` sending `1 ↦ 1` and `a + b I ↦ I` (for `b ≠ 0`). -/
private noncomputable def normalizerCLE (a b : ℝ) (hb : b ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w ↦ ((w.re - (a / b) * w.im : ℝ) : ℂ) + ((w.im / b : ℝ) : ℂ) * Complex.I
      invFun := fun u ↦ ((u.re + a * u.im : ℝ) : ℂ) + ((b * u.im : ℝ) : ℂ) * Complex.I
      left_inv := fun w ↦ by
        apply Complex.ext
        · simp; field_simp [hb]; ring
        · simp; field_simp [hb]
      right_inv := fun u ↦ by
        apply Complex.ext
        · simp; field_simp [hb]; ring
        · simp; field_simp [hb]
      map_add' := fun w₁ w₂ ↦ by apply Complex.ext <;> simp <;> ring
      map_smul' := fun r w ↦ by apply Complex.ext <;> simp <;> ring }

private lemma normalizerCLE_apply_one (a b : ℝ) (hb : b ≠ 0) :
    normalizerCLE a b hb 1 = 1 := by
  apply Complex.ext <;> simp [normalizerCLE]

private lemma normalizerCLE_apply_pair (a b : ℝ) (hb : b ≠ 0) :
    normalizerCLE a b hb ((a : ℂ) + (b : ℂ) * Complex.I) = Complex.I := by
  apply Complex.ext <;> simp [normalizerCLE, hb]

/-- Smooth radial cutoff on `ℂ` equal to `1` on `closedBall 0 (1/2)` and `0` outside `ball 0 (3/4)`. -/
private noncomputable def unitCutoffC (w : ℂ) : ℝ :=
  1 - Real.smoothTransition ((‖w‖ - (1 / 2 : ℝ)) / (1 / 4 : ℝ))

private lemma unitCutoffC_one {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : unitCutoffC w = 1 := by
  have hle : (‖w‖ - (1 / 2 : ℝ)) / (1 / 4 : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (by norm_num)
  dsimp only [unitCutoffC]; rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

private lemma unitCutoffC_zero {w : ℂ} (hw : 3 / 4 ≤ ‖w‖) : unitCutoffC w = 0 := by
  have hge : 1 ≤ (‖w‖ - (1 / 2 : ℝ)) / (1 / 4 : ℝ) := (one_le_div (by norm_num)).mpr (by linarith)
  dsimp only [unitCutoffC]; rw [Real.smoothTransition.one_of_one_le hge, sub_self]

private lemma unitCutoffC_mem_Icc (w : ℂ) : unitCutoffC w ∈ Icc (0 : ℝ) 1 := by
  dsimp only [unitCutoffC]
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

private lemma contDiff_unitCutoffC : ContDiff ℝ ∞ unitCutoffC := by
  refine contDiff_iff_contDiffAt.mpr fun w ↦ ?_
  by_cases hw : ‖w‖ < 1 / 2
  · refine contDiffAt_const (c := (1 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with z hz
    exact unitCutoffC_one (le_of_lt hz)
  · have hne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw; norm_num at hw
    exact contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp w
      (((contDiffAt_norm ℝ hne).sub contDiffAt_const).div_const _))

omit [FiniteDimensional ℝ E] in
/-- Smoothness of `hodgeACS f ∘ p2ToComplex.symm` as a map `ℂ → (ℂ →L[ℝ] ℂ)` on an open set `U`
where `f` is smooth and immersed. -/
private lemma contDiffOn_hodgeACS_complex {f : P2 → E} {U : Set P2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (himm : ∀ x ∈ U, Injective (fderiv ℝ f x)) :
    ContDiffOn ℝ ∞ (fun z : ℂ ↦ hodgeACS f (p2ToComplex.symm z)) (p2ToComplex '' U) := by
  have hpb := contDiffOn_pb_and_hodgeMatrix hU hf himm
  have hmem : ∀ z ∈ p2ToComplex '' U, p2ToComplex.symm z ∈ U := by
    rintro _ ⟨x, hx, rfl⟩; rw [p2ToComplex.symm_apply_apply]; exact hx
  have h11 : ContDiffOn ℝ ∞ (fun z : ℂ ↦ pbG11 f (p2ToComplex.symm z)) (p2ToComplex '' U) :=
    hpb.1.comp p2ToComplex.symm.contDiff.contDiffOn hmem
  have h12 : ContDiffOn ℝ ∞ (fun z : ℂ ↦ pbG12 f (p2ToComplex.symm z)) (p2ToComplex '' U) :=
    hpb.2.1.comp p2ToComplex.symm.contDiff.contDiffOn hmem
  have h22 : ContDiffOn ℝ ∞ (fun z : ℂ ↦ pbG22 f (p2ToComplex.symm z)) (p2ToComplex '' U) :=
    hpb.2.2.1.comp p2ToComplex.symm.contDiff.contDiffOn hmem
  have hs : ContDiffOn ℝ ∞ (fun z : ℂ ↦ pbAreaDensity f (p2ToComplex.symm z)) (p2ToComplex '' U) :=
    hpb.2.2.2.2.1.comp p2ToComplex.symm.contDiff.contDiffOn hmem
  have hs_ne : ∀ z ∈ p2ToComplex '' U, pbAreaDensity f (p2ToComplex.symm z) ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩; rw [p2ToComplex.symm_apply_apply]; exact (pbAreaDensity_pos (himm x hx)).ne'
  have hc_a11 : ContDiffOn ℝ ∞ (fun z : ℂ ↦ pbG22 f (p2ToComplex.symm z) / pbAreaDensity f (p2ToComplex.symm z)) (p2ToComplex '' U) :=
    h22.div hs hs_ne
  have hc_a12 : ContDiffOn ℝ ∞ (fun z : ℂ ↦ -pbG12 f (p2ToComplex.symm z) / pbAreaDensity f (p2ToComplex.symm z)) (p2ToComplex '' U) :=
    h12.neg.div hs hs_ne
  have hc_a22 : ContDiffOn ℝ ∞ (fun z : ℂ ↦ pbG11 f (p2ToComplex.symm z) / pbAreaDensity f (p2ToComplex.symm z)) (p2ToComplex '' U) :=
    h11.div hs hs_ne
  have hvec1 : ContDiffOn ℝ ∞ (fun z : ℂ ↦
      (((-pbG12 f (p2ToComplex.symm z) / pbAreaDensity f (p2ToComplex.symm z) : ℝ) : ℂ) +
       ((pbG11 f (p2ToComplex.symm z) / pbAreaDensity f (p2ToComplex.symm z) : ℝ) : ℂ) * Complex.I))
      (p2ToComplex '' U) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hc_a12).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hc_a22).mul (contDiffOn_const (c := Complex.I)))
  have hvec2 : ContDiffOn ℝ ∞ (fun z : ℂ ↦
      ((-(pbG22 f (p2ToComplex.symm z) / pbAreaDensity f (p2ToComplex.symm z)) : ℝ) : ℂ) -
       ((-pbG12 f (p2ToComplex.symm z) / pbAreaDensity f (p2ToComplex.symm z) : ℝ) : ℂ) * Complex.I)
      (p2ToComplex '' U) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hc_a11.neg).sub
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hc_a12).mul (contDiffOn_const (c := Complex.I)))
  have hsmul1 := (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).contDiff.comp_contDiffOn hvec1
  have hsmul2 := (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).contDiff.comp_contDiffOn hvec2
  exact (hsmul1.add hsmul2).congr fun z _ ↦ by
    ext v; simp [hodgeACS, Complex.real_smul, sub_eq_add_neg]

omit [FiniteDimensional ℝ E] in
/-- **Local `C¹` isothermal coordinate chart** around any point `x₀ ∈ U` for a smooth immersion
`f : P2 → E`, via the Beltrami solver `Beltrami.exists_isComplexLinear_chart` with rescaling. -/
private lemma exists_isothermal_chart_at {f : P2 → E} {U : Set P2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (himm : ∀ x ∈ U, Injective (fderiv ℝ f x))
    {x₀ : P2} (hx₀ : x₀ ∈ U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      p2ToComplex x₀ ∈ e.source ∧
      e.source ⊆ p2ToComplex '' U ∧
      e (p2ToComplex x₀) = 0 ∧
      ContDiffOn ℝ 1 (⇑e) e.source ∧
      ContDiffOn ℝ 1 (⇑e.symm) e.target ∧
      (∀ z ∈ e.source, ∀ v : ℂ,
        fderiv ℝ (⇑e) z (hodgeACS f (p2ToComplex.symm z) v) = Complex.I * fderiv ℝ (⇑e) z v) ∧
      (∀ w ∈ e.target, ∀ u : ℂ,
        fderiv ℝ (⇑e.symm) w (Complex.I * u) =
          hodgeACS f (p2ToComplex.symm (e.symm w)) (fderiv ℝ (⇑e.symm) w u)) := by
  classical
  let z₀ : ℂ := p2ToComplex x₀
  let a₀ : ℝ := -pbG12 f x₀ / pbAreaDensity f x₀
  let b₀ : ℝ := pbG11 f x₀ / pbAreaDensity f x₀
  have hb₀_pos : 0 < b₀ := div_pos (pbG11_pos (himm x₀ hx₀)) (pbAreaDensity_pos (himm x₀ hx₀))
  let L₀ : ℂ ≃L[ℝ] ℂ := normalizerCLE a₀ b₀ hb₀_pos.ne'
  have hL₀_J0 : ∀ v : ℂ, L₀ (hodgeACS f x₀ v) = Complex.I * L₀ v := by
    have h1 : L₀ (hodgeACS f x₀ 1) = Complex.I := by
      rw [hodgeACS_apply_one]; exact normalizerCLE_apply_pair a₀ b₀ hb₀_pos.ne'
    intro v
    have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by apply Complex.ext <;> simp
    have hL1 : L₀ 1 = 1 := normalizerCLE_apply_one a₀ b₀ hb₀_pos.ne'
    have hL1_im : L₀ (hodgeACS f x₀ Complex.I) = Complex.I * L₀ Complex.I := by
      have hpair : a₀ • (1 : ℂ) + b₀ • Complex.I = hodgeACS f x₀ 1 := by
        rw [hodgeACS_apply_one]; simp [Complex.real_smul, a₀, b₀]
      have hsq : a₀ • hodgeACS f x₀ 1 + b₀ • hodgeACS f x₀ Complex.I = -1 := by
        calc a₀ • hodgeACS f x₀ 1 + b₀ • hodgeACS f x₀ Complex.I
            = hodgeACS f x₀ (a₀ • (1 : ℂ) + b₀ • Complex.I) := by rw [map_add, map_smul, map_smul]
          _ = hodgeACS f x₀ (hodgeACS f x₀ 1) := by rw [hpair]
          _ = -1 := hodgeACS_sq (himm x₀ hx₀) 1
      have hLsq : a₀ • Complex.I + b₀ • L₀ (hodgeACS f x₀ Complex.I) = -1 := by
        have := congrArg L₀ hsq
        rw [map_add, map_smul, map_smul, h1, map_neg, hL1] at this
        exact this
      have hLI_rel : a₀ • (1 : ℂ) + b₀ • L₀ Complex.I = Complex.I := by
        have := congrArg L₀ hpair
        rw [map_add, map_smul, map_smul, hL1, h1] at this
        exact this
      have hb_eq : b₀ • L₀ (hodgeACS f x₀ Complex.I) = b₀ • (Complex.I * L₀ Complex.I) := by
        have h2 : b₀ • (Complex.I * L₀ Complex.I) = Complex.I * (b₀ • L₀ Complex.I) := by
          simp [Complex.real_smul]; ring
        rw [h2]
        have hLI' : b₀ • L₀ Complex.I = Complex.I - a₀ • (1 : ℂ) := eq_sub_of_add_eq' hLI_rel
        have hLsq' : b₀ • L₀ (hodgeACS f x₀ Complex.I) = -1 - a₀ • Complex.I := eq_sub_of_add_eq' hLsq
        rw [hLI', hLsq']
        simp only [Complex.real_smul]; ring_nf; rw [Complex.I_sq]; ring
      exact smul_right_injective ℂ hb₀_pos.ne' hb_eq
    rw [hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, hL1_im,
      map_add, map_smul, map_smul, hL1]
    simp only [Complex.real_smul]; ring
  -- Domain radius `r_dom > 0` where `z₀ + L₀.symm w ∈ p2ToComplex '' U`.
  have hUC_open : IsOpen (p2ToComplex '' U) := p2ToComplex.toHomeomorph.isOpenMap U hU
  have hW_open : IsOpen ((fun w : ℂ ↦ z₀ + L₀.symm w) ⁻¹' (p2ToComplex '' U)) :=
    hUC_open.preimage (continuous_const.add L₀.symm.continuous)
  have h0_W : (0 : ℂ) ∈ (fun w : ℂ ↦ z₀ + L₀.symm w) ⁻¹' (p2ToComplex '' U) :=
    ⟨x₀, hx₀, by simp [z₀]⟩
  obtain ⟨r_dom, hr_dom_pos, hr_dom_sub⟩ := Metric.isOpen_iff.mp hW_open 0 h0_W
  -- Define the normalized family `J_L : ℂ → AlmostComplexStructure ℂ` (equal to `I` at `0`).
  let J_L_clm : ℂ → (ℂ →L[ℝ] ℂ) := fun w ↦
    L₀.toContinuousLinearMap.comp ((hodgeACS f (p2ToComplex.symm (z₀ + L₀.symm w))).comp L₀.symm.toContinuousLinearMap)
  have hJ_L_cd : ContDiffOn ℝ ∞ J_L_clm (ball (0 : ℂ) r_dom) := by
    have h1 := (contDiffOn_hodgeACS_complex hU hf himm).comp
      (contDiffOn_const.add L₀.symm.contDiff.contDiffOn) (fun w hw ↦ hr_dom_sub hw)
    let conjCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
      (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ L₀.toContinuousLinearMap).comp
        ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip L₀.symm.toContinuousLinearMap)
    exact conjCLM.contDiff.comp_contDiffOn h1
  have hJ_L_0 : J_L_clm 0 = LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap := by
    ext v
    have harg : p2ToComplex.symm (z₀ + L₀.symm 0) = x₀ := by
      rw [map_zero, add_zero]; exact p2ToComplex.symm_apply_apply x₀
    calc J_L_clm 0 v = L₀ (hodgeACS f (p2ToComplex.symm (z₀ + L₀.symm 0)) (L₀.symm v)) := rfl
      _ = L₀ (hodgeACS f x₀ (L₀.symm v)) := by rw [harg]
      _ = Complex.I * L₀ (L₀.symm v) := hL₀_J0 (L₀.symm v)
      _ = Complex.I * v := by rw [L₀.apply_symm_apply]
      _ = (LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap) v := by
          simp [AlmostComplexStructure.ofComplexModule_apply]
  -- Pick `r₁ ∈ (0, r_dom)` such that `(J_L_clm w 1).im > 0` on `ball 0 r₁`.
  have him_cont : ContinuousOn (fun w : ℂ ↦ (J_L_clm w 1).im) (ball (0 : ℂ) r_dom) :=
    Complex.imCLM.continuous.comp_continuousOn
      (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous).comp_continuousOn hJ_L_cd.continuousOn)
  have him_0 : (J_L_clm 0 1).im = 1 := by rw [hJ_L_0]; simp
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp
    (him_cont.isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := (0 : ℝ)))) 0
    ⟨mem_ball_self hr_dom_pos, show (J_L_clm 0 1).im ∈ Ioi 0 by rw [him_0]; norm_num⟩
  let J_L : ℂ → AlmostComplexStructure ℂ := fun w ↦
    if hw : w ∈ ball (0 : ℂ) r_dom then
      { toLinearMap := (J_L_clm w).toLinearMap
        square_neg := LinearMap.ext fun v ↦ by
          have hx : p2ToComplex.symm (z₀ + L₀.symm w) ∈ U := by
            have hmem : z₀ + L₀.symm w ∈ p2ToComplex '' U := hr_dom_sub hw
            obtain ⟨x, hxU, hxe⟩ := hmem; rw [← hxe, p2ToComplex.symm_apply_apply]; exact hxU
          change L₀ (hodgeACS f _ (L₀.symm (L₀ (hodgeACS f _ (L₀.symm v))))) = -v
          rw [L₀.symm_apply_apply, hodgeACS_sq (himm _ hx), map_neg, L₀.apply_symm_apply] }
    else AlmostComplexStructure.ofComplexModule ℂ
  have hJ_L_tames : ∀ w ∈ ball (0 : ℂ) r₁, stdComplexSymplecticForm.Tames (J_L w) := fun w hw ↦ by
    have hwd : w ∈ ball (0 : ℂ) r_dom := (hr₁_sub hw).1
    rw [stdComplexSymplecticForm_tames_iff_im_pos]
    dsimp only [J_L]; rw [dite_eq_left hwd]
    exact (hr₁_sub hw).2
  -- Scalar Beltrami coefficient `μ₀` is `C^∞` on `ball 0 r₁` and vanishes at `0`.
  let μ₀ : ℂ → ℂ := fun w ↦
    if hw : w ∈ ball (0 : ℂ) r₁ then (Beltrami.coefficientEquiv ⟨J_L w, hJ_L_tames w hw⟩).val else 0
  have hμ₀_0 : μ₀ 0 = 0 := by
    dsimp only [μ₀]; rw [dite_eq_left (mem_ball_self hr₁_pos)]
    have heq : J_L 0 = AlmostComplexStructure.ofComplexModule ℂ := by
      apply AlmostComplexStructure.ext; intro v
      dsimp only [J_L]; rw [dite_eq_left (mem_ball_self hr_dom_pos)]
      exact DFunLike.congr_fun hJ_L_0 v
    have hsub : (⟨J_L 0, hJ_L_tames 0 (mem_ball_self hr₁_pos)⟩ :
        {J : AlmostComplexStructure ℂ // stdComplexSymplecticForm.Tames J}) =
        ⟨AlmostComplexStructure.ofComplexModule ℂ, stdComplexSymplecticForm_tames⟩ :=
      Subtype.ext heq
    rw [hsub]; exact Beltrami.coefficientEquiv_std
  have hμ₀_cd : ContDiffOn ℝ ∞ μ₀ (ball (0 : ℂ) r₁) := by
    let J_tot : ℂ → AlmostComplexStructure ℂ := fun w ↦
      if hw : w ∈ ball (0 : ℂ) r₁ then J_L w else AlmostComplexStructure.ofComplexModule ℂ
    have hJt_tames : ∀ w, stdComplexSymplecticForm.Tames (J_tot w) := fun w ↦ by
      dsimp only [J_tot]; split_ifs with hw
      · exact hJ_L_tames w hw
      · exact stdComplexSymplecticForm_tames
    intro w hw
    have hJs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
        (fun u ↦ LinearMap.toContinuousLinearMap (J_tot u).toLinearMap) w := by
      have hcd_w : ContDiffAt ℝ ∞ J_L_clm w :=
        hJ_L_cd.contDiffAt (isOpen_ball.mem_nhds (hr₁_sub hw).1)
      have hev : (fun u ↦ LinearMap.toContinuousLinearMap (J_tot u).toLinearMap) =ᶠ[𝓝 w] J_L_clm := by
        filter_upwards [isOpen_ball.mem_nhds hw] with u hu
        ext v; dsimp only [J_tot, J_L]
        rw [dite_eq_left hu, dite_eq_left (hr₁_sub hu).1]; rfl
      exact (hcd_w.congr_of_eventuallyEq hev).contMDiffAt
    have hμt := Beltrami.contMDiffAt_coefficient hJt_tames hJs
    have hμ_ev : μ₀ =ᶠ[𝓝 w] fun u ↦ (Beltrami.coefficientEquiv ⟨J_tot u, hJt_tames u⟩).val := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      dsimp only [μ₀]; rw [dite_eq_left hu]
      have hJeq : J_L u = J_tot u := by dsimp only [J_tot]; rw [dite_eq_left hu]
      exact congrArg (fun x : {J : AlmostComplexStructure ℂ // stdComplexSymplecticForm.Tames J} ↦
        (Beltrami.coefficientEquiv x).val) (Subtype.ext hJeq)
    exact (hμt.contDiffAt.congr_of_eventuallyEq hμ_ev).contDiffWithinAt
  -- Bound `‖fderiv μ₀‖ ≤ M_μ` on `closedBall 0 (r₁ / 2)`.
  have hcb_sub : closedBall (0 : ℂ) (r₁ / 2) ⊆ ball (0 : ℂ) r₁ := closedBall_subset_ball (half_lt_self hr₁_pos)
  obtain ⟨M_μ0, hM_μ0⟩ := (isCompact_closedBall (0 : ℂ) (r₁ / 2)).exists_bound_of_continuousOn
    ((hμ₀_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hcb_sub)
  let M_μ : ℝ := max M_μ0 0 + 1
  have hM_μ_pos : 0 < M_μ := by positivity
  have hμ₀_fd_le : ∀ w ∈ closedBall (0 : ℂ) (r₁ / 2), ‖fderiv ℝ μ₀ w‖ ≤ M_μ := fun w hw ↦
    (hM_μ0 w hw).trans ((le_max_left _ _).trans (by linarith))
  have hμ₀_val_le : ∀ w ∈ closedBall (0 : ℂ) (r₁ / 2), ‖μ₀ w‖ ≤ M_μ * ‖w‖ := fun w hw ↦ by
    have := (convex_closedBall (0 : ℂ) (r₁ / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu ↦ (hμ₀_cd.contDiffAt (isOpen_ball.mem_nhds (hcb_sub hu))).differentiableAt (by simp))
      hμ₀_fd_le (mem_closedBall_self (half_pos hr₁_pos).le) hw
    simpa [hμ₀_0] using this
  -- Bound `‖fderiv unitCutoffC‖ ≤ M_χ` on `closedBall 0 1`.
  obtain ⟨M_χ0, hM_χ0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((contDiff_unitCutoffC.continuous_fderiv (by simp)).continuousOn)
  let M_χ : ℝ := max M_χ0 0 + 1
  have hM_χ_pos : 0 < M_χ := by positivity
  have hχ_fd_le : ∀ w : ℂ, ‖fderiv ℝ unitCutoffC w‖ ≤ M_χ := fun w ↦ by
    by_cases hw : ‖w‖ ≤ 1
    · exact (hM_χ0 w (by simpa [mem_closedBall, dist_zero_right] using hw)).trans
        ((le_max_left _ _).trans (by linarith))
    · have hgt : 3 / 4 < ‖w‖ := by linarith
      have hev : unitCutoffC =ᶠ[𝓝 w] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with u hu
        exact unitCutoffC_zero hu.le
      rw [hev.fderiv_eq, fderiv_const_apply]; simpa using hM_χ_pos.le
  -- Apply `Beltrami.exists_isComplexLinear_chart` with fixed `α = 1/2`, `c = 0`, `r = 1`.
  let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  obtain ⟨δ₀, hδ₀_pos, C_bel, hbel⟩ := Beltrami.exists_isComplexLinear_chart (α := α) (r := 1)
    (by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2))
    (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)) (0 : ℂ) zero_lt_one
  let δ : ℝ := min δ₀ (1 / (2 * ((C_bel : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos one_pos (by positivity))
  let K_lip : ℝ := (M_χ + 1) * M_μ
  have hK_lip_pos : 0 < K_lip := by positivity
  let C_norm : ℝ := M_μ + max K_lip (2 * M_μ)
  have hC_norm_pos : 0 < C_norm := by positivity
  let s : ℝ := min (r₁ / 2) (δ / (2 * C_norm))
  have hs_pos : 0 < s := lt_min (half_pos hr₁_pos) (div_pos hδ_pos (by positivity))
  have hs_le_r : s ≤ r₁ / 2 := min_le_left _ _
  have hs_norm_lt : C_norm * s < δ := by
    have h1 : s ≤ δ / (2 * C_norm) := min_le_right _ _
    calc C_norm * s ≤ C_norm * (δ / (2 * C_norm)) := mul_le_mul_of_nonneg_left h1 hC_norm_pos.le
      _ = δ / 2 := by field_simp [hC_norm_pos.ne']
      _ < δ := half_lt_self hδ_pos
  -- Build the rescaled cutoff Beltrami coefficient `μ_s(w) := unitCutoffC w • μ₀ (s • w)`.
  let μ_s_fn : ℂ → ℂ := fun w ↦ (unitCutoffC w : ℝ) • μ₀ (s • w)
  have hμs_zero : ∀ w, 3 / 4 ≤ ‖w‖ → μ_s_fn w = 0 := fun w hw ↦ by
    simp [μ_s_fn, unitCutoffC_zero hw]
  have hμs_val_le : ∀ w, ‖μ_s_fn w‖ ≤ M_μ * s := fun w ↦ by
    by_cases hw : ‖w‖ ≤ 1
    · have hsw : s • w ∈ closedBall (0 : ℂ) (r₁ / 2) := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
        calc s * ‖w‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hw hs_pos.le
          _ = s := mul_one s
          _ ≤ r₁ / 2 := hs_le_r
      rw [norm_smul, Real.norm_of_nonneg (unitCutoffC_mem_Icc w).1]
      calc unitCutoffC w * ‖μ₀ (s • w)‖ ≤ 1 * (M_μ * ‖s • w‖) :=
            mul_le_mul (unitCutoffC_mem_Icc w).2 (hμ₀_val_le _ hsw) (norm_nonneg _) zero_le_one
        _ = M_μ * (s * ‖w‖) := by rw [one_mul, norm_smul, Real.norm_of_nonneg hs_pos.le]
        _ ≤ M_μ * (s * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hs_pos.le) hM_μ_pos.le
        _ = M_μ * s := by ring
    · rw [hμs_zero w (by linarith), norm_zero]; positivity
  have hμs_cd : ContDiff ℝ ∞ μ_s_fn := by
    refine contDiff_iff_contDiffAt.mpr fun w ↦ ?_
    by_cases hw : ‖w‖ < 1
    · have hsw : s • w ∈ ball (0 : ℂ) r₁ := by
        rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
        calc s * ‖w‖ < s * 1 := mul_lt_mul_of_pos_left hw hs_pos
          _ = s := mul_one s
          _ ≤ r₁ / 2 := hs_le_r
          _ < r₁ := half_lt_self hr₁_pos
      exact (contDiff_unitCutoffC.contDiffAt).smul
        ((hμ₀_cd.contDiffAt (isOpen_ball.mem_nhds hsw)).comp w (contDiffAt_id.const_smul s))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (by linarith : (3 / 4 : ℝ) < ‖w‖)] with u hu
      exact hμs_zero u hu.le
  have hμs_fd_le : ∀ w, ‖fderiv ℝ μ_s_fn w‖ ≤ K_lip * s := fun w ↦ by
    by_cases hw : ‖w‖ ≤ 1
    · have hsw : s • w ∈ closedBall (0 : ℂ) (r₁ / 2) := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
        calc s * ‖w‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hw hs_pos.le
          _ = s := mul_one s
          _ ≤ r₁ / 2 := hs_le_r
      have hd_χ : HasFDerivAt unitCutoffC (fderiv ℝ unitCutoffC w) w :=
        (contDiff_unitCutoffC.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hd_μ : HasFDerivAt (fun u : ℂ ↦ μ₀ (s • u)) (s • fderiv ℝ μ₀ (s • w)) w := by
        have h1 := ((hμ₀_cd.contDiffAt (isOpen_ball.mem_nhds (hcb_sub hsw))).differentiableAt (by simp)).hasFDerivAt
        have h2 := h1.comp w ((hasFDerivAt_id w).const_smul s)
        exact (by
          ext v; simp :
            (fderiv ℝ μ₀ (s • w)).comp (s • ContinuousLinearMap.id ℝ ℂ) = s • fderiv ℝ μ₀ (s • w)) ▸ h2
      have hd_p : HasFDerivAt μ_s_fn
          (unitCutoffC w • (s • fderiv ℝ μ₀ (s • w)) + (fderiv ℝ unitCutoffC w).smulRight (μ₀ (s • w))) w :=
        hd_χ.smul hd_μ
      rw [hd_p.fderiv]
      calc ‖unitCutoffC w • (s • fderiv ℝ μ₀ (s • w)) + (fderiv ℝ unitCutoffC w).smulRight (μ₀ (s • w))‖
          ≤ ‖unitCutoffC w • (s • fderiv ℝ μ₀ (s • w))‖ + ‖(fderiv ℝ unitCutoffC w).smulRight (μ₀ (s • w))‖ :=
            norm_add_le _ _
        _ ≤ unitCutoffC w * (s * ‖fderiv ℝ μ₀ (s • w)‖) + ‖fderiv ℝ unitCutoffC w‖ * ‖μ₀ (s • w)‖ := by
            refine add_le_add ?_ (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
              rw [ContinuousLinearMap.smulRight_apply, norm_smul]
              calc ‖fderiv ℝ unitCutoffC w v‖ * ‖μ₀ (s • w)‖
                  ≤ (‖fderiv ℝ unitCutoffC w‖ * ‖v‖) * ‖μ₀ (s • w)‖ :=
                    mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg _)
                _ = ‖fderiv ℝ unitCutoffC w‖ * ‖μ₀ (s • w)‖ * ‖v‖ := by ring)
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (unitCutoffC_mem_Icc w).1,
              Real.norm_of_nonneg hs_pos.le]
        _ ≤ 1 * (s * M_μ) + M_χ * (M_μ * s) := by
            refine add_le_add (mul_le_mul (unitCutoffC_mem_Icc w).2
              (mul_le_mul_of_nonneg_left (hμ₀_fd_le _ hsw) hs_pos.le) (by positivity) zero_le_one)
              (mul_le_mul (hχ_fd_le w) ((hμ₀_val_le _ hsw).trans (by
                rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
                exact mul_le_mul_of_nonneg_left (by nlinarith [hw, hs_pos]) hM_μ_pos.le)) (norm_nonneg _) hM_χ_pos.le)
        _ = K_lip * s := by dsimp only [K_lip]; ring
    · have hev : μ_s_fn =ᶠ[𝓝 w] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (by linarith : (3 / 4 : ℝ) < ‖w‖)] with u hu
        exact hμs_zero u hu.le
      rw [hev.fderiv_eq, fderiv_const_apply]; simpa using (by positivity : (0 : ℝ) ≤ K_lip * s)
  let K_h : ℝ≥0 := ⟨max K_lip (2 * M_μ) * s, by positivity⟩
  have hμs_holder : HolderWith K_h α μ_s_fn := by
    intro x y
    rw [edist_dist, edist_dist]
    have hreal : dist (μ_s_fn x) (μ_s_fn y) ≤ (K_h : ℝ) * dist x y ^ (α : ℝ) := by
      by_cases hd : dist x y ≤ 1
      · have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun u _ ↦ (hμs_cd.differentiable (by simp)).differentiableAt) (fun u _ ↦ hμs_fd_le u)
          (mem_univ y) (mem_univ x)
        rw [← dist_eq_norm, ← dist_eq_norm] at hlip
        have hpow : dist x y ≤ dist x y ^ (α : ℝ) := by
          by_cases h0 : dist x y = 0
          · rw [h0, Real.zero_rpow (show (α : ℝ) ≠ 0 by change (1 / 2 : ℝ) ≠ 0; norm_num)]
          · have hp : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
            have h := Real.rpow_le_rpow_of_exponent_ge hp hd (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1) : (α : ℝ) ≤ 1)
            rwa [Real.rpow_one] at h
        calc dist (μ_s_fn x) (μ_s_fn y) ≤ (K_lip * s) * dist x y := hlip
          _ ≤ (K_h : ℝ) * dist x y ^ (α : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hs_pos.le) hpow dist_nonneg (by positivity)
      · push Not at hd
        have hpow : (1 : ℝ) ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow hd.le α.coe_nonneg
        calc dist (μ_s_fn x) (μ_s_fn y) ≤ ‖μ_s_fn x‖ + ‖μ_s_fn y‖ := by
              rw [dist_eq_norm]; exact norm_sub_le _ _
          _ ≤ M_μ * s + M_μ * s := add_le_add (hμs_val_le x) (hμs_val_le y)
          _ = (2 * M_μ * s) * 1 := by ring
          _ ≤ (K_h : ℝ) * dist x y ^ (α : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hs_pos.le) hpow zero_le_one (by positivity)
    calc ENNReal.ofReal (dist (μ_s_fn x) (μ_s_fn y))
        ≤ ENNReal.ofReal ((K_h : ℝ) * dist x y ^ (α : ℝ)) := ENNReal.ofReal_le_ofReal hreal
      _ = (K_h : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (α : ℝ) := by
          rw [ENNReal.ofReal_mul K_h.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
  let μ_s_bcf : BoundedContinuousFunction ℂ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup μ_s_fn hμs_cd.continuous (M_μ * s) hμs_val_le
  have hμs_mem : MemHolder α (μ_s_bcf : ℂ → ℂ) := ⟨K_h, hμs_holder⟩
  let μ_s : HolderSpace α ℂ ℂ := HolderSpace.ofBoundedContinuousFunction μ_s_bcf hμs_mem
  have hμs_apply : ∀ w, μ_s w = μ_s_fn w := fun w ↦
    HolderSpace.ofBoundedContinuousFunction_apply μ_s_bcf hμs_mem w
  have hμs_supp : μ_s ∈ supportedHolderSubmodule (Y := ℂ) α (closedBall (0 : ℂ) 1) := by
    rw [mem_supportedHolderSubmodule_iff]
    intro w hw
    rw [hμs_apply]
    have hgt : 1 < ‖w‖ := by simpa [mem_closedBall, dist_zero_right] using hw
    exact hμs_zero w (by linarith)
  have hμs_norm_lt_δ : ‖μ_s‖ < δ := by
    have hle := HolderSpace.norm_le_of_norm_le_of_holderWith (f := μ_s) (M := M_μ * s) (K := K_h)
      (by positivity) (fun w ↦ by rw [hμs_apply]; exact hμs_val_le w)
      (by intro x y; simp only [hμs_apply]; exact hμs_holder x y)
    have heq : M_μ * s + (K_h : ℝ) = C_norm * s := by
      change M_μ * s + max K_lip (2 * M_μ) * s = (M_μ + max K_lip (2 * M_μ)) * s; ring
    exact lt_of_le_of_lt (heq ▸ hle) hs_norm_lt
  have hμs_norm : ‖μ_s‖ < δ₀ := lt_of_lt_of_le hμs_norm_lt_δ (min_le_left _ _)
  have hC_mul_μ : (C_bel : ℝ) * ‖μ_s‖ < 1 / 2 := by
    have h1 : ‖μ_s‖ < 1 / (2 * ((C_bel : ℝ) + 1)) := lt_of_lt_of_le hμs_norm_lt_δ (min_le_right _ _)
    calc (C_bel : ℝ) * ‖μ_s‖
        ≤ ((C_bel : ℝ) + 1) * ‖μ_s‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < ((C_bel : ℝ) + 1) * (1 / (2 * ((C_bel : ℝ) + 1))) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
      _ = 1 / 2 := by field_simp
  let J_s : ℂ → AlmostComplexStructure ℂ := fun w ↦ J_L (s • w)
  -- Define `J_s'` from `μ_s` globally (agrees with `J_s` on `closedBall 0 (1/2)` where `unitCutoffC = 1`).
  have hμs_lt1 : ∀ w, ‖μ_s w‖ < 1 := fun w ↦ by
    rw [hμs_apply]
    by_cases hw : ‖w‖ ≤ 1
    · have hsw : s • w ∈ ball (0 : ℂ) r₁ := by
        rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
        calc s * ‖w‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hw hs_pos.le
          _ = s := mul_one s
          _ ≤ r₁ / 2 := hs_le_r
          _ < r₁ := half_lt_self hr₁_pos
      calc ‖μ_s_fn w‖ = unitCutoffC w * ‖μ₀ (s • w)‖ := by
            dsimp only [μ_s_fn]
            rw [norm_smul, Real.norm_of_nonneg (unitCutoffC_mem_Icc w).1]
        _ ≤ 1 * ‖μ₀ (s • w)‖ := mul_le_mul_of_nonneg_right (unitCutoffC_mem_Icc w).2 (norm_nonneg _)
        _ = ‖(Beltrami.coefficientEquiv ⟨J_L (s • w), hJ_L_tames _ hsw⟩).val‖ := by
            rw [one_mul]; dsimp only [μ₀]; rw [dite_eq_left hsw]
        _ < 1 := (Beltrami.coefficientEquiv ⟨J_L (s • w), hJ_L_tames _ hsw⟩).property
    · rw [hμs_zero w (by linarith), norm_zero]; exact zero_lt_one
  let J_s' : ℂ → AlmostComplexStructure ℂ := fun w ↦
    (Beltrami.coefficientEquiv.symm ⟨μ_s w, hμs_lt1 w⟩).val
  have hJs'_tames : ∀ w ∈ closedBall (0 : ℂ) 1, stdComplexSymplecticForm.Tames (J_s' w) := fun w _ ↦
    (Beltrami.coefficientEquiv.symm ⟨μ_s w, hμs_lt1 w⟩).property
  have hμs_eq' : ∀ w (hw : w ∈ closedBall (0 : ℂ) 1),
      μ_s w = (Beltrami.coefficientEquiv ⟨J_s' w, hJs'_tames w hw⟩).val := fun w _ ↦ by
    change μ_s w = (Beltrami.coefficientEquiv (Beltrami.coefficientEquiv.symm ⟨μ_s w, hμs_lt1 w⟩)).val
    rw [Beltrami.coefficientEquiv.apply_symm_apply]
  have hJs'_eq : ∀ w ∈ closedBall (0 : ℂ) (1 / 2), J_s' w = J_s w := fun w hw ↦ by
    have hsw : s • w ∈ ball (0 : ℂ) r₁ := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
      have h1 : ‖w‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_zero_right] using hw
      calc s * ‖w‖ ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left h1 hs_pos.le
        _ < s * 1 := mul_lt_mul_of_pos_left (by norm_num) hs_pos
        _ = s := mul_one s
        _ ≤ r₁ / 2 := hs_le_r
        _ < r₁ := half_lt_self hr₁_pos
    have hμeq : μ_s w = (Beltrami.coefficientEquiv ⟨J_s w, hJ_L_tames _ hsw⟩).val := by
      rw [hμs_apply]; dsimp only [μ_s_fn]
      rw [unitCutoffC_one (by simpa [mem_closedBall, dist_zero_right] using hw), one_smul]
      dsimp only [μ₀]; rw [dite_eq_left hsw]
    have hsub : (⟨μ_s w, hμs_lt1 w⟩ : {μ : ℂ // ‖μ‖ < 1}) =
        Beltrami.coefficientEquiv ⟨J_s w, hJ_L_tames _ hsw⟩ := Subtype.ext hμeq
    dsimp only [J_s']; rw [hsub, Beltrami.coefficientEquiv.symm_apply_apply]
  obtain ⟨h_bel, -, -, -, -, hnear, -, -, hwd_ne, hφ_c1, hφ_0, -, hφ_clin, e₀, he₀_coe, h0_src, hsrc_sub⟩ :=
    hbel J_s' hJs'_tames μ_s hμs_supp hμs_eq' hμs_norm
  have he₀_0 : e₀ 0 = 0 := by rw [he₀_coe]; exact hφ_0
  have he₀_c1 : ContDiffOn ℝ 1 (⇑e₀) (ball (0 : ℂ) 1) := by
    rw [he₀_coe]; exact hφ_c1.mono (ball_subset_ball (by norm_num))
  have he₀_clin : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ v : ℂ,
      fderiv ℝ (⇑e₀) w (J_s' w v) = Complex.I * fderiv ℝ (⇑e₀) w v := fun w hw v ↦ by
    rw [he₀_coe]
    simpa [AlmostComplexStructure.ofComplexModule_apply] using (hφ_clin w hw).apply v
  -- `fderiv ℝ (⇑e₀) w` is injective at every `w ∈ closedBall 0 1` since `‖dψ w - id‖ ≤ C_bel ‖μ_s‖ < 1/2`.
  have he₀_inj : ∀ w ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ (⇑e₀) w) := fun w hw v₁ v₂ heq ↦ by
    rw [he₀_coe, Beltrami.fderiv_normalizedChart] at heq
    have hsub_eq : fderiv ℝ (Beltrami.cauchySolution h_bel) w (v₁ - v₂) = 0 := by
      have h1 : (wirtingerDeriv (Beltrami.cauchySolution h_bel) 0 1)⁻¹ •
          fderiv ℝ (Beltrami.cauchySolution h_bel) w (v₁ - v₂) = 0 := by
        rw [map_sub, smul_sub]
        have heq' : (wirtingerDeriv (Beltrami.cauchySolution h_bel) 0 1)⁻¹ •
            fderiv ℝ (Beltrami.cauchySolution h_bel) w v₁ =
            (wirtingerDeriv (Beltrami.cauchySolution h_bel) 0 1)⁻¹ •
            fderiv ℝ (Beltrami.cauchySolution h_bel) w v₂ := heq
        exact sub_eq_zero.mpr heq'
      exact (smul_eq_zero.mp h1).resolve_left (inv_ne_zero hwd_ne)
    by_contra hne
    set v := v₁ - v₂
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hbound : ‖(fderiv ℝ (Beltrami.cauchySolution h_bel) w - ContinuousLinearMap.id ℝ ℂ) v‖ ≤
        ((C_bel : ℝ) * ‖μ_s‖) * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hnear w hw) hv_pos.le)
    rw [sub_apply, hsub_eq, ContinuousLinearMap.id_apply, zero_sub, norm_neg] at hbound
    nlinarith [hC_mul_μ, hv_pos, hbound]
  -- Compose `e₀` with the affine rescaling `A(z) := s⁻¹ • L₀ (z - z₀)` and shrink inside `ball 0 (1/2)`.
  let A_cle : ℂ ≃L[ℝ] ℂ :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 s⁻¹ (inv_ne_zero hs_pos.ne'))).trans L₀
  have hA_apply (z : ℂ) : A_cle z = s⁻¹ • L₀ z := by
    change L₀ (s⁻¹ • z) = s⁻¹ • L₀ z; rw [map_smul]
  let A_eph : OpenPartialHomeomorph ℂ ℂ :=
    ((Homeomorph.subRight z₀).trans A_cle.toHomeomorph).toOpenPartialHomeomorph
  let e : OpenPartialHomeomorph ℂ ℂ := A_eph.trans (e₀.restr (ball (0 : ℂ) (1 / 2)))
  have he_apply (z : ℂ) : e z = e₀ (A_cle (z - z₀)) := rfl
  have he_src_iff (z : ℂ) : z ∈ e.source ↔ A_cle (z - z₀) ∈ e₀.source ∧ A_cle (z - z₀) ∈ ball (0 : ℂ) (1 / 2) := by
    simp [e, A_eph, isOpen_ball.interior_eq]
  have h0_e : z₀ ∈ e.source := by
    rw [he_src_iff]; simp [h0_src]
  have he_c1 : ContDiffOn ℝ 1 (⇑e) e.source := by
    refine he₀_c1.comp (A_cle.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
      fun z hz ↦ ball_subset_ball (by norm_num) (hsrc_sub ((he_src_iff z).mp hz).1)
  have he_clin : ∀ z ∈ e.source, ∀ v : ℂ,
      fderiv ℝ (⇑e) z (hodgeACS f (p2ToComplex.symm z) v) = Complex.I * fderiv ℝ (⇑e) z v := by
    intro z hz v
    have hzs := (he_src_iff z).mp hz
    have hw_half : A_cle (z - z₀) ∈ closedBall (0 : ℂ) (1 / 2) := ball_subset_closedBall hzs.2
    have hw_1 : A_cle (z - z₀) ∈ closedBall (0 : ℂ) 1 := closedBall_subset_closedBall (by norm_num) hw_half
    have hfd_A : HasFDerivAt (fun u : ℂ ↦ A_cle (u - z₀)) A_cle.toContinuousLinearMap z :=
      (A_cle.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z₀)).congr_fderiv (by ext u; simp)
    have hfd_e0 : HasFDerivAt (⇑e₀) (fderiv ℝ (⇑e₀) (A_cle (z - z₀))) (A_cle (z - z₀)) :=
      (he₀_c1.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) (hsrc_sub hzs.1)))).differentiableAt (by simp) |>.hasFDerivAt
    have hfd_e : fderiv ℝ (⇑e) z = (fderiv ℝ (⇑e₀) (A_cle (z - z₀))).comp A_cle.toContinuousLinearMap :=
      (hfd_e0.comp z hfd_A).fderiv
    have hsw_d : s • A_cle (z - z₀) = L₀ (z - z₀) := by rw [hA_apply, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    have hz_d : z₀ + L₀.symm (s • A_cle (z - z₀)) = z := by rw [hsw_d, L₀.symm_apply_apply]; ring
    have hsw_in : s • A_cle (z - z₀) ∈ ball (0 : ℂ) r_dom := by
      have h1 : ‖A_cle (z - z₀)‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_zero_right] using hw_half
      have h2 : ‖s • A_cle (z - z₀)‖ < r₁ := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        calc s * ‖A_cle (z - z₀)‖ ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left h1 hs_pos.le
          _ < s * 1 := mul_lt_mul_of_pos_left (by norm_num) hs_pos
          _ = s := mul_one s
          _ ≤ r₁ / 2 := hs_le_r
          _ < r₁ := half_lt_self hr₁_pos
      exact (hr₁_sub (by simpa [mem_ball, dist_zero_right] using h2)).1
    have hA_J : A_cle.toContinuousLinearMap (hodgeACS f (p2ToComplex.symm z) v) =
        J_s' (A_cle (z - z₀)) (A_cle.toContinuousLinearMap v) := by
      rw [hJs'_eq _ hw_half]
      change A_cle (hodgeACS f (p2ToComplex.symm z) v) = J_L (s • A_cle (z - z₀)) (A_cle v)
      dsimp only [J_L]; rw [dite_eq_left hsw_in]
      change A_cle (hodgeACS f (p2ToComplex.symm z) v) = J_L_clm (s • A_cle (z - z₀)) (A_cle v)
      dsimp only [J_L_clm]
      change A_cle (hodgeACS f (p2ToComplex.symm z) v) =
        L₀ (hodgeACS f (p2ToComplex.symm (z₀ + L₀.symm (s • A_cle (z - z₀)))) (L₀.symm (A_cle v)))
      rw [hz_d, hA_apply, hA_apply, map_smul, L₀.symm_apply_apply, map_smul, map_smul]
    rw [hfd_e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hA_J]
    exact he₀_clin (A_cle (z - z₀)) hw_1 (A_cle.toContinuousLinearMap v)
  have he_fd_inj : ∀ z ∈ e.source, Injective (fderiv ℝ (⇑e) z) := fun z hz ↦ by
    have hzs := (he_src_iff z).mp hz
    have hw_1 : A_cle (z - z₀) ∈ closedBall (0 : ℂ) 1 :=
      closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hzs.2)
    have hfd_A : HasFDerivAt (fun u : ℂ ↦ A_cle (u - z₀)) A_cle.toContinuousLinearMap z :=
      (A_cle.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z₀)).congr_fderiv (by ext u; simp)
    have hfd_e0 : HasFDerivAt (⇑e₀) (fderiv ℝ (⇑e₀) (A_cle (z - z₀))) (A_cle (z - z₀)) :=
      (he₀_c1.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) (hsrc_sub hzs.1)))).differentiableAt (by simp) |>.hasFDerivAt
    have hfd_e : fderiv ℝ (⇑e) z = (fderiv ℝ (⇑e₀) (A_cle (z - z₀))).comp A_cle.toContinuousLinearMap :=
      (hfd_e0.comp z hfd_A).fderiv
    rw [hfd_e]
    exact (he₀_inj _ hw_1).comp A_cle.injective
  have he_inv_c1 : ContDiffOn ℝ 1 (⇑e.symm) e.target := fun w hw ↦ by
    set z := e.symm w
    have hz : z ∈ e.source := e.map_target hw
    have hcd_z : ContDiffAt ℝ 1 (⇑e) z := he_c1.contDiffAt (e.open_source.mem_nhds hz)
    have hbij : Bijective (fderiv ℝ (⇑e) z) :=
      ⟨he_fd_inj z hz, LinearMap.injective_iff_surjective.mp (he_fd_inj z hz)⟩
    let L_z : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
    have hfd_z : HasFDerivAt (⇑e) (L_z : ℂ →L[ℝ] ℂ) z := (hcd_z.differentiableAt (by simp)).hasFDerivAt
    have hli_cd : ContDiffAt ℝ 1 (hcd_z.localInverse hfd_z one_ne_zero) w := by
      have hez : e z = w := e.right_inv hw
      simpa [hez] using hcd_z.to_localInverse hfd_z one_ne_zero
    have hli_eq : (⇑e.symm) =ᶠ[𝓝 w] hcd_z.localInverse hfd_z one_ne_zero := by
      have hez : e z = w := e.right_inv hw
      have hsr := (hcd_z.hasStrictFDerivAt hfd_z one_ne_zero).eventually_right_inverse
      rw [hez] at hsr
      have hcont_li : ContinuousAt (hcd_z.localInverse hfd_z one_ne_zero) w := hli_cd.continuousAt
      have hval_li : hcd_z.localInverse hfd_z one_ne_zero w = z := by
        simpa [hez] using hcd_z.localInverse_apply_image hfd_z one_ne_zero
      have hmem_src : ∀ᶠ u in 𝓝 w, hcd_z.localInverse hfd_z one_ne_zero u ∈ e.source :=
        hcont_li.eventually (by rw [hval_li]; exact e.open_source.mem_nhds hz)
      filter_upwards [hsr, hmem_src] with u hu hsu
      have h1 : e.symm (e (hcd_z.localInverse hfd_z one_ne_zero u)) = hcd_z.localInverse hfd_z one_ne_zero u :=
        e.left_inv hsu
      have hu' : e (hcd_z.localInverse hfd_z one_ne_zero u) = u := hu
      rw [hu'] at h1; exact h1
    exact (hli_cd.congr_of_eventuallyEq hli_eq).contDiffWithinAt
  refine ⟨e, h0_e, ?_, ?_, he_c1, he_inv_c1, he_clin, ?_⟩
  · intro z hz
    have hzs := (he_src_iff z).mp hz
    have hsw : s • A_cle (z - z₀) ∈ ball (0 : ℂ) r_dom := by
      have h1 : ‖A_cle (z - z₀)‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_zero_right] using ball_subset_closedBall hzs.2
      have h2 : ‖s • A_cle (z - z₀)‖ < r₁ := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        calc s * ‖A_cle (z - z₀)‖ ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left h1 hs_pos.le
          _ < s * 1 := mul_lt_mul_of_pos_left (by norm_num) hs_pos
          _ = s := mul_one s
          _ ≤ r₁ / 2 := hs_le_r
          _ < r₁ := half_lt_self hr₁_pos
      exact (hr₁_sub (by simpa [mem_ball, dist_zero_right] using h2)).1
    obtain ⟨x, hxU, hxe⟩ := hr_dom_sub hsw
    have hzd : z₀ + L₀.symm (s • A_cle (z - z₀)) = z := by
      rw [hA_apply, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, L₀.symm_apply_apply]; ring
    exact ⟨x, hxU, hxe.trans hzd⟩
  · rw [he_apply]; simp [z₀, he₀_0]
  · intro w hw u
    have hz := e.map_target hw
    have hcl := he_clin (e.symm w) hz (fderiv ℝ (⇑e.symm) w u)
    have hcomp : (fderiv ℝ (⇑e) (e.symm w)).comp (fderiv ℝ (⇑e.symm) w) = ContinuousLinearMap.id ℝ ℂ := by
      have h1 := ((he_c1.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have h2 := ((he_inv_c1.contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
      have h3 : HasFDerivAt id ((fderiv ℝ (⇑e) (e.symm w)).comp (fderiv ℝ (⇑e.symm) w)) w :=
        (h1.comp w h2).congr_of_eventuallyEq
          (Filter.eventually_of_mem (e.open_target.mem_nhds hw) fun y hy ↦ (e.right_inv hy).symm)
      exact h3.unique (hasFDerivAt_id w)
    apply he_fd_inj (e.symm w) hz
    have h1 := DFunLike.congr_fun hcomp (Complex.I * u)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [h1, hcl]
    have h2 := DFunLike.congr_fun hcomp u
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
    rw [h2]

end IsothermalCharts

/-! ## Section 5b: Smooth isothermal coordinate charts (elliptic bootstrapping) -/

section SmoothIsothermalCharts

/-- Build a directional-derivative test function `x ↦ fderiv ℝ φ x v` on `Ω`. -/
private noncomputable def testFunctionLineDeriv {Ω : TopologicalSpace.Opens P2}
    (φ : TestFunction Ω ℝ ⊤) (v : P2) : TestFunction Ω ℝ ⊤ where
  toFun x := fderiv ℝ (φ : P2 → ℝ) x v
  contDiff' := (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (φ.contDiff.fderiv_right (by simp))
  hasCompactSupport' :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
      (fun x hx ↦ tsupport_fderiv_subset ℝ
        (subset_tsupport _ (fun h0 ↦ (Function.mem_support.mp hx) (by simp [h0]))))
  tsupport_subset' :=
    (closure_minimal
      (fun x hx ↦ tsupport_fderiv_subset ℝ
        (subset_tsupport _ (fun h0 ↦ (Function.mem_support.mp hx) (by simp [h0]))))
      (isClosed_tsupport _)).trans φ.tsupport_subset

/-- For a test function `φ` and a `C¹` function `g` on `Ω`,
`∫ (∂₀φ · ∂₁g - ∂₁φ · ∂₀g) = 0` by weak integration by parts and Clairaut's theorem. -/
private lemma integral_skew_grad_eq_zero {Ω : TopologicalSpace.Opens P2}
    {g : P2 → ℝ} (hg : ContDiffOn ℝ 1 g (Ω : Set P2))
    (φ : TestFunction Ω ℝ ⊤) :
    ∫ x, (fderiv ℝ (φ : P2 → ℝ) x p2E0 * (∇ g x) 1 -
          fderiv ℝ (φ : P2 → ℝ) x p2E1 * (∇ g x) 0) = 0 := by
  let ψ₀ : TestFunction Ω ℝ ⊤ := testFunctionLineDeriv φ p2E0
  let ψ₁ : TestFunction Ω ℝ ⊤ := testFunctionLineDeriv φ p2E1
  have hg_loc : LocallyIntegrableOn g (Ω : Set P2) volume :=
    hg.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hfd_cont : ContinuousOn (fderiv ℝ g) (Ω : Set P2) :=
    hg.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  have hdg_loc (b : P2) : LocallyIntegrableOn (fun x ↦ fderiv ℝ g x b) (Ω : Set P2) volume :=
    (hfd_cont.clm_apply continuousOn_const).locallyIntegrableOn Ω.isOpen.measurableSet
  have hweak (b : P2) : HasWeakLineDerivOn volume Ω g (fun x ↦ fderiv ℝ g x b) b :=
    hasWeakLineDerivOn_of_hasLineDerivAt hg_loc (hdg_loc b) fun x hx ↦ by
      have hd := (hg.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
      simpa [hd.lineDeriv_eq_fderiv] using hd.lineDifferentiableAt.hasLineDerivAt
  have hibp0 : ∫ x, lineDeriv ℝ (ψ₀ : P2 → ℝ) x p2E1 * g x =
      -∫ x, ψ₀ x * fderiv ℝ g x p2E1 := by
    simpa only [smul_eq_mul] using
      (hweak p2E1).integral_lineDeriv_smul_eq_neg_integral_smul ψ₀
  have hibp1 : ∫ x, lineDeriv ℝ (ψ₁ : P2 → ℝ) x p2E0 * g x =
      -∫ x, ψ₁ x * fderiv ℝ g x p2E0 := by
    simpa only [smul_eq_mul] using
      (hweak p2E0).integral_lineDeriv_smul_eq_neg_integral_smul ψ₁
  have hsymm : ∀ x, lineDeriv ℝ (ψ₀ : P2 → ℝ) x p2E1 = lineDeriv ℝ (ψ₁ : P2 → ℝ) x p2E0 := by
    intro x
    have hcd2 : ContDiffAt ℝ 2 (φ : P2 → ℝ) x := (φ.contDiff.contDiffAt).of_le (by simp)
    have hfd_f : DifferentiableAt ℝ (fderiv ℝ (φ : P2 → ℝ)) x :=
      ((φ.contDiff.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable one_ne_zero).differentiableAt
    have hd0 : HasLineDerivAt ℝ (ψ₀ : P2 → ℝ) (fderiv ℝ (fderiv ℝ (φ : P2 → ℝ)) x p2E1 p2E0) x p2E1 :=
      ((ContinuousLinearMap.apply ℝ ℝ p2E0).hasFDerivAt.comp x hfd_f.hasFDerivAt).hasLineDerivAt p2E1
    have hd1 : HasLineDerivAt ℝ (ψ₁ : P2 → ℝ) (fderiv ℝ (fderiv ℝ (φ : P2 → ℝ)) x p2E0 p2E1) x p2E0 :=
      ((ContinuousLinearMap.apply ℝ ℝ p2E1).hasFDerivAt.comp x hfd_f.hasFDerivAt).hasLineDerivAt p2E0
    rw [hd0.lineDeriv, hd1.lineDeriv]
    have hmin : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by
      simp [minSmoothness_of_isRCLikeNormedField]
    exact (hcd2.isSymmSndFDerivAt hmin).eq p2E1 p2E0
  have hint0 : Integrable (fun x ↦ fderiv ℝ (φ : P2 → ℝ) x p2E0 * (∇ g x) 1) volume := by
    have hcont : ContinuousOn (fun x ↦ ψ₀ x * fderiv ℝ g x p2E1) (Ω : Set P2) :=
      ψ₀.continuous.continuousOn.mul (hfd_cont.clm_apply continuousOn_const)
    have hi : Integrable (fun x ↦ ψ₀ x * fderiv ℝ g x p2E1) volume :=
      ((hcont.mono ψ₀.tsupport_subset).integrableOn_compact ψ₀.hasCompactSupport.isCompact).integrable_of_forall_notMem_eq_zero
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    exact hi.congr (ae_of_all _ fun x ↦ by
      dsimp only [ψ₀, testFunctionLineDeriv]
      rw [p2_gradient_apply_1]; rfl)
  have hint1 : Integrable (fun x ↦ fderiv ℝ (φ : P2 → ℝ) x p2E1 * (∇ g x) 0) volume := by
    have hcont : ContinuousOn (fun x ↦ ψ₁ x * fderiv ℝ g x p2E0) (Ω : Set P2) :=
      ψ₁.continuous.continuousOn.mul (hfd_cont.clm_apply continuousOn_const)
    have hi : Integrable (fun x ↦ ψ₁ x * fderiv ℝ g x p2E0) volume :=
      ((hcont.mono ψ₁.tsupport_subset).integrableOn_compact ψ₁.hasCompactSupport.isCompact).integrable_of_forall_notMem_eq_zero
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    exact hi.congr (ae_of_all _ fun x ↦ by
      dsimp only [ψ₁, testFunctionLineDeriv]
      rw [p2_gradient_apply_0]; rfl)
  rw [integral_sub hint0 hint1]
  have heq0 : ∫ x, fderiv ℝ (φ : P2 → ℝ) x p2E0 * (∇ g x) 1 =
      ∫ x, ψ₀ x * fderiv ℝ g x p2E1 := by
    congr 1; ext x; rw [p2_gradient_apply_1]; rfl
  have heq1 : ∫ x, fderiv ℝ (φ : P2 → ℝ) x p2E1 * (∇ g x) 0 =
      ∫ x, ψ₁ x * fderiv ℝ g x p2E0 := by
    congr 1; ext x; rw [p2_gradient_apply_0]; rfl
  rw [heq0, heq1]
  have hlhs_eq : ∫ x, lineDeriv ℝ (ψ₀ : P2 → ℝ) x p2E1 * g x =
      ∫ x, lineDeriv ℝ (ψ₁ : P2 → ℝ) x p2E0 * g x := by
    congr 1; ext x; rw [hsymm x]
  linarith [hibp0, hibp1, hlhs_eq]

/-- Pointwise Cauchy–Riemann–Hodge identities for a `C¹` `hodgeACS`-holomorphic map `e₁`. -/
private lemma cauchyRiemannHodge_of_intertwines
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : P2 → E} {e₁ : ℂ → ℂ} {x : P2}
    (hd_e1 : DifferentiableAt ℝ e₁ (p2ToComplex x))
    (hclin : ∀ v : ℂ, fderiv ℝ e₁ (p2ToComplex x) (hodgeACS f x v) =
      Complex.I * fderiv ℝ e₁ (p2ToComplex x) v) :
    let u : P2 → ℝ := fun y ↦ (e₁ (p2ToComplex y)).re
    let v : P2 → ℝ := fun y ↦ (e₁ (p2ToComplex y)).im
    let a := hodgeMatrix f
    (a x *ᵥ (∇ u x).ofLp) 0 = (∇ v x) 1 ∧
    (a x *ᵥ (∇ u x).ofLp) 1 = -(∇ v x) 0 ∧
    (a x *ᵥ (∇ v x).ofLp) 0 = -(∇ u x) 1 ∧
    (a x *ᵥ (∇ v x).ofLp) 1 = (∇ u x) 0 := by
  intro u v a
  have hre_fd (w : ℂ) : (fderiv ℝ e₁ (p2ToComplex x) w).re = fderiv ℝ u x (p2ToComplex.symm w) := by
    have hc : HasFDerivAt u (Complex.reCLM.comp ((fderiv ℝ e₁ (p2ToComplex x)).comp
        p2ToComplex.toContinuousLinearMap)) x :=
      Complex.reCLM.hasFDerivAt.comp x (hd_e1.hasFDerivAt.comp x p2ToComplex.hasFDerivAt)
    rw [hc.fderiv]
    simp [ContinuousLinearMap.comp_apply, p2ToComplex.apply_symm_apply]
  have him_fd (w : ℂ) : (fderiv ℝ e₁ (p2ToComplex x) w).im = fderiv ℝ v x (p2ToComplex.symm w) := by
    have hc : HasFDerivAt v (Complex.imCLM.comp ((fderiv ℝ e₁ (p2ToComplex x)).comp
        p2ToComplex.toContinuousLinearMap)) x :=
      Complex.imCLM.hasFDerivAt.comp x (hd_e1.hasFDerivAt.comp x p2ToComplex.hasFDerivAt)
    rw [hc.fderiv]
    simp [ContinuousLinearMap.comp_apply, p2ToComplex.apply_symm_apply]
  have h0_eq : p2ToComplex.symm 1 = p2E0 :=
    p2ToComplex.symm_apply_eq.mpr (by simp [p2E0, p2ToComplex])
  have h1_eq : p2ToComplex.symm Complex.I = p2E1 :=
    p2ToComplex.symm_apply_eq.mpr (by simp [p2E1, p2ToComplex])
  have hlin1 := hclin 1
  have hlinI := hclin Complex.I
  rw [hodgeACS_apply_one] at hlin1
  rw [hodgeACS_apply_I] at hlinI
  have hexpand (w : ℂ) :
      (fderiv ℝ e₁ (p2ToComplex x) w).re = w.re * (∇ u x) 0 + w.im * (∇ u x) 1 := by
    have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
      Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im,
      hre_fd 1, hre_fd Complex.I, h0_eq, h1_eq, ← p2_gradient_apply_0, ← p2_gradient_apply_1]
    ring
  have hexpand_im (w : ℂ) :
      (fderiv ℝ e₁ (p2ToComplex x) w).im = w.re * (∇ v x) 0 + w.im * (∇ v x) 1 := by
    have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, Complex.add_im, Complex.real_smul, Complex.real_smul,
      Complex.mul_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im,
      him_fd 1, him_fd Complex.I, h0_eq, h1_eq, ← p2_gradient_apply_0, ← p2_gradient_apply_1]
    ring
  have h1_re := congrArg Complex.re hlin1
  have h1_im := congrArg Complex.im hlin1
  have hI_re := congrArg Complex.re hlinI
  have hI_im := congrArg Complex.im hlinI
  rw [hexpand _, Complex.mul_re, Complex.I_re, Complex.I_im, him_fd 1, h0_eq,
    ← p2_gradient_apply_0] at h1_re
  rw [hexpand_im _, Complex.mul_im, Complex.I_re, Complex.I_im, hre_fd 1, h0_eq,
    ← p2_gradient_apply_0] at h1_im
  rw [hexpand _, Complex.mul_re, Complex.I_re, Complex.I_im, him_fd Complex.I, h1_eq,
    ← p2_gradient_apply_1] at hI_re
  rw [hexpand_im _, Complex.mul_im, Complex.I_re, Complex.I_im, hre_fd Complex.I, h1_eq,
    ← p2_gradient_apply_1] at hI_im
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
    mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_sub, one_mul, neg_div]
    at h1_re h1_im hI_re hI_im
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [a, hodgeMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_div]
  · linarith [hI_re]
  · linarith [h1_re]
  · linarith [hI_im]
  · linarith [h1_im]

/-- Upgrade a `C¹` function `u` on `V ⊇ closure Ω` whose `a`-flux is `s * (∂₁g, -∂₀g)` for a `C¹`
function `g` (`s ∈ {1, -1}`) to a `C^∞` function agreeing with `u` on `Ω`. -/
private lemma exists_smooth_eqOn_of_skew_flux
    {Ω : TopologicalSpace.Opens P2} (hΩ_bdd : Bornology.IsBounded (Ω : Set P2))
    {V : Set P2} (hV_open : IsOpen V) (hcl_sub : closure (Ω : Set P2) ⊆ V)
    {a : P2 → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Ω : Set P2) a lam Lam)
    (ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) (Ω : Set P2))
    {u g : P2 → ℝ} (hu_c1 : ContDiffOn ℝ 1 u V) (hg_c1 : ContDiffOn ℝ 1 g V)
    {s : ℝ}
    (hflux : ∀ x ∈ (Ω : Set P2),
      (a x *ᵥ (∇ u x).ofLp) 0 = s * (∇ g x) 1 ∧
      (a x *ᵥ (∇ u x).ofLp) 1 = -(s * (∇ g x) 0)) :
    ∃ gu : P2 → ℝ, ContDiffOn ℝ ∞ gu (Ω : Set P2) ∧ EqOn u gu (Ω : Set P2) := by
  have hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (volume.restrict (Ω : Set P2)) := by
    have ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set P2)) :=
      (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        (ha_smooth i j).continuousOn).aestronglyMeasurable Ω.isOpen.measurableSet
    exact memLp_energyIntegrand_of_bounds (b := 0) (c := 0) hell.upper_nonneg ha_meas
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx η ξ ↦ hell.upper_bound hx η ξ)
      (fun _ _ ↦ by simp : ∀ x ∈ (Ω : Set P2), ‖(0 : P2 → P2) x‖ ≤ 0)
      (fun _ _ ↦ by simp : ∀ x ∈ (Ω : Set P2), ‖(0 : P2 → ℝ) x‖ ≤ 0)
  let U_w1p : W1p volume Ω 2 := w1pOfContDiffOn hΩ_bdd hV_open hcl_sub hu_c1
  have hu_harm : ∀ w : W1p0 volume Ω 2, energyFormH1 a 0 0 U_w1p (w : W1p volume Ω 2) = 0 := by
    have htest : ∀ φ : TestFunction Ω ℝ ⊤,
        energyFormH1 a 0 0 U_w1p (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := by
      intro φ
      rw [energyFormH1_zero_zero_eq_setIntegral]
      have hcongr : ∫ x in (Ω : Set P2), matrixBilinearForm (a x)
            (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x) (W1p.gradient U_w1p x) =
          s * ∫ x in (Ω : Set P2), (fderiv ℝ (φ : P2 → ℝ) x p2E0 * (∇ g x) 1 -
            fderiv ℝ (φ : P2 → ℝ) x p2E1 * (∇ g x) 0) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [w1pOfContDiffOn_gradient_ae hΩ_bdd hV_open hcl_sub hu_c1,
          gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
          ae_restrict_mem Ω.isOpen.measurableSet] with x hgu hφx hxΩ
        rw [W1p.gradient_ofTestFunctionₗ, hφx, hgu, matrixBilinearForm_apply]
        have hc := hflux x hxΩ
        rw [dotProduct, Fin.sum_univ_two, hc.1, hc.2,
          p2_gradient_apply_0 (φ : P2 → ℝ) x, p2_gradient_apply_1 (φ : P2 → ℝ) x]
        ring
      rw [hcongr]
      have hwhole : ∫ x in (Ω : Set P2), (fderiv ℝ (φ : P2 → ℝ) x p2E0 * (∇ g x) 1 -
            fderiv ℝ (φ : P2 → ℝ) x p2E1 * (∇ g x) 0) =
          ∫ x, (fderiv ℝ (φ : P2 → ℝ) x p2E0 * (∇ g x) 1 -
            fderiv ℝ (φ : P2 → ℝ) x p2E1 * (∇ g x) 0) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have h0 : fderiv ℝ (φ : P2 → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ h))
          simp [h0]
      rw [hwhole, integral_skew_grad_eq_zero (hg_c1.mono (subset_closure.trans hcl_sub)) φ, mul_zero]
    have hclosed : IsClosed {w : W1p volume Ω 2 | energyFormH1 a 0 0 U_w1p w = 0} := by
      have heq : {w : W1p volume Ω 2 | energyFormH1 a 0 0 U_w1p w = 0} =
          (fun w ↦ energyFormH1L hcoeff U_w1p w) ⁻¹' {0} := by
        ext w; change energyFormH1 a 0 0 U_w1p w = 0 ↔ energyFormH1L hcoeff U_w1p w = 0
        rw [energyFormH1L_apply]; rfl
      rw [heq]
      exact isClosed_singleton.preimage (energyFormH1L hcoeff U_w1p).continuous
    intro w
    exact w1p0Submodule_subset_of_isClosed hclosed htest w.property
  have hf_zero : ∀ x ∈ Ω, ∃ V' : TopologicalSpace.Opens P2, x ∈ V' ∧ ∀ k, ∃ F : Wkp volume V' 2 k,
      (Wkp.value k F : P2 → ℝ) =ᵐ[volume.restrict (V' : Set P2)] (0 : P2 → ℝ) := fun x hx ↦
    ⟨Ω, hx, fun k ↦ ⟨0, by rw [← Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _⟩⟩
  obtain ⟨gu, hgu_sm, hgu_ae⟩ := hell.exists_contDiffOn_ae_eq_of_contDiffOn ha_smooth
    (b := 0) (c := 0) (f := 0) contDiffOn_const contDiffOn_const hf_zero (fun w ↦ by
      rw [show (∫ x in (Ω : Set P2), (0 : P2 → ℝ) x * W1p.value (w : W1p volume Ω 2) x) = 0 by simp]
      exact hu_harm w)
  have hu_val_ae : (W1p.value U_w1p : P2 → ℝ) =ᵐ[volume.restrict (Ω : Set P2)] u :=
    w1pOfContDiffOn_value_ae hΩ_bdd hV_open hcl_sub hu_c1
  exact ⟨gu, hgu_sm, Measure.eqOn_open_of_ae_eq (hu_val_ae.symm.trans hgu_ae)
    Ω.isOpen (hu_c1.continuousOn.mono (subset_closure.trans hcl_sub)) hgu_sm.continuousOn⟩

/-- **Local `C^∞` isothermal coordinate chart** around any point `x₀ ∈ U` for a smooth immersion
`f : P2 → E`, obtained by upgrading the `C¹` Beltrami chart via weak `a`-harmonicity and
elliptic interior smoothness (`UniformlyEllipticOn.exists_contDiffOn_ae_eq_of_contDiffOn`). -/
public lemma exists_smooth_isothermal_chart_at
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : P2 → E} {U : Set P2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (himm : ∀ x ∈ U, Injective (fderiv ℝ f x))
    {x₀ : P2} (hx₀ : x₀ ∈ U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      p2ToComplex x₀ ∈ e.source ∧
      e.source ⊆ p2ToComplex '' U ∧
      e (p2ToComplex x₀) = 0 ∧
      ContDiffOn ℝ ∞ (⇑e) e.source ∧
      ContDiffOn ℝ ∞ (⇑e.symm) e.target ∧
      (∀ z ∈ e.source, ∀ v : ℂ,
        fderiv ℝ (⇑e) z (hodgeACS f (p2ToComplex.symm z) v) = Complex.I * fderiv ℝ (⇑e) z v) ∧
      (∀ w ∈ e.target, ∀ u : ℂ,
        fderiv ℝ (⇑e.symm) w (Complex.I * u) =
          hodgeACS f (p2ToComplex.symm (e.symm w)) (fderiv ℝ (⇑e.symm) w u)) := by
  obtain ⟨e₁, hx₀_e₁, he₁_sub, he₁_0, he₁_c1, he₁_inv_c1, he₁_clin, _⟩ :=
    exists_isothermal_chart_at hU hf himm hx₀
  let V : Set P2 := p2ToComplex.symm '' e₁.source
  have hV_open : IsOpen V := p2ToComplex.symm.toHomeomorph.isOpenMap e₁.source e₁.open_source
  have hV_sub_U : V ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hxU, hxe⟩ := he₁_sub hz
    rw [← hxe, p2ToComplex.symm_apply_apply]; exact hxU
  have hx₀_V : x₀ ∈ V := ⟨p2ToComplex x₀, hx₀_e₁, p2ToComplex.symm_apply_apply x₀⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open x₀ hx₀_V
  let Ω : TopologicalSpace.Opens P2 := ⟨ball x₀ (r / 2), isOpen_ball⟩
  have hcl_sub : closure (Ω : Set P2) ⊆ V :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub)
  have hΩ_bdd : Bornology.IsBounded (Ω : Set P2) := isBounded_ball
  let a := hodgeMatrix f
  obtain ⟨lam, Lam, hell_cb⟩ :=
    exists_uniformlyEllipticOn_hodgeMatrix_of_isCompact hU hf himm (isCompact_closedBall x₀ (r / 2))
      ((closedBall_subset_ball (half_lt_self hr_pos)).trans (hr_sub.trans hV_sub_U))
  have hell : UniformlyEllipticOn (Ω : Set P2) a lam Lam :=
    hell_cb.mono_set ball_subset_closedBall
  have ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) (Ω : Set P2) := fun i j ↦
    ((contDiffOn_pb_and_hodgeMatrix hU hf himm).2.2.2.2.2 i j).mono
      (subset_closure.trans (hcl_sub.trans hV_sub_U))
  let u : P2 → ℝ := fun x ↦ (e₁ (p2ToComplex x)).re
  let v : P2 → ℝ := fun x ↦ (e₁ (p2ToComplex x)).im
  have he₁_comp_c1 : ContDiffOn ℝ 1 (fun x : P2 ↦ e₁ (p2ToComplex x)) V :=
    he₁_c1.comp p2ToComplex.contDiff.contDiffOn (by
      rintro _ ⟨z, hz, rfl⟩; rw [p2ToComplex.apply_symm_apply]; exact hz)
  have hu_c1 : ContDiffOn ℝ 1 u V := Complex.reCLM.contDiff.comp_contDiffOn he₁_comp_c1
  have hv_c1 : ContDiffOn ℝ 1 v V := Complex.imCLM.contDiff.comp_contDiffOn he₁_comp_c1
  have hcr : ∀ x ∈ (Ω : Set P2),
      (a x *ᵥ (∇ u x).ofLp) 0 = (∇ v x) 1 ∧
      (a x *ᵥ (∇ u x).ofLp) 1 = -(∇ v x) 0 ∧
      (a x *ᵥ (∇ v x).ofLp) 0 = -(∇ u x) 1 ∧
      (a x *ᵥ (∇ v x).ofLp) 1 = (∇ u x) 0 := fun x hx ↦ by
    have hxV : x ∈ V := hcl_sub (subset_closure hx)
    have hzx : p2ToComplex x ∈ e₁.source := by
      obtain ⟨z, hz, rfl⟩ := hxV; rwa [p2ToComplex.apply_symm_apply]
    have hd_e1 := (he₁_c1.contDiffAt (e₁.open_source.mem_nhds hzx)).differentiableAt one_ne_zero
    exact cauchyRiemannHodge_of_intertwines hd_e1 fun w ↦ by
      simpa only [p2ToComplex.symm_apply_apply] using he₁_clin (p2ToComplex x) hzx w
  obtain ⟨gu, hgu_sm, hu_eq⟩ := exists_smooth_eqOn_of_skew_flux hΩ_bdd hV_open hcl_sub hell ha_smooth
    hu_c1 hv_c1 (s := 1) (fun x hx ↦ by have hc := hcr x hx; exact ⟨by linarith [hc.1], by linarith [hc.2.1]⟩)
  obtain ⟨gv, hgv_sm, hv_eq⟩ := exists_smooth_eqOn_of_skew_flux hΩ_bdd hV_open hcl_sub hell ha_smooth
    hv_c1 hu_c1 (s := -1) (fun x hx ↦ by have hc := hcr x hx; exact ⟨by linarith [hc.2.2.1], by linarith [hc.2.2.2]⟩)
  -- Restrict `e₁` to `p2ToComplex '' Ω`; it is `C^∞` in both directions.
  let S : Set ℂ := p2ToComplex '' (Ω : Set P2)
  have hS_open : IsOpen S := p2ToComplex.toHomeomorph.isOpenMap (Ω : Set P2) Ω.isOpen
  let e : OpenPartialHomeomorph ℂ ℂ := e₁.restrOpen S hS_open
  have hx₀_e : p2ToComplex x₀ ∈ e.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hx₀_e₁, ⟨x₀, mem_ball_self (half_pos hr_pos), rfl⟩⟩
  have he_sm : ContDiffOn ℝ ∞ (⇑e) e.source := by
    have hsm_S : ContDiffOn ℝ ∞ (⇑e₁) S := by
      have hre : ContDiffOn ℝ ∞ (fun z : ℂ ↦ (e₁ z).re) S :=
        (hgu_sm.comp p2ToComplex.symm.contDiff.contDiffOn (by rintro _ ⟨x, hx, rfl⟩; rw [p2ToComplex.symm_apply_apply]; exact hx)).congr
          fun z hz ↦ by
            obtain ⟨x, hx, rfl⟩ := hz
            change (e₁ (p2ToComplex x)).re = gu (p2ToComplex.symm (p2ToComplex x))
            rw [p2ToComplex.symm_apply_apply, ← hu_eq hx]
      have him : ContDiffOn ℝ ∞ (fun z : ℂ ↦ (e₁ z).im) S :=
        (hgv_sm.comp p2ToComplex.symm.contDiff.contDiffOn (by rintro _ ⟨x, hx, rfl⟩; rw [p2ToComplex.symm_apply_apply]; exact hx)).congr
          fun z hz ↦ by
            obtain ⟨x, hx, rfl⟩ := hz
            change (e₁ (p2ToComplex x)).im = gv (p2ToComplex.symm (p2ToComplex x))
            rw [p2ToComplex.symm_apply_apply, ← hv_eq hx]
      exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn hre).add
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn him).mul (contDiffOn_const (c := Complex.I)))).congr
        fun z _ ↦ (Complex.re_add_im (e₁ z)).symm
    exact hsm_S.mono (by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_right)
  have he_fd_inj : ∀ z ∈ e.source, Injective (fderiv ℝ (⇑e) z) := fun z hz ↦ by
    have hz1 : z ∈ e₁.source := by rw [OpenPartialHomeomorph.restrOpen_source] at hz; exact hz.1
    have hw1 : e₁ z ∈ e₁.target := e₁.map_source hz1
    have h1 := ((he₁_c1.contDiffAt (e₁.open_source.mem_nhds hz1)).differentiableAt one_ne_zero).hasFDerivAt
    have h2 := ((he₁_inv_c1.contDiffAt (e₁.open_target.mem_nhds hw1)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp : HasFDerivAt id ((fderiv ℝ (⇑e₁.symm) (e₁ z)).comp (fderiv ℝ (⇑e₁) z)) z :=
      (h2.comp z h1).congr_of_eventuallyEq
        (Filter.eventually_of_mem (e₁.open_source.mem_nhds hz1) fun y hy ↦ (e₁.left_inv hy).symm)
    have hlin : (fderiv ℝ (⇑e₁.symm) (e₁ z)).comp (fderiv ℝ (⇑e₁) z) = ContinuousLinearMap.id ℝ ℂ :=
      hcomp.unique (hasFDerivAt_id z)
    intro v₁ v₂ hveq
    have hev : fderiv ℝ (⇑e) z = fderiv ℝ (⇑e₁) z := rfl
    rw [hev] at hveq
    calc v₁ = fderiv ℝ (⇑e₁.symm) (e₁ z) (fderiv ℝ (⇑e₁) z v₁) :=
            (DFunLike.congr_fun hlin v₁).symm
      _ = fderiv ℝ (⇑e₁.symm) (e₁ z) (fderiv ℝ (⇑e₁) z v₂) := by rw [hveq]
      _ = v₂ := DFunLike.congr_fun hlin v₂
  have he_inv_sm : ContDiffOn ℝ ∞ (⇑e.symm) e.target := fun w hw ↦ by
    set z := e.symm w
    have hz : z ∈ e.source := e.map_target hw
    have hcd_z : ContDiffAt ℝ ∞ (⇑e) z := he_sm.contDiffAt (e.open_source.mem_nhds hz)
    have hbij : Bijective (fderiv ℝ (⇑e) z) :=
      ⟨he_fd_inj z hz, LinearMap.injective_iff_surjective.mp (he_fd_inj z hz)⟩
    let L_z : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
    have hfd_z : HasFDerivAt (⇑e) (L_z : ℂ →L[ℝ] ℂ) z := (hcd_z.differentiableAt (by simp)).hasFDerivAt
    have hli_cd : ContDiffAt ℝ ∞ (hcd_z.localInverse hfd_z (by simp)) w := by
      have hez : e z = w := e.right_inv hw
      simpa [hez] using hcd_z.to_localInverse hfd_z (by simp)
    have hli_eq : (⇑e.symm) =ᶠ[𝓝 w] hcd_z.localInverse hfd_z (by simp) := by
      have hez : e z = w := e.right_inv hw
      have hsr := (hcd_z.hasStrictFDerivAt hfd_z (by simp)).eventually_right_inverse
      rw [hez] at hsr
      have hcont_li : ContinuousAt (hcd_z.localInverse hfd_z (by simp)) w := hli_cd.continuousAt
      have hval_li : hcd_z.localInverse hfd_z (by simp) w = z := by
        simpa [hez] using hcd_z.localInverse_apply_image hfd_z (by simp)
      have hmem_src : ∀ᶠ u in 𝓝 w, hcd_z.localInverse hfd_z (by simp) u ∈ e.source :=
        hcont_li.eventually (by rw [hval_li]; exact e.open_source.mem_nhds hz)
      filter_upwards [hsr, hmem_src] with u hu hsu
      have h1 : e.symm (e (hcd_z.localInverse hfd_z (by simp) u)) = hcd_z.localInverse hfd_z (by simp) u :=
        e.left_inv hsu
      have hu' : e (hcd_z.localInverse hfd_z (by simp) u) = u := hu
      rw [hu'] at h1; exact h1
    exact (hli_cd.congr_of_eventuallyEq hli_eq).contDiffWithinAt
  have he_clin : ∀ z ∈ e.source, ∀ w : ℂ,
      fderiv ℝ (⇑e) z (hodgeACS f (p2ToComplex.symm z) w) = Complex.I * fderiv ℝ (⇑e) z w :=
    fun z hz w ↦ he₁_clin z (by rw [OpenPartialHomeomorph.restrOpen_source] at hz; exact hz.1) w
  refine ⟨e, hx₀_e, (by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_left.trans he₁_sub),
    he₁_0, he_sm, he_inv_sm, he_clin, ?_⟩
  intro w hw u
  have hz := e.map_target hw
  have hcl := he_clin (e.symm w) hz (fderiv ℝ (⇑e.symm) w u)
  have hcomp : (fderiv ℝ (⇑e) (e.symm w)).comp (fderiv ℝ (⇑e.symm) w) = ContinuousLinearMap.id ℝ ℂ := by
    have h1 := ((he_sm.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((he_inv_sm.contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt id ((fderiv ℝ (⇑e) (e.symm w)).comp (fderiv ℝ (⇑e.symm) w)) w :=
      (h1.comp w h2).congr_of_eventuallyEq
        (Filter.eventually_of_mem (e.open_target.mem_nhds hw) fun y hy ↦ (e.right_inv hy).symm)
    exact h3.unique (hasFDerivAt_id w)
  apply he_fd_inj (e.symm w) hz
  have h1 := DFunLike.congr_fun hcomp (Complex.I * u)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
  rw [h1, hcl]
  have h2 := DFunLike.congr_fun hcomp u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
  rw [h2]

/-- **Public local `C^∞` conformal coordinate chart** around any point `z₀ ∈ U` for a smooth
immersion `f : ℂ → E`. Exposes no private helper types. -/
public lemma exists_smooth_conformal_chart_at
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (himm : ∀ z ∈ U, Injective (fderiv ℝ f z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      z₀ ∈ e.source ∧
      e.source ⊆ U ∧
      e z₀ = 0 ∧
      ContDiffOn ℝ ∞ (⇑e) e.source ∧
      ContDiffOn ℝ ∞ (⇑e.symm) e.target ∧
      (∀ w ∈ e.target,
        ‖fderiv ℝ (f ∘ e.symm) w 1‖ = ‖fderiv ℝ (f ∘ e.symm) w Complex.I‖ ∧
        ⟪fderiv ℝ (f ∘ e.symm) w 1, fderiv ℝ (f ∘ e.symm) w Complex.I⟫_ℝ = 0) := by
  let fP : P2 → E := fun x ↦ f (p2ToComplex x)
  let UP : Set P2 := p2ToComplex ⁻¹' U
  have hUP : IsOpen UP := hU.preimage p2ToComplex.continuous
  have hfP : ContDiffOn ℝ ∞ fP UP := hf.comp p2ToComplex.contDiff.contDiffOn (fun _ hx ↦ hx)
  have himmP : ∀ x ∈ UP, Injective (fderiv ℝ fP x) := fun x hx ↦ by
    have hd : DifferentiableAt ℝ f (p2ToComplex x) :=
      (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [show fderiv ℝ fP x = (fderiv ℝ f (p2ToComplex x)).comp p2ToComplex.toContinuousLinearMap from
      (hd.hasFDerivAt.comp x p2ToComplex.hasFDerivAt).fderiv]
    exact (himm _ hx).comp p2ToComplex.injective
  have hx₀ : p2ToComplex.symm z₀ ∈ UP := by
    change p2ToComplex (p2ToComplex.symm z₀) ∈ U; rwa [p2ToComplex.apply_symm_apply]
  obtain ⟨e, hz_e, he_sub, he_0, he_sm, he_inv_sm, he_clin, he_inv_clin⟩ :=
    exists_smooth_isothermal_chart_at hUP hfP himmP hx₀
  rw [p2ToComplex.apply_symm_apply] at hz_e he_0
  refine ⟨e, hz_e, ?_, he_0, he_sm, he_inv_sm, ?_⟩
  · intro z hz
    obtain ⟨x, hx, hxe⟩ := he_sub hz
    rwa [← hxe]
  · intro w hw
    have hz : e.symm w ∈ e.source := e.map_target hw
    have hx : p2ToComplex.symm (e.symm w) ∈ UP := by
      obtain ⟨x, hxU, hxe⟩ := he_sub hz
      rw [← hxe, p2ToComplex.symm_apply_apply]; exact hxU
    have hbij : Bijective (fderiv ℝ (⇑e.symm) w) := by
      have h1 := ((he_sm.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have h2 := ((he_inv_sm.contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
      have h3 : HasFDerivAt id ((fderiv ℝ (⇑e) (e.symm w)).comp (fderiv ℝ (⇑e.symm) w)) w :=
        (h1.comp w h2).congr_of_eventuallyEq
          (Filter.eventually_of_mem (e.open_target.mem_nhds hw) fun y hy ↦ (e.right_inv hy).symm)
      have hlin := h3.unique (hasFDerivAt_id w)
      have hinj : Injective (fderiv ℝ (⇑e.symm) w) := fun u₁ u₂ heq ↦ by
        calc u₁ = fderiv ℝ (⇑e) (e.symm w) (fderiv ℝ (⇑e.symm) w u₁) := (DFunLike.congr_fun hlin u₁).symm
          _ = fderiv ℝ (⇑e) (e.symm w) (fderiv ℝ (⇑e.symm) w u₂) := by rw [heq]
          _ = u₂ := DFunLike.congr_fun hlin u₂
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let L_inv : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
    let L : ℂ ≃L[ℝ] ℂ := L_inv.symm
    have hL_J : ∀ v : ℂ, L (hodgeACS fP (p2ToComplex.symm (e.symm w)) v) = Complex.I * L v := by
      intro v
      apply L_inv.injective
      rw [L_inv.apply_symm_apply]
      change hodgeACS fP (p2ToComplex.symm (e.symm w)) v = fderiv ℝ (⇑e.symm) w (Complex.I * L v)
      rw [he_inv_clin w hw (L v)]
      congr 1; exact (L_inv.apply_symm_apply v).symm
    have hconf := conformal_of_intertwines_hodgeACS (himmP _ hx) hL_J
    have hfd_eq : fderiv ℝ (f ∘ ⇑e.symm) w =
        (fderiv ℝ fP (p2ToComplex.symm (e.symm w))).comp
          (p2ToComplex.symm.toContinuousLinearMap.comp L.symm.toContinuousLinearMap) := by
      have hd_f : DifferentiableAt ℝ fP (p2ToComplex.symm (e.symm w)) :=
        (hfP.contDiffAt (hUP.mem_nhds hx)).differentiableAt (by simp)
      have hd_einv : DifferentiableAt ℝ (⇑e.symm) w :=
        (he_inv_sm.contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      have heq_fn : (f ∘ ⇑e.symm) = fP ∘ p2ToComplex.symm ∘ ⇑e.symm := by
        ext u; change f (e.symm u) = f (p2ToComplex (p2ToComplex.symm (e.symm u)))
        rw [p2ToComplex.apply_symm_apply]
      rw [heq_fn]
      have hcomp := (hd_f.hasFDerivAt.comp w (p2ToComplex.symm.hasFDerivAt.comp w hd_einv.hasFDerivAt)).fderiv
      rw [hcomp]
      ext u; rfl
    simpa [hfd_eq] using hconf

end SmoothIsothermalCharts

end LeanGeometry.Ilmanen1995

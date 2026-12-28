module

public import LeanGeometry.Geometry.Kahler.MixedRankOne
public import LeanGeometry.Geometry.Kahler.ProjectionCutoff
import LeanGeometry.Geometry.Complex.LeviTransform
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # Lower bounds for Levi forms of ambient tests

The ambient real Hessian has bounded operator norm on the whole
affine space. After holomorphic pullback its Levi form is bounded
below by a multiple of the sum of the squared coordinate Levi forms.
The projection need not be immersive.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix
open scoped ContDiff Manifold ComplexOrder

variable {n d : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Fin d → ℂ)

private theorem lower_leviValue {H : W →L[ℝ] W →L[ℝ] ℝ} {C : ℝ}
    (h : ‖H‖ ≤ C) (v : W) :
    0 ≤ (leviValue H v v).re + C * ∑ i, ‖v i‖ ^ 2 := by
  have hc := (norm_nonneg H).trans h
  have hnorm (y : W) : -(C * ‖y‖ ^ 2) ≤ H y y := by
    have h' : ‖H y y‖ ≤ C * ‖y‖ ^ 2 := by
      rw [sq, ← mul_assoc]
      exact ((H y).le_opNorm y).trans (mul_le_mul_of_nonneg_right
        ((H.le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg y))) (norm_nonneg y))
    rw [Real.norm_eq_abs] at h'
    exact (abs_le.mp h').1
  have hs : ‖v‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
    rw [← Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖)
      (Finset.mem_univ i))
  have hi := hnorm (Complex.I • v)
  rw [norm_smul, Complex.norm_I, one_mul] at hi
  change 0 ≤ (H v v + H (Complex.I • v) (Complex.I • v)) / 4 + _
  linarith only [hnorm v, hi, mul_le_mul_of_nonneg_left hs hc, mul_nonneg hc (sq_nonneg ‖v‖)]

private theorem compact_fderiv_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}
    (h : HasCompactSupport u) (hc : Continuous (fderiv ℝ u)) :
    ∃ C : ℝ, ∀ y, ‖fderiv ℝ u y‖ ≤ C := by
  have hd : HasCompactSupport (fderiv ℝ u) := HasCompactSupport.fderiv ℝ h
  exact HasCompactSupport.exists_bound_of_continuous hd hc

private theorem ambient_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : E → ℝ) (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) :
    ∃ C : ℝ, ∀ y, ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ C := by
  have hd : HasCompactSupport (fderiv ℝ η) := HasCompactSupport.fderiv ℝ hc
  have h₂ : Continuous (fderiv ℝ (fderiv ℝ η)) :=
    ((hη.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  exact compact_fderiv_bound hd h₂

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The sum of the coordinate Levi matrices evaluates to the squared
Euclidean norm of the complex differential. -/
theorem sum_projectionSq_pairing (p : X → W)
    (hp : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (p ∘ e.val.symm) z)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V) :
    (star v ⬝ᵥ (metricMatrix (∑ i, ddC n X (smoothProjectionSq p hp i)) e z *ᵥ v)).re =
      ∑ i, ‖fderiv ℂ (p ∘ e.val.symm) z v i‖ ^ 2 := by
  let ev : ↥(closedForms n X) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun b ↦ metricMatrix b e z
      map_add' := fun a b ↦ metricMatrix_add a b e z
      map_smul' := fun c b ↦ metricMatrix_smul c b e z }
  let J := LinearMap.toMatrix' (fderiv ℂ (p ∘ e.val.symm) z).toLinearMap
  have hJ : ∀ y, J *ᵥ y = fderiv ℂ (p ∘ e.val.symm) z y := LinearMap.toMatrix'_mulVec _
  change (star v ⬝ᵥ (ev (∑ i, ddC n X (smoothProjectionSq p hp i)) *ᵥ v)).re = _
  rw [map_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, ← hJ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : ev (ddC n X (smoothProjectionSq p hp i)) = vecMulVec (star (J i)) (J i) :=
    metricMatrix_ddC_sq p i _ (smoothProjectionSq_apply p hp i) e hz ((hp e z hz).of_le (by simp))
  have h : vecMulVec (star (J i)) (J i) *ᵥ v = (J i ⬝ᵥ v) • star (J i) := by
    rw [vecMulVec_mulVec]
    funext j
    exact mul_comm _ _
  rw [he, h, dotProduct_smul, star_dotProduct_star, smul_eq_mul, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rfl

/-- A compactly supported ambient test admits a uniform lower Levi bound
in all charts of a holomorphic pullback. -/
theorem exists_posSemidef_ddC_pullback (p : X → W)
    (hp : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (p ∘ e.val.symm) z)
    (η : W → ℝ) (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) (t : FunR)
    (ht : ∀ x, t x = η (p x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : Chart n X) (z : V), z ∈ e.val.target →
      (metricMatrix (ddC n X t + C • ∑ i, ddC n X (smoothProjectionSq p hp i)) e z).PosSemidef := by
  obtain ⟨C, hC⟩ := ambient_bound η hη hc
  refine ⟨C, (norm_nonneg (fderiv ℝ (fderiv ℝ η) 0)).trans (hC 0), ?_⟩
  intro e z hz
  have hh := metricMatrix_isHermitian (ddC n X t + C • ∑ i, ddC n X (smoothProjectionSq p hp i))
    e hz
  refine PosSemidef.of_dotProduct_mulVec_nonneg hh fun v ↦ Complex.nonneg_iff.mpr
    ⟨?_, (Complex.conj_eq_iff_im.mp (star_hermitian_pairing hh v v)).symm⟩
  have he : t ∘ e.val.symm = η ∘ (p ∘ e.val.symm) := funext fun y ↦ ht _
  have h₂p : ContDiffAt ℂ 2 (p ∘ e.val.symm) z := (hp e _ hz).of_le (by simp)
  rw [metricMatrix_add, metricMatrix_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, Complex.add_re, Complex.smul_re, smul_eq_mul,
    sum_projectionSq_pairing p hp e hz, metricMatrix_ddC t e hz, dotProduct_leviMatrix, he,
    leviValue_comp_complex hη.contDiffAt h₂p]
  exact lower_leviValue (hC _) _

end LeanGeometry.Kahler

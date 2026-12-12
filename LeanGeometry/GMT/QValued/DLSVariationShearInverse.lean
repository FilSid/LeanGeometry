module

public import LeanGeometry.GMT.QValued.DLSVariationShear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-! # Differential and Jacobian estimates for the inverse variation -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m : ℕ} {Ω : Opens (Source m)} {ρ : Source m → ℝ} {t : ℝ}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

private theorem inverse_at (Φ : Source m ≃ₜ Source m) (hΦ : ContDiff ℝ 1 Φ)
    (x : Source m) (A : Source m ≃L[ℝ] Source m)
    (hA : HasFDerivAt Φ (A : Source m →L[ℝ] Source m) x) :
    ContDiffAt ℝ 1 Φ.symm (Φ x) ∧
    fderiv ℝ Φ.symm (Φ x) = A.symm.toContinuousLinearMap := by
  have hi : ContDiffAt ℝ 1 Φ.symm (Φ x) := by
    apply Φ.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := A) (mem_univ _)
    · change HasFDerivAt Φ _ (Φ.symm (Φ x))
      rwa [Φ.symm_apply_apply]
    exact hΦ.contDiffAt
  refine ⟨hi,?_⟩
  have he : (fderiv ℝ Φ.symm (Φ x)).comp A.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (Source m) :=
    ((hi.differentiableAt one_ne_zero).hasFDerivAt.comp x hA).unique
      (by simpa only [Homeomorph.symm_comp_self] using! (hasFDerivAt_id (𝕜 := ℝ) x))
  apply ContinuousLinearMap.ext
  intro v
  have hh := DFunLike.congr_fun he (A.symm v)
  simpa using hh

/-- Small scalar perturbations in a fixed direction are global C¹
diffeomorphisms. The inverse differential is another rank-one shear. -/
theorem dls_shear_diffeomorphism (hρ : ContDiff ℝ 1 ρ) {K : ℝ≥0}
    (hK : LipschitzWith K ρ) {w : Source m} (hw : ‖w‖ = 1) (ht : |t| * K < 1/2) :
    ∃ Φ : Source m ≃ₜ Source m,
      (∀ y, Φ y = y + t • ρ y • w) ∧ ContDiff ℝ 1 Φ ∧ ContDiff ℝ 1 Φ.symm ∧
      (∀ y, HasFDerivAt Φ (dlsShear t (fderiv ℝ ρ y) w) y) ∧
      (∀ y, 1/2 ≤ 1 + t * fderiv ℝ ρ y w) ∧
      (∀ y, fderiv ℝ Φ.symm (Φ y) =
        dlsShear (-t / (1+t*fderiv ℝ ρ y w)) (fderiv ℝ ρ y) w) ∧
      (∀ y, ‖fderiv ℝ Φ.symm y‖ ≤ 2) ∧
      ∀ y, (1:ℝ)/2 ≤ |(fderiv ℝ Φ.symm y).det| := by
  obtain ⟨Φ,hΦ⟩ := dls_shear_homeo hK hw (show |t| * K < 1 by linarith)
  have he : (Φ : Source m → Source m) = fun y => y + t • ρ y • w := funext hΦ
  have hc : ContDiff ℝ 1 Φ := by
    rw [he]
    fun_prop
  have hd (y : Source m) : HasFDerivAt Φ (dlsShear t (fderiv ℝ ρ y) w) y := by
    rw [he]
    exact (hasFDerivAt_id y).add (((hρ.differentiable one_ne_zero y).hasFDerivAt.smul_const
      w).const_smul t)
  have hlim (y : Source m) : 1/2 ≤ 1 + t * fderiv ℝ ρ y w ∧
      1 + t * fderiv ℝ ρ y w ≤ 2 := by
    have h₀ : |fderiv ℝ ρ y w| ≤ K := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ ρ y).le_opNorm _).trans (by
        rw [hw,mul_one]
        exact norm_fderiv_le_of_lipschitz ℝ hK)
    have h₁ : |t * fderiv ℝ ρ y w| < 1/2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)).trans_lt ht
    constructor <;> linarith [(abs_lt.mp h₁).1,(abs_lt.mp h₁).2]
  have hInv (y : Source m) : ContDiffAt ℝ 1 Φ.symm (Φ y) ∧
      fderiv ℝ Φ.symm (Φ y) =
        dlsShear (-t / (1+t*fderiv ℝ ρ y w)) (fderiv ℝ ρ y) w := by
    obtain ⟨A,hA,hA'⟩ := dlsShear_equiv
      (show 1 + t * fderiv ℝ ρ y w ≠ 0 by linarith [(hlim y).1])
    rw [← hA']
    exact inverse_at Φ hc y A (hA.symm ▸ hd y)
  refine ⟨Φ,hΦ,hc,contDiff_iff_contDiffAt.mpr ?_,hd,fun y => (hlim y).1,
    fun y => (hInv y).2,?_,?_⟩
  · intro z
    obtain ⟨y,rfl⟩ := Φ.surjective z
    exact (hInv y).1
  · intro z
    obtain ⟨y,rfl⟩ := Φ.surjective z
    rw [(hInv y).2,dlsShear]
    refine (norm_add_le ..).trans ?_
    have hpos : 0 < 1+t*fderiv ℝ ρ y w := by linarith [(hlim y).1]
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hpos,
      ContinuousLinearMap.norm_smulRight_apply,hw,mul_one,div_mul_eq_mul_div]
    have hdiv : |t| * ‖fderiv ℝ ρ y‖ / (1 + t * fderiv ℝ ρ y w) ≤ 1 := by
      rw [div_le_iff₀ hpos,one_mul]
      exact ((mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hK)
        (abs_nonneg _)).trans ht.le).trans (hlim y).1
    linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Source m)]
  intro z
  obtain ⟨y,rfl⟩ := Φ.surjective z
  rw [(hInv y).2,dlsShear_det]
  have hpos : 0 < 1+t*fderiv ℝ ρ y w := by linarith [(hlim y).1]
  apply le_trans _ (le_abs_self _)
  rw [div_mul_eq_mul_div,add_div' _ _ _ hpos.ne']
  rw [le_div_iff₀ hpos]
  linarith [(hlim y).2]

end LeanGeometry.QValued

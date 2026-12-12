module

public import LeanGeometry.GMT.QValued.DLSVariationInner
public import LeanGeometry.GMT.QValued.DLSVariationRadialOuter
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The radial inner test in the proof of DLS Proposition 3.2 -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {φ : ℝ → ℝ} {x : Source m} {R : ℝ}

private theorem radial_div {B : Source m →L[ℝ] Source m} {c d : ℝ} {u : Source m}
    (h : ∀ v, B v = c • v + (d * ⟪u,v⟫) • u) :
    dlsDivergence B = m * c + d * ‖u‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  have he : ∑ j, ⟪u,EuclideanSpace.single j 1⟫ ^ 2 = ‖u‖ ^ 2 := by
    simpa only [e,EuclideanSpace.basisFun_apply] using e.sum_sq_inner_left u
  have hh (j : Fin m) :
      B (EuclideanSpace.single j 1) j = c + d * ⟪u,EuclideanSpace.single j 1⟫ ^ 2 := by
    rw [h]
    simp [EuclideanSpace.inner_single_right,pow_two,mul_assoc]
  unfold dlsDivergence
  simp_rw [hh,Finset.sum_add_distrib,← Finset.mul_sum,he]
  simp

private theorem radial_inner {B : Source m →L[ℝ] Source m} {c d : ℝ} {u : Source m}
    (h : ∀ v, B v = c • v + (d * ⟪u,v⟫) • u)
    (A : Source m →L[ℝ] Source n) :
    (∑ j, ⟪A (EuclideanSpace.single j 1),A (B (EuclideanSpace.single j 1))⟫) =
      c * (∑ j, ‖A (EuclideanSpace.single j 1)‖ ^ 2) + d * ‖A u‖ ^ 2 := by
  have he := dls_radial_inner_sum u A (A u)
  rw [real_inner_self_eq_norm_sq] at he
  rw [← he,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h,map_add,map_smul,map_smul,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,mul_assoc]

private theorem radial_test_eval {B : Source m →L[ℝ] Source m} {c d : ℝ} {u : Source m}
    (h : ∀ v, B v = c • v + (d * ⟪u,v⟫) • u) (hd : d * ‖u‖ ^ 2 = d)
    (M : Fin Q → Source m →L[ℝ] Source n) :
    dlsInnerIntegrand B M = -(((m:ℝ)-2) * dlsSheetEnergy M * c +
      d * (dlsSheetEnergy M - 2 * ∑ i, ‖M i u‖ ^ 2)) := by
  unfold dlsInnerIntegrand dlsSheetEnergy
  rw [radial_div h,hd]
  rw [Finset.sum_comm (f := fun j i => ⟪M i (EuclideanSpace.single j 1),
    M i (B (EuclideanSpace.single j 1))⟫)]
  simp_rw [radial_inner h,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => ‖M i (EuclideanSpace.single j 1)‖ ^ 2)]
  ring

/-- The radial vector test yielding (3.6) by one-dimensional localization. -/
theorem dls_radial_inner_variation (hb : IsBounded (Ω : Set (Source m)))
    (hmin : IsDirMinimizing Ω f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (_hR : 0 < R) (hball : closedBall x R ⊆ (Ω : Set (Source m))) (hφ : ContDiff ℝ 1 φ)
    (h0 : ∀ᶠ t in 𝓝 (0:ℝ), φ t = φ 0) (h1 : ∀ t, R ≤ t → φ t = 0) :
    (∫ y, ((m:ℝ)-2) * dlsSheetEnergy (L y) * φ (dist y x) +
      dist y x * deriv φ (dist y x) *
        (dlsSheetEnergy (L y) - 2 * dlsNormalEnergy x y (L y)) ∂μΩ) = 0 := by
  let ρ (y : Source m) := φ (dist y x)
  let F (y : Source m) := ρ y • (y - x)
  have hρ : ContDiff ℝ 1 ρ := dls_contDiff_radial x hφ h0
  have hc : ContDiff ℝ 1 F := hρ.smul (contDiff_id.sub contDiff_const)
  have hv (y : Source m) (hy : y ∉ closedBall x R) : F y = 0 := by
    simp only [F,ρ,h1 _ (not_le.mp (mt mem_closedBall.mpr hy)).le,zero_smul]
  have H := (dls_inner_variation hb hmin hd hc (isCompact_closedBall x R) hball hv).2
  have he (y : Source m) (v : Source m) : fderiv ℝ F y v = ρ y • v +
      (dist y x * deriv φ (dist y x) * ⟪dlsRadialUnit x y,v⟫) • dlsRadialUnit x y := by
    have hD := ((hρ.differentiable one_ne_zero y).hasFDerivAt.smul
      ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x)).fderiv
    have hz : dist y x • dlsRadialUnit x y = y - x := by
      by_cases h : y = x
      · simp [h]
      rw [dlsRadialUnit,dist_eq_norm,smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]
    rw [show F = ρ • (fun z => id z - x) from rfl,hD]
    change ρ y • v + fderiv ℝ ρ y v • (y-x) = _
    rw [← hz,← mul_smul,show fderiv ℝ ρ y v = _ from dls_fderiv_radial x y v hφ h0]
    rw [mul_comm _ (dist y x),mul_assoc]
  have hn (y : Source m) : (dist y x * deriv φ (dist y x)) * ‖dlsRadialUnit x y‖ ^ 2 =
      dist y x * deriv φ (dist y x) := by
    by_cases h : y = x
    · simp [h]
    rw [dlsRadialUnit,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)),one_pow,mul_one]
  simp_rw [fun y => radial_test_eval (he y) (hn y) (L y),integral_neg,neg_eq_zero] at H
  exact H

end LeanGeometry.QValued

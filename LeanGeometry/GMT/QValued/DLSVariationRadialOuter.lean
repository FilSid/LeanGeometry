module

public import LeanGeometry.GMT.QValued.DLSVariationOuter
public import LeanGeometry.GMT.QValued.DLSVariationRadialTest
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Scalar and radial outer tests in the proof of DLS Proposition 3.2 -/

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

private theorem scalar_field (ρ : Source m → ℝ) (h : ContDiff ℝ 1 ρ)
    (hc : HasCompactSupport ρ) (n : ℕ) :
    ∃ C, DLSOuterField (fun p : Source m × Source n => ρ p.1 • p.2) C := by
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous h.continuous
  obtain ⟨B,hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (h.continuous_fderiv one_ne_zero)
  let C := (max A B).toNNReal
  have hC : max A B ≤ (C : ℝ) := Real.le_coe_toNNReal _
  refine ⟨C,(h.comp contDiff_fst).smul contDiff_snd,?_,?_⟩
  · intro y u
    rw [((h.differentiable one_ne_zero y).hasFDerivAt.smul_const u).fderiv,
      ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul ((hB y).trans ((le_max_right A B).trans hC))
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _) C.coe_nonneg
  intro y u
  have he : HasFDerivAt (fun w : Source n => ρ y • w)
      (ρ y • ContinuousLinearMap.id ℝ (Source n)) u :=
    (hasFDerivAt_id u).const_smul (ρ y)
  rw [he.fderiv,norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
    ((hA y).trans ((le_max_left A B).trans hC))

/-- Test the outer equation with (x,u) ↦ ρ(x)u. -/
theorem dls_scalar_outer_variation (hb : IsBounded (Ω : Set (Source m)))
    (hmin : IsDirMinimizing Ω f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    {ρ : Source m → ℝ} (hρ : ContDiff ℝ 1 ρ) {S : Set (Source m)}
    (hs : IsCompact S) (hsΩ : S ⊆ (Ω : Set (Source m))) (hvan : ∀ y ∉ S, ρ y = 0) :
    (∫ y, dlsSheetEnergy (L y) * ρ y +
      ∑ i, ∑ j, fderiv ℝ ρ y (EuclideanSpace.single j 1) *
        ⟪L y i (EuclideanSpace.single j 1),a y i⟫ ∂μΩ) = 0 := by
  let ψ (p : Source m × Source n) := ρ p.1 • p.2
  obtain ⟨C,h⟩ := scalar_field ρ hρ (HasCompactSupport.intro hs hvan) n
  have H := dls_outer_variation hb hmin hd h hs hsΩ (fun y hy _ => by simp [hvan y hy])
  rw [← integral_add (h.integrable_spatial hb hmin.choose_spec.1.1 hd)
    (h.integrable_vertical hb hmin.choose_spec.1.1 hd)] at H
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) H
  change _ = dlsOuterSpatial ψ y (a y) (L y) + dlsOuterVertical ψ y (a y) (L y)
  dsimp only
  rw [add_comm]
  apply congrArg₂ (· + ·)
  · unfold dlsOuterSpatial ψ
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [((hρ.differentiable one_ne_zero y).hasFDerivAt.smul_const (a y i)).fderiv,
      ContinuousLinearMap.smulRight_apply,real_inner_smul_right]
  unfold dlsOuterVertical dlsSheetEnergy ψ
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : HasFDerivAt (fun w : Source n => ρ y • w)
      (ρ y • ContinuousLinearMap.id ℝ (Source n)) (a y i) :=
    (hasFDerivAt_id _).const_smul (ρ y)
  rw [he.fderiv,smul_apply,ContinuousLinearMap.id_apply,real_inner_smul_right,
    real_inner_self_eq_norm_sq,mul_comm]

/-- The radial outer test yielding (3.7) by one-dimensional localization. -/
theorem dls_radial_outer_variation (hb : IsBounded (Ω : Set (Source m)))
    (hmin : IsDirMinimizing Ω f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (_hR : 0 < R) (hball : closedBall x R ⊆ (Ω : Set (Source m))) (hφ : ContDiff ℝ 1 φ)
    (h0 : ∀ᶠ t in 𝓝 (0:ℝ), φ t = φ 0) (h1 : ∀ t, R ≤ t → φ t = 0) :
    (∫ y, dlsSheetEnergy (L y) * φ (dist y x) +
      deriv φ (dist y x) * dlsNormalPairing x y (a y) (L y) ∂μΩ) = 0 := by
  have H := dls_scalar_outer_variation hb hmin hd (dls_contDiff_radial x hφ h0)
    (isCompact_closedBall x R) hball (fun _ hy => h1 _ (not_le.mp (mt mem_closedBall.mpr hy)).le)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) H
  dsimp only [dlsNormalPairing]
  rw [Finset.mul_sum]
  apply congrArg (dlsSheetEnergy (L y) * φ (dist y x) + ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dls_radial_inner_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [dls_fderiv_radial _ _ _ hφ h0,mul_assoc]

end LeanGeometry.QValued

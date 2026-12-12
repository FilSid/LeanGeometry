module

public import LeanGeometry.GMT.QValued.DLSCylinderCoordinates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import LeanGeometry.GMT.QValued.DLSVariationLocal

/-!
# Distributional derivatives under cylindrical extension

Axial integration by parts gives zero. On the other coordinates Fubini's
theorem lifts the weak partial derivatives from the base.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {a b : ℝ} {U : Opens (Source m)}
local notation "X" => Source m
local notation "Y" => Source (m+1)
local notation "Z" => Sym (Source n) Q
local notation "μ" => volume.restrict (U : Set X)
local notation "ν" => volume.restrict (Ioo a b)
local notation "P" => ℝ × X
local notation "C" => (dlsCylCons (m:=m))
local notation "V" => dlsCylinder a b U
local notation "λV" => volume.restrict (dlsCylinder a b U : Set Y)
variable {u v : Source m → ℝ} {j : Fin m} {φ : Source (m+1) → ℝ}

private theorem cyl_mul_integrable (hu : MemLp u 2 μ) (hφ : Continuous φ)
    (hk : HasCompactSupport φ) :
    Integrable (fun z : P => u z.2 * φ (C z)) ((ν).prod μ) := by
  apply (hu.comp_snd ν).integrable_mul (q:=2)
  exact hφ.comp (C).continuous |>.memLp_of_hasCompactSupport (hk.comp_homeomorph (C).toHomeomorph)

private theorem cyl_deriv_integrable (hu : MemLp u 2 μ) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (e : Y) :
    Integrable (fun z : P => u z.2 * fderiv ℝ φ (C z) e) ((ν).prod μ) :=
  cyl_mul_integrable hu ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hk.fderiv_apply ℝ e)

private theorem cyl_axial_integral (hab : a ≤ b) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ (V : Set Y)) (x : X) :
    (∫ t in Ioo a b, fderiv ℝ φ (C (t,x)) (EuclideanSpace.single 0 1)) = 0 := by
  let p (t : ℝ) := C (t,x)
  have hp (t : ℝ) : HasDerivAt p (EuclideanSpace.single 0 1) t := by
    rw [← dlsCylCons_axis]
    exact (C).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have he (t : ℝ) (ht : t ∉ Ioo a b) : φ (p t) = 0 := by
    by_contra hh
    exact ht ((dlsCylCons_mem _ _).mp (hs (subset_tsupport _ hh))).1
  have hc : Continuous (fun t : ℝ => fderiv ℝ φ (C (t,x)) (EuclideanSpace.single 0 1)) :=
    ((hφ.continuous_fderiv (by simp)).comp ((C).continuous.comp
      (continuous_id.prodMk continuous_const))).clm_apply continuous_const
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=φ ∘ p)
      (fun t _ => (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hp t))
      (hc.intervalIntegrable _ _),Function.comp_apply,Function.comp_apply,
    he _ (by simp),he _ (by simp),sub_zero]

/-- Vanishing of the first weak partial derivative on every finite cylinder. -/
theorem dlsCylLift_weak_axis (hab : a ≤ b) (hu : MemLp u 2 μ) :
    IsWeakPartial V (dlsCylLift u) (fun _ => 0) 0 := by
  intro φ hφ hk hs
  simp only [zero_mul,integral_zero]
  rw [← dlsCylCons_mp.integral_comp dlsCylCons_emb]
  simp only [dlsCylLift,ContinuousLinearEquiv.symm_apply_apply]
  rw [integral_prod_symm _ (cyl_deriv_integrable hu hφ hk _)]
  simp only [integral_const_mul,cyl_axial_integral hab hφ hs,mul_zero,integral_zero,neg_zero]

private theorem cyl_slice (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (V : Set Y)) (t : ℝ) :
    let F : X → ℝ := fun y => φ (C (t,y))
    ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ (U : Set X) ∧
      ∀ (x : X) (j : Fin m), fderiv ℝ F x (EuclideanSpace.single j 1) =
        fderiv ℝ φ (C (t,x)) (EuclideanSpace.single j.succ 1) := by
  intro F
  let p (x : X) := C (t,x)
  have hp : ContDiff ℝ ∞ p := (C).contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hsub : tsupport F ⊆ p ⁻¹' tsupport φ := tsupport_comp_subset_preimage _ hp.continuous
  have hk' : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hk.isCompact.image (continuous_snd.comp (C).symm.continuous))
    intro x hx
    exact ⟨p x,hsub (subset_tsupport _ hx),by simp [p]⟩
  refine ⟨hφ.comp hp,hk',fun x hx => ((dlsCylCons_mem _ _).mp (hs (hsub hx))).2,?_⟩
  intro x j
  have hd := (hφ.differentiable (by simp) (p x)).hasFDerivAt.comp x
    ((C).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))
  change fderiv ℝ (φ ∘ p) x _ = _
  rw [hd.fderiv,← dlsCylCons_transverse]
  rfl

/-- The higher weak derivatives are exactly the lifts of the weak
derivatives in the corresponding directions of the base. -/
theorem IsWeakPartial.cylLift (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (h : IsWeakPartial U u v j) :
    IsWeakPartial V (dlsCylLift u) (dlsCylLift v) j.succ := by
  intro φ hφ hk hs
  rw [← dlsCylCons_mp.integral_comp dlsCylCons_emb,← dlsCylCons_mp.integral_comp dlsCylCons_emb]
  simp only [dlsCylLift,ContinuousLinearEquiv.symm_apply_apply]
  rw [integral_prod _ (cyl_mul_integrable hv hφ.continuous hk),
    integral_prod _ (cyl_deriv_integrable hu hφ hk _),← integral_neg]
  apply integral_congr_ae
  filter_upwards with t
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cyl_slice hφ hk hs t
  have he := h _ h₁ h₂ h₃
  simp only [h₄] at he
  exact he

end LeanGeometry.QValued

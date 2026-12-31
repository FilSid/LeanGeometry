module

public import LeanGeometry.Geometry.Kahler.ReflectionAdjugateDivergence
public import LeanGeometry.Geometry.Complex.ReflectionPowerVolume
public import LeanGeometry.Bridges.Kahler.WeakLocalDDC
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Pushing a weak complex Hessian through a ramified normal power

A continuous potential downstairs can be tested by lifting to the cover,
even when only the lift is twice differentiable. The adjugate in each
direction accounts for the complementary Jacobian of the test form.
The argument never takes an inverse derivative at a branch point.
-/

public section
namespace LeanGeometry

open MeasureTheory KAWA Complex Filter Set
open scoped ContDiff

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)

namespace Kahler

/-- A continuous potential on the support of a test suffices for the weak pairing. -/
theorem integrable_mul_localDDC_of_continuousOn {f φ : V → ℝ}
    (hf : ContinuousOn f (tsupport φ)) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (u v : V) :
    Integrable (fun z ↦ f z * localDDC φ z ![u,v]) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have he (a b : V) : Continuous (fun z ↦ fderiv ℝ (fderiv ℝ φ) z a b) :=
    ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  have hs : Function.support (fun z ↦ f z * localDDC φ z ![u,v]) ⊆ tsupport φ := by
    intro z hz
    by_contra hn
    have hj : z ∉ tsupport (fderiv ℝ φ) := fun h ↦ hn (tsupport_fderiv_subset ℝ h)
    apply hz
    simp [localDDC, extDeriv_dC_eq hφ.contDiffAt, leviValue, fderiv_of_notMem_tsupport ℝ hj]
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  refine (hf.mul (Continuous.continuousOn ?_)).integrableOn_compact hc
  simp only [localDDC, extDeriv_dC_eq hφ.contDiffAt, leviValue]
  exact continuous_const.mul (((he _ _).sub (he _ _)).div_const _)

end Kahler

namespace ReflectionCoordinates

variable {H : Type*} [Group H] [Finite H] {ρ : ContRepresentation ℂ H (Fin m → ℂ)}
    {D : Submodule ℂ (Fin m → ℂ)} (B : ReflectionCoordinates ρ D)
local notation "r" => (Nat.card (linearFixingSubgroup ρ D))
local notation "q" => B.normalPower

/-- Pair the continuous potential on the target with a complex Hessian.
The result, multiplied by the sheet number, equals the tested Hessian
upstairs in the adjugate directions. The chart may meet the branch locus. -/
theorem integral_mul_localDDC_normalPower {U : Set V} (hU : IsOpen U)
    (hi : ∀ (g : linearFixingSubgroup ρ D) (z : V), z ∈ U → ρ g.val z ∈ U)
    {f φ : V → ℝ} (hfc : ContinuousOn f (q '' U)) (hf : ContDiffOn ℝ 2 (f ∘ q) U)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ q '' U)
    (u v : V) :
    Integrable (fun b ↦ f b * localDDC φ b ![u,v]) ∧
    Integrable (fun z ↦ φ (q z) *
      localDDC (f ∘ q) z ![B.normalAdjugate z u,B.normalAdjugate z v]) ∧
    (r : ℝ) * (∫ b, f b * localDDC φ b ![u,v]) =
      ∫ z, φ (q z) * localDDC (f ∘ q) z ![B.normalAdjugate z u,B.normalAdjugate z v] := by
  have htest := Kahler.integrable_mul_localDDC_of_continuousOn (hfc.mono hs) hφ hc u v
  have hw := (B.integral_normalPower volume htest).2
  have hd : ContDiff ℝ 2 (φ ∘ q) :=
    hφ.comp ((B.contDiff_normalPower.restrict_scalars ℝ).of_le (by simp))
  have ht := tsupport_comp_subset_preimage φ B.contDiff_normalPower.continuous
  have hcompact : HasCompactSupport (φ ∘ q) :=
    (B.isProperMap_normalPower.isCompact_preimage hc.isCompact).of_isClosed_subset
      (isClosed_tsupport _) ht
  have hu : tsupport (φ ∘ q) ⊆ U := by
    refine ht.trans ?_
    exact (preimage_mono hs).trans (B.preimage_image_normalPower hi).subset
  have hA (a : V) : ContDiff ℂ 1 (fun z ↦ B.normalAdjugate z a) :=
    (B.contDiff_normalAdjugate a).of_le (by simp)
  obtain ⟨-, hright, he⟩ :=
    Kahler.integral_mul_localDDC_of_contDiffOn_of_divergenceFree hU hf hd hcompact hu
      (hA u) (hA v) (fun _ ↦ B.integral_fderiv_normalAdjugate_eq_zero volume u)
      (fun _ ↦ B.integral_fderiv_normalAdjugate_eq_zero volume v)
      (fun _ ↦ B.integral_fderiv_I_smul_normalAdjugate_eq_zero volume u)
      (fun _ ↦ B.integral_fderiv_I_smul_normalAdjugate_eq_zero volume v)
  refine ⟨htest, hright, hw.symm.trans (Eq.trans ?_ he)⟩
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [Function.comp_apply, B.localDDC_comp_normalPower hφ.contDiffAt]
  exact mul_left_comm _ _ _

end ReflectionCoordinates
end LeanGeometry

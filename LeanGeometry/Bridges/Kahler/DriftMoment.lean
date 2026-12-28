module

public import LeanGeometry.Bridges.Kahler.ExteriorDrift
import LeanGeometry.Geometry.Kahler.DriftContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted mass and first moment from a linear drift inequality -/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Filter
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- A nonnegative density W has finite mass and first moment in a smooth
exhaustion F if the weighted divergence of W ∇F is at most (c − d F) W.
The same constants control the first moment, with no loss from truncation. -/
theorem IsPositiveForm.integrable_of_linear_drift (hw : IsPositiveForm w)
    (f F W : FunR) (hF : ∀ t, IsCompact {x | F x ≤ t}) (hW : ∀ x, 0 ≤ W x)
    {c d : ℝ} (hd : 0 < d)
    (hL : ∀ x, W x * hw.driftLaplacian f F x + hw.gradientPair W F x ≤ (c - d * F x) * W x) :
    Integrable (⇑W) (hw.weightedVolume f) ∧
    Integrable (fun x ↦ F x * W x) (hw.weightedVolume f) ∧
    d * (∫ x, F x * W x ∂(hw.weightedVolume f)) ≤
      c * (∫ x, W x ∂(hw.weightedVolume f)) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let μ := hw.weightedVolume f
  let D := fun x ↦ -(W x * hw.driftLaplacian f F x + hw.gradientPair W F x)
  let v := fun x ↦ (1 + |F x|) * W x
  have hv : Continuous v :=
    (continuous_const.add F.contMDiff.continuous.abs).mul W.contMDiff.continuous
  have hv₀ (x : X) : 0 ≤ v x := mul_nonneg (by positivity) (hW x)
  have h : ∀ x, max 0 ((2*c+d)/d) ≤ F x → |d / 2 * v x| ≤ D x := by
    intro x hx
    obtain ⟨h₀,h₁⟩ := max_le_iff.mp hx
    rw [abs_of_nonneg (mul_nonneg (by positivity) (hv₀ x))]
    dsimp only [v,D]
    rw [abs_of_nonneg h₀,← mul_assoc]
    have h₂ : d / 2 * (1 + F x) ≤ -(c - d * F x) := by
      linarith only [(div_le_iff₀ hd).mp h₁]
    exact (mul_le_mul_of_nonneg_right h₂ (hW x)).trans
      (by rw [neg_mul]; exact neg_le_neg (hL x))
  obtain ⟨hi,hj,hk⟩ := hw.integrable_of_exterior_drift_bound f F W F hF
    (continuous_const.mul hv) h (fun x _ ↦ by
      rw [hw.gradientPair_self]
      exact mul_nonneg (hW x) (hw.gradientSq_nonneg F x))
  have hi' : Integrable v μ := by
    simpa only [Pi.mul_apply,← mul_assoc,inv_mul_cancel₀ (show d / 2 ≠ 0 by positivity),one_mul] using
      hi.const_mul (d / 2)⁻¹
  have hiW : Integrable (⇑W) μ := by
    apply hi'.mono' W.contMDiff.continuous.aestronglyMeasurable
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hW x)]
    exact le_mul_of_one_le_left (hW x) (le_add_of_nonneg_right (abs_nonneg _))
  have hiF : Integrable (fun x ↦ F x * W x) μ := by
    apply hi'.mono' (F.contMDiff.continuous.mul W.contMDiff.continuous).aestronglyMeasurable
    refine ae_of_all _ fun x ↦ ?_
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hW x)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hW x)
  have hb : (∫ x, d * (F x * W x) - c * W x ∂μ) ≤ 0 := by
    refine le_trans (integral_mono ((hiF.const_mul d).sub (hiW.const_mul c)) hj ?_) hk
    intro x
    change d * (F x * W x) - c * W x ≤ D x
    unfold D
    linarith only [hL x]
  rw [integral_sub (hiF.const_mul d) (hiW.const_mul c),integral_const_mul,integral_const_mul] at hb
  exact ⟨hiW,hiF,sub_nonpos.mp hb⟩

end LeanGeometry.Kahler

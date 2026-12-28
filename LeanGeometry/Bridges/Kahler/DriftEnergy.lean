module

public import LeanGeometry.Bridges.Kahler.WeightedDivergence
import LeanGeometry.Geometry.Kahler.GradientComposition
import LeanGeometry.Geometry.Kahler.DriftContinuity

/-! # Global Dirichlet energy without a prior Sobolev bound -/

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

/-- A smooth real function has finite Dirichlet energy and satisfies the
untruncated weighted integration by parts formula as soon as u L_f u
and u⟨∇F,∇u⟩ are integrable for one exhaustion F. -/
theorem IsPositiveForm.integrable_gradientSq_of_drift (hw : IsPositiveForm w)
    (f F u : FunR) (hF : ∀ t, IsCompact {x | F x ≤ t})
    (hL : Integrable (fun x ↦ u x * hw.driftLaplacian f u x) (hw.weightedVolume f))
    (hG : Integrable (fun x ↦ u x * hw.gradientPair F u x) (hw.weightedVolume f)) :
    Integrable (hw.gradientSq u) (hw.weightedVolume f) ∧
    (∫ x, hw.gradientSq u x ∂(hw.weightedVolume f)) =
      -(∫ x, u x * hw.driftLaplacian f u x ∂(hw.weightedVolume f)) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let μ := hw.weightedVolume f
  let L := fun x ↦ u x * hw.driftLaplacian f u x
  have he (x : X) : -((-u) x * hw.driftLaplacian f u x + hw.gradientPair (-u) u x) =
      L x + hw.gradientSq u x := by
    have hd : HasDerivAt (fun y : ℝ ↦ -y) (-1) (u x) := (hasDerivAt_id' _).neg
    rw [hw.gradientPair_comp_left u u (-u) (EventuallyEq.refl _ _) hd,hw.gradientPair_self]
    change -(-u x * _ + _) = _
    rw [neg_mul,neg_one_mul,← neg_add,neg_neg]
  have hm : Integrable (fun x ↦ min (L x + hw.gradientSq u x) 0) μ := by
    have hc : Continuous L := u.contMDiff.continuous.mul (hw.driftLaplacian_continuous f u)
    refine hL.abs.mono' (((hc.add (hw.gradientSq_continuous u)).min
      continuous_const).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    change ‖min (L x + hw.gradientSq u x) 0‖ ≤ |L x|
    rw [Real.norm_eq_abs,abs_of_nonpos (min_le_right _ _),neg_le]
    exact le_min ((neg_abs_le _).trans (le_add_of_nonneg_right (hw.gradientSq_nonneg u x)))
      (neg_nonpos.mpr (abs_nonneg _))
  have h := hw.integral_neg_divergence_eq_zero f F (-u) u hF
    (by simp_rw [he]; exact hm)
    (by
      change Integrable (fun x ↦ -u x * hw.gradientPair F u x) μ
      simp_rw [neg_mul]
      exact hG.neg)
  simp_rw [he] at h
  have hi : Integrable (hw.gradientSq u) μ := by
    simpa only [Pi.sub_def,L,add_sub_cancel_left] using h.1.sub hL
  have ht := h.2
  rw [integral_add hL hi] at ht
  exact ⟨hi,eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact ht)⟩

end LeanGeometry.Kahler

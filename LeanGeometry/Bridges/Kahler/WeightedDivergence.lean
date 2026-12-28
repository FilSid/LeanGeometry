module

public import LeanGeometry.Bridges.Kahler.WeightedFlux
import LeanGeometry.Geometry.Kahler.GradientComposition

/-! # A weighted divergence theorem for fields with integrable flux -/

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

/-- Integrability of the absolute flux W⟨∇F,∇p⟩ suffices for exact cancellation
of the divergence. One side of the divergence may still be uncontrolled. -/
theorem IsPositiveForm.integral_neg_divergence_eq_zero (hw : IsPositiveForm w)
    (f F W p : FunR) (hF : ∀ t, IsCompact {x | F x ≤ t})
    (hH : Integrable (fun x ↦ min (-(W x * hw.driftLaplacian f p x +
      hw.gradientPair W p x)) 0) (hw.weightedVolume f))
    (hG : Integrable (fun x ↦ W x * hw.gradientPair F p x) (hw.weightedVolume f)) :
    Integrable (fun x ↦ -(W x * hw.driftLaplacian f p x + hw.gradientPair W p x))
      (hw.weightedVolume f) ∧
    (∫ x, -(W x * hw.driftLaplacian f p x + hw.gradientPair W p x)
      ∂(hw.weightedVolume f)) = 0 := by
  let _ : MeasurableSpace X := borel X
  let μ := hw.weightedVolume f
  have h₀ : Integrable (fun _ : X ↦ (0 : ℝ)) μ := integrable_zero _ _ _
  have h := hw.integrable_neg_divergence f F W p hF hH (hG.inf h₀)
  have he (x : X) : -((-W) x * hw.driftLaplacian f p x + hw.gradientPair (-W) p x) =
      -(-(W x * hw.driftLaplacian f p x + hw.gradientPair W p x)) := by
    have hd : HasDerivAt (fun y : ℝ ↦ -y) (-1) (W x) := (hasDerivAt_id' _).neg
    rw [hw.gradientPair_comp_left W p (-W) (EventuallyEq.refl _ _) hd]
    change -(-W x * _ + _) = _
    rw [neg_mul,neg_one_mul,← neg_add]
  have h' := hw.integrable_neg_divergence f F (-W) p hF
    (by simp_rw [he]; exact h.1.neg.inf h₀)
    (by
      change Integrable (fun x ↦ min (-W x * hw.gradientPair F p x) 0) μ
      simp_rw [neg_mul]
      exact hG.neg.inf h₀)
  have ht := h'.2
  simp_rw [he] at ht
  rw [integral_neg] at ht
  exact ⟨h.1,le_antisymm h.2 (neg_nonpos.mp ht)⟩

end LeanGeometry.Kahler

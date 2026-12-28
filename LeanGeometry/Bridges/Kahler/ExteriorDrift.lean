module

public import LeanGeometry.Bridges.Kahler.WeightedFlux
import LeanGeometry.Geometry.Kahler.DriftContinuity

/-! # Integrability from a drift bound outside a compact sublevel -/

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

/-- A continuous function dominated outside a compact sublevel by the negative
weighted divergence of an outward field W ∇p is integrable. The divergence itself
is integrable and has the expected sign after integration. -/
theorem IsPositiveForm.integrable_of_exterior_drift_bound (hw : IsPositiveForm w)
    (f F W p : FunR) (hF : ∀ t, IsCompact {x | F x ≤ t})
    {v : X → ℝ} (hv : Continuous v) {M : ℝ}
    (hH : ∀ x, M ≤ F x → |v x| ≤ -(W x * hw.driftLaplacian f p x +
      hw.gradientPair W p x))
    (hG : ∀ x, M ≤ F x → 0 ≤ W x * hw.gradientPair F p x) :
    Integrable v (hw.weightedVolume f) ∧
    Integrable (fun x ↦ -(W x * hw.driftLaplacian f p x + hw.gradientPair W p x))
      (hw.weightedVolume f) ∧
    (∫ x, -(W x * hw.driftLaplacian f p x + hw.gradientPair W p x)
      ∂(hw.weightedVolume f)) ≤ 0 := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let μ := hw.weightedVolume f
  let _ : IsFiniteMeasureOnCompacts μ := hw.weightedVolume_isFiniteMeasureOnCompacts f
  let H := fun x ↦ -(W x * hw.driftLaplacian f p x + hw.gradientPair W p x)
  have hcont : Continuous H := ((W.contMDiff.continuous.mul
    (hw.driftLaplacian_continuous f p)).add (hw.gradientPair_continuous W p)).neg
  have hmin {u : X → ℝ} (hc : Continuous u) (hu : ∀ x, M ≤ F x → 0 ≤ u x) :
      Integrable (fun x ↦ min (u x) 0) μ := by
    apply (hc.min continuous_const).integrable_of_hasCompactSupport
    refine HasCompactSupport.intro' (hF M) (hF M).isClosed fun x hx ↦ ?_
    exact min_eq_right (hu x (le_of_not_ge hx))
  have h := hw.integrable_neg_divergence f F W p hF
    (hmin hcont (fun x hx ↦ (abs_nonneg _).trans (hH x hx)))
    (hmin (W.contMDiff.continuous.mul (hw.gradientPair_continuous F p)) hG)
  refine ⟨?_,h⟩
  have hsub := hmin (hcont.sub hv.abs) fun x hx ↦ sub_nonneg.mpr (hH x hx)
  refine (h.1.sub hsub).mono' hv.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  change ‖v x‖ ≤ H x - min (H x - |v x|) 0
  rw [Real.norm_eq_abs,le_sub_comm]
  exact min_le_left _ _

end LeanGeometry.Kahler

module

public import LeanGeometry.Bridges.Kahler.WeightedStokes
import LeanGeometry.Bridges.Kahler.DriftEnergy
import LeanGeometry.Bridges.Kahler.DriftMoment
import LeanGeometry.Geometry.Kahler.ConeLocalEnergy
import Mathlib.Tactic.Ring

/-! # Weighted moments and energy of homogeneous drift eigenfunctions -/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- A drift eigenfunction with rate λ along the gradient of a smooth exhaustion F
has finite weighted square mass, first moment, and Dirichlet energy when F satisfies
a linear drift equation. The two drift equations and all integrals use the same
weight potential f. -/
theorem IsPositiveForm.integrable_sq_and_gradientSq_of_drift_eigenfunction
    (hw : IsPositiveForm w) (f F u : FunR) (hF : ∀ t, IsCompact {x | F x ≤ t})
    {c d rate : ℝ} (hd : 0 < d)
    (hLF : ∀ x, hw.driftLaplacian f F x = c - d * F x)
    (hG : ∀ x, hw.gradientPair F u x = rate * u x)
    (hLu : ∀ x, hw.driftLaplacian f u x = -rate * u x) :
    Integrable (fun x ↦ u x ^ 2) (hw.weightedVolume f) ∧
    Integrable (fun x ↦ F x * u x ^ 2) (hw.weightedVolume f) ∧
    d * (∫ x, F x * u x ^ 2 ∂(hw.weightedVolume f)) ≤
      (c + 2 * rate) * (∫ x, u x ^ 2 ∂(hw.weightedVolume f)) ∧
    Integrable (hw.gradientSq u) (hw.weightedVolume f) ∧
    (∫ x, hw.gradientSq u x ∂(hw.weightedVolume f)) =
      rate * (∫ x, u x ^ 2 ∂(hw.weightedVolume f)) := by
  let W : FunR := u * u
  have hD (x : X) : W x * hw.driftLaplacian f F x + hw.gradientPair W F x ≤
      (c + 2 * rate - d * F x) * W x := by
    rw [hLF, show W = u * u from rfl, hw.gradientPair_mul_left,
      hw.gradientPair_comm u F, hG]
    change u x * u x * (c - d * F x) + (u x * (rate * u x) + u x * (rate * u x)) ≤
      (c + 2 * rate - d * F x) * (u x * u x)
    exact le_of_eq (by ring)
  obtain ⟨hW, hFW, hmoment⟩ := hw.integrable_of_linear_drift f F W hF
    (fun x ↦ mul_self_nonneg (u x)) hd hD
  have hsq : Integrable (fun x ↦ u x ^ 2) (hw.weightedVolume f) := by
    change Integrable (fun x ↦ W x) (hw.weightedVolume f) at hW
    simpa only [W, ContMDiffMap.coe_mul, Pi.mul_apply, pow_two] using hW
  have hLmul (x : X) : u x * hw.driftLaplacian f u x = -rate * u x ^ 2 := by
    rw [hLu]
    ring
  have hGmul (x : X) : u x * hw.gradientPair F u x = rate * u x ^ 2 := by
    rw [hG]
    ring
  obtain ⟨hE, henergy⟩ := hw.integrable_gradientSq_of_drift f F u hF
    (by simpa only [hLmul] using hsq.const_mul (-rate))
    (by simpa only [hGmul] using hsq.const_mul rate)
  refine ⟨hsq, ?_, ?_, hE, ?_⟩
  · simpa only [W, ContMDiffMap.coe_mul, Pi.mul_apply, pow_two] using hFW
  · simpa only [W, ContMDiffMap.coe_mul, Pi.mul_apply, pow_two] using hmoment
  · rw [henergy]
    simp_rw [hLmul]
    rw [integral_const_mul, neg_mul, neg_neg]

end LeanGeometry.Kahler

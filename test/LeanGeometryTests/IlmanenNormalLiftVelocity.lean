module

import LeanGeometry.Ilmanen1995.NormalLiftVelocity
import Mathlib.Util.AssertNoSorry

/-! # Velocity and radial monotonicity along a lifted curve -/

namespace LeanGeometryTests.IlmanenNormalLiftVelocity

open Filter Function Topology LeanGeometry.Ilmanen1995
open scoped ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example
    {f g : ℝ → E} {t : ℝ} {q : E} {R C ζ ρ : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hR : ‖f t - q‖ ≤ R) (hC : ‖deriv f t‖ ≤ C)
    (hpos : dist (g t) (f t) < ζ)
    (hvel : ‖deriv g t - deriv f t‖ ≤ (2 * ρ) * ‖deriv f t‖)
    (hρ : 0 ≤ ρ) (hhalf : ρ ≤ 1 / 2) (hsmall : 4 * (ζ + R * ρ) * C < 1)
    (hone : deriv (fun s ↦ dist (f s) q ^ 2) t = 1) :
    0 < deriv (fun s ↦ dist (g s) q ^ 2) t :=
  deriv_dist_sq_pos_of_velocity_error hf hg hR hC hpos hvel hρ hhalf hsmall hone

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [FiniteDimensional ℝ E]

example
    (X : ProperImmersedSurfaceSlice M E) (hX : ContMDiff IP 𝓘(ℝ, E) ∞ X.position)
    {c : ℝ → M} {t : ℝ} {A : E → E} {f : ℝ → E} {ρ : ℝ}
    (hc : ContMDiffAt IR IP ∞ c t)
    (hA : DifferentiableAt ℝ A (X.position (c t)))
    (heq : A ∘ X.position ∘ c =ᶠ[𝓝 t] f)
    (hclose : ‖fderiv ℝ A (X.position (c t)) - (X.tangentPlane (c t)).val‖ ≤ ρ)
    (hρ : 0 ≤ ρ) (hhalf : ρ ≤ 1 / 2) :
    DifferentiableAt ℝ (X.position ∘ c) t ∧
      ‖deriv (X.position ∘ c) t - deriv f t‖ ≤ (2 * ρ) * ‖deriv f t‖ :=
  velocity_error_of_retraction X hX hc hA heq hclose hρ hhalf

-- The same curve and the same local retraction control the radial speed.
example
    (X : ProperImmersedSurfaceSlice M E) (hX : ContMDiff IP 𝓘(ℝ, E) ∞ X.position)
    {c : ℝ → M} {t : ℝ} {A : E → E} {f : ℝ → E} {ρ : ℝ}
    (hc : ContMDiffAt IR IP ∞ c t)
    (hA : DifferentiableAt ℝ A (X.position (c t)))
    (heq : A ∘ X.position ∘ c =ᶠ[𝓝 t] f)
    (hclose : ‖fderiv ℝ A (X.position (c t)) - (X.tangentPlane (c t)).val‖ ≤ ρ)
    (hρ : 0 ≤ ρ) (hhalf : ρ ≤ 1 / 2)
    {q : E} {R C ζ : ℝ}
    (hf : DifferentiableAt ℝ f t) (hR : ‖f t - q‖ ≤ R) (hC : ‖deriv f t‖ ≤ C)
    (hpos : dist (X.position (c t)) (f t) < ζ) (hsmall : 4 * (ζ + R * ρ) * C < 1)
    (hone : deriv (fun s ↦ dist (f s) q ^ 2) t = 1) :
    0 < deriv (fun s ↦ dist (X.position (c s)) q ^ 2) t := by
  obtain ⟨hg, hvel⟩ := velocity_error_of_retraction X hX hc hA heq hclose hρ hhalf
  exact deriv_dist_sq_pos_of_velocity_error hf hg hR hC hpos hvel hρ hhalf hsmall hone

assert_no_sorry velocity_error_of_retraction
assert_no_sorry deriv_dist_sq_pos_of_velocity_error

end LeanGeometryTests.IlmanenNormalLiftVelocity

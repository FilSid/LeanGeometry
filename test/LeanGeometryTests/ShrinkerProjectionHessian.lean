module

import LeanGeometry.Geometry.Kahler.ProjectionHessian
import Mathlib.Util.AssertNoSorry

/-! # Uniform lower Levi bounds for ambient pullbacks -/

open LeanGeometry.Kahler KAWA Matrix
open scoped ContDiff Manifold ComplexOrder

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "W" => (Fin d → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (p : X → W)
    (hp : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (p ∘ e.val.symm) z)
    (η : W → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    let t : FunR := ⟨η ∘ p, contMDiff_comp_projection p η hη hp⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : Chart n X) (z : V), z ∈ e.val.target →
      (metricMatrix (ddC n X t + C • ∑ i, ddC n X (smoothProjectionSq p hp i)) e z).PosSemidef :=
  exists_posSemidef_ddC_pullback p hp η (hη.of_le (by simp)) hc _ (fun _ ↦ rfl)

assert_no_sorry LeanGeometry.Kahler.sum_projectionSq_pairing
assert_no_sorry LeanGeometry.Kahler.exists_posSemidef_ddC_pullback

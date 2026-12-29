module

import LeanGeometry.Bridges.Kahler.FiberVarianceLocalizationTestFunction
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Filter Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (e : Chart n X) {U : Opens E}
    (hU : (U : Set E) ⊆ (euclideanModelEquiv n) '' e.val.target) (η : 𝓓(U, ℝ)) :
    ∃ u : FunC,
      (∀ z ∈ e.val.target,
        (u : X → ℂ) ∘ e.val.symm =ᶠ[𝓝 z]
          Complex.ofRealCLM ∘ (η : E → ℝ) ∘ euclideanModelEquiv n) ∧
      (∀ x ∉ e.val.symm '' ((euclideanModelEquiv n) ⁻¹' tsupport η),
        (u : X → ℂ) =ᶠ[𝓝 x] 0) :=
  exists_euclidean_chart_test e hU η

assert_no_sorry LeanGeometry.Kahler.exists_euclidean_chart_test

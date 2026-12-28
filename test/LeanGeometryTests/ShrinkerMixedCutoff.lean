module

import LeanGeometry.Geometry.Kahler.MixedCutoff
import Mathlib.Util.AssertNoSorry

/-! # A vanishing cutoff eliminates the full mixed density -/

open LeanGeometry.Kahler KAWA
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

example (w : ↥(closedForms (n + 1) X)) (u : X → W)
    (hu : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ 2 (u ∘ e.val.symm) z)
    (g : Fin n → FunR) (hg : ∀ i x, g i x = ‖u x i‖ ^ 2)
    (η q : FunR) (χ : W → ℝ) (hχ : ContDiff ℝ 2 χ)
    (hq : ∀ x, q x = χ (u x)) (x : X) (hx : χ (u x) = 0) :
    mixedDensity w (Fin.cons (ddC (n + 1) X (q * η)) (fun i ↦ ddC (n + 1) X (g i))) x = 0 := by
  rw [mixedDensity_cutoff w u hu g hg η q χ hχ hq, hq, hx, zero_mul]

assert_no_sorry LeanGeometry.Kahler.leviValue_cutoff
assert_no_sorry LeanGeometry.Kahler.mixedDensity_cutoff

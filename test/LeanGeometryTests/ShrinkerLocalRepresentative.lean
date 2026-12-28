module

import LeanGeometry.Geometry.Kahler.LocalRepresentative
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example {U K : Set X} (hU : IsOpen U) (hK : IsCompact K)
    (hs : K ⊆ U) (f : X → ℝ)
    (hf : ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
      ContDiffAt ℝ ∞ (f ∘ e.val.symm) z) :
    ∃ g : FunR, HasCompactSupport g ∧ ∀ x ∈ K, (g : X → ℝ) =ᶠ[𝓝 x] f := by
  exact exists_smooth_localization hU hK hs f hf

assert_no_sorry LeanGeometry.Kahler.exists_smooth_localization

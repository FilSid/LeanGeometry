module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardSubmersion
import Mathlib.Util.AssertNoSorry

/-! Coordinate gradients split the manifold differential. -/

open LeanGeometry.Kahler
open KAWA Function
open scoped Manifold ContDiff

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "C" => (Fin d → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (s : Fin d → FunR) (Z : X → C)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hdZ : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient (s i) e z) = Pi.single i 1) :
    ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, C) ω Z ∧ ∀ x, Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, C) Z x) :=
  holomorphic_submersion_of_coordinate_gradients hw s Z hhol hdZ

assert_no_sorry LeanGeometry.Kahler.holomorphic_submersion_of_coordinate_gradients

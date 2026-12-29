module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardChart
import Mathlib.Util.AssertNoSorry

/-! Rotated gradients give holomorphic coordinates with prescribed differential. -/

open LeanGeometry.Kahler
open KAWA Complex
open scoped Manifold ContDiff

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (s r : Fin d → FunR)
    (hrot : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      hw.chartGradient (r i) e z = I • hw.chartGradient (s i) e z)
    (hu : ∀ i j x, hw.gradientPair (s i) (s j) x = if i = j then 1 else 0)
    (ho : ∀ i j x, hw.gradientPair (s i) (r j) x = 0) :
    let Z := fun x i ↦ (s i x : ℂ) + I * (r i x : ℂ)
    (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z) ∧
    (∀ i (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient (s i) e z) = Pi.single i 1) :=
  hw.holomorphic_of_rotated_gradients s r hrot hu ho

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.holomorphic_of_rotated_gradients

module

import LeanGeometry.Geometry.Kahler.CurrentTest
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix TopologicalSpace
open scoped Manifold ContDiff Distributions

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin d → ℂ)
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Test" => 𝓓((⊤ : Opens W), ℝ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (w : ↥(closedForms (n + 1) X))
    (p : X → W) (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω (p ∘ e.val.symm) z) (f : X → ℝ) (B : Fin n → Mat)
    (η θ : Test) :
    currentTest w p hp f B (η + θ) = currentTest w p hp f B η + currentTest w p hp f B θ :=
  map_add _ _ _

example (w : ↥(closedForms (n + 1) X))
    (p : X → W) (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω (p ∘ e.val.symm) z) (f : X → ℝ) (B : Fin n → Mat)
    (η : Test) (t : FunR) (ht : ∀ x, t x = η (p x)) (x : X) :
    currentTest w p hp f B η x =
      (f x : ℂ) * ambientMixedDensity w (ddC _ X t) p B x := by
  exact currentTest_apply w p hp f B η t ht x

assert_no_sorry LeanGeometry.Kahler.currentTest
assert_no_sorry LeanGeometry.Kahler.currentTest_apply

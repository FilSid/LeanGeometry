module

import LeanGeometry.Geometry.Kahler.MixedPerturbation
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory Filter
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [MeasurableSpace X]
    {μ : Measure X} {l : Filter X}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯


example (w A : ↥(closedForms (n + 1) X))
    (v u : X → W) (t : ℝ) (ht : t ≠ 0)
    (p : Fin n → FunR) (hp : ∀ i x, p i x = ‖u x i‖ ^ 2)
    (g : (Fin n → Fin 3) → Fin n → FunR)
    (hg : ∀ r i x, g r i x =
      ‖v x i + ((t : ℂ) * ![1,-1,0] (r i)) * u x i‖ ^ 2)
    (hi : ∀ r, IntegrableAtFilter
      (mixedDensity w (Fin.cons A (fun i ↦ ddC _ X (g r i)))) l μ) :
    IntegrableAtFilter (mixedDensity w (Fin.cons A (fun i ↦ ddC _ X (p i)))) l μ := by
  exact integrableAtFilter_mixedDensity_of_perturbations w A v u t ht p hp g hg hi

assert_no_sorry LeanGeometry.Kahler.integrableAtFilter_mixedDensity_of_perturbations

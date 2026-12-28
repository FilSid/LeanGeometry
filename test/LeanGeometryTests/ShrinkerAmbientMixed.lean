module

import LeanGeometry.Geometry.Kahler.AmbientMixed
import Mathlib.Util.AssertNoSorry

/-! # From equality on real projection densities to arbitrary complex tests -/

open LeanGeometry.Kahler KAWA Matrix
open scoped ContDiff Manifold

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
local notation "W" => (Fin d → ℂ)
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

example (w A : ↥(closedForms (n + 1) X)) (p : X → W)
    (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ ω (p ∘ e.val.symm) z)
    (L R : (X → ℂ) →ₗ[ℂ] ℂ)
    (he : ∀ a : Fin n → W,
      let u := fun y ↦ Matrix.of a *ᵥ p y
      let g := smoothProjectionSq u (contDiffAt_linear_projection p hp a)
      let B := fun i ↦ ddC (n + 1) X (g i)
      let D := fun x ↦ (mixedDensity w (Fin.cons A B) x : ℂ)
      L D = R D) (B : Fin n → Mat) :
    L (ambientMixedDensity w A p B) = R (ambientMixedDensity w A p B) := by
  refine LinearMap.eqOn_span ?_ (ambientMixedDensity_mem_span w A p hp B)
  rintro _ ⟨a, rfl⟩
  exact he a

assert_no_sorry LeanGeometry.Kahler.ambientMixedDensity
assert_no_sorry LeanGeometry.Kahler.ambientMixedDensity_apply
assert_no_sorry LeanGeometry.Kahler.contDiffAt_linear_projection
assert_no_sorry LeanGeometry.Kahler.ambientMixedDensity_rank_one
assert_no_sorry LeanGeometry.Kahler.ambientMixedDensity_mem_span

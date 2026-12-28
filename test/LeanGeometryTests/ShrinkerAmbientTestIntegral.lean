module

import LeanGeometry.Geometry.Kahler.AmbientTestIntegral
import Mathlib.Util.AssertNoSorry

/-! # Complex ambient test identity for the Levi form of a scalar test -/

open LeanGeometry.Kahler KAWA Matrix MeasureTheory
open scoped ContDiff Manifold

variable {n d : ℕ} {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [ChartedSpace (Fin (n + 1) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
local notation "W" => (Fin d → ℂ)
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯

example (μ : Measure X) (w : ↥(closedForms (n + 1) X)) (t : FunR)
    (p : X → W)
    (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ ω (p ∘ e.val.symm) z)
    (f ψ : X → ℝ)
    (h : ∀ a : Fin n → W,
      let u := fun y ↦ Matrix.of a *ᵥ p y
      let g := smoothProjectionSq u (contDiffAt_linear_projection p hp a)
      let D := mixedDensity w (Fin.cons (ddC _ X t) (fun i ↦ ddC _ X (g i)))
      Integrable (fun x ↦ f x * D x) μ ∧ Integrable (fun x ↦ ψ x * D x) μ ∧
      (∫ x, f x * D x ∂μ) = ∫ x, ψ x * D x ∂μ)
    (B : Fin n → Mat) :
    (∫ x, (f x : ℂ) * ambientMixedDensity w (ddC _ X t) p B x ∂μ) =
      ∫ x, (ψ x : ℂ) * ambientMixedDensity w (ddC _ X t) p B x ∂μ :=
  (integral_ambientMixedDensity_eq μ w (ddC _ X t) p hp f ψ h B).2.2

assert_no_sorry LeanGeometry.Kahler.integral_ambientMixedDensity_eq

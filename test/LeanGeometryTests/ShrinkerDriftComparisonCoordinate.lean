module

import LeanGeometry.Bridges.Kahler.DriftComparisonCoordinate
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix
open scoped Manifold ContDiff ComplexOrder Topology

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [SigmaCompactSpace X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a) (h : X → Fin m → ℂ)
    (hF : ∀ t, IsCompact {x | f x ≤ t}) (hR : ∀ x, 0 ≤ hs.positive.scalar x)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (fun y ↦ h (e.val.symm y) i) z (hs.positive.chartGradient f e z) =
        (rate i : ℂ) * h (e.val.symm z) i) :
    ∃ (F : FunR) (b : ℝ), (∀ x, F x = f x + b) ∧ (∀ x, 1 ≤ F x) ∧
      (∀ x, hs.positive.gradientSq f x ≤ 2 * a * F x) ∧
      (∀ i, rate i < a → ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
        fderiv ℂ (fun y ↦ h (e.val.symm y) i) z v = 0) ∧
      ∀ i, a ≤ rate i → ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
        ‖fderiv ℂ (fun y ↦ h (e.val.symm y) i) z v‖ ^ 2 ≤
          C * (F (e.val.symm z)) ^ (rate i / a - 1) *
            (star v ⬝ᵥ (metricMatrix w e z *ᵥ v)).re :=
  hs.exists_homogeneous_coordinate_differential_bounds h hF hR hh rate hRate

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_homogeneous_coordinate_differential_bounds

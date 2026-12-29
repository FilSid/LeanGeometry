module

import LeanGeometry.Bridges.Kahler.HorizontalBackwardGlobal
import Mathlib.Util.AssertNoSorry

/-! A flat holomorphic projection on a simply connected base gives global parallel fields. -/

open LeanGeometry.Kahler
open KAWA Matrix Filter Set
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example [SimplyConnectedSpace X]
    (hw : IsPositiveForm w) (b : ↥(closedForms n X)) {d : ℕ}
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix b e z
      P ^ 2 = P ∧ P.trace = (d : ℂ))
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      wirtingerBar (fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix b e y) z v = 0)
    (hR : ∀ (e : Chart n X) x, S x ∈ e.val.target → ∀ u v p,
      chartRealCurvature w e x u v
        (T (((metricMatrix w e (S x))⁻¹ * metricMatrix b e (S x)) *ᵥ S p)) = 0)
    (x₀ : X) (v₀ : E) :
    let P := fun x ↦ let e := achart V x
      (metricMatrix w e (e.val x))⁻¹ * metricMatrix b e (e.val x)
    P x₀ *ᵥ S v₀ = S v₀ → ∃ W : X → E, W x₀ = v₀ ∧
      ∀ y, P y *ᵥ S (W y) = S (W y) ∧ IsParallelAt w W y :=
  hw.exists_parallel_of_flat_projection b hi hbar hR x₀ v₀

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_parallel_of_flat_projection

module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardPotential
import Mathlib.Util.AssertNoSorry

/-! Pairing a radial gradient with a parallel field gives its primitive. -/

open LeanGeometry.Kahler
open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (p : FunR) (W : X → E)
    (hW : ∀ x, IsParallelAt w W x)
    (hH : ∀ (e : Chart n X) y, S y ∈ e.val.target →
      chartRealCovDeriv w e (hw.chartRealGradient p e) y (chartRealField W e y) =
        chartRealField W e y) :
    ∃ s : FunR, ∀ (e : Chart n X) y, S y ∈ e.val.target →
      s (e.val.symm (S y)) = chartRealMetric w e y (hw.chartRealGradient p e y)
        (chartRealField W e y) ∧ hw.chartRealGradient s e y = chartRealField W e y :=
  hw.exists_potential_of_parallel p W hW hH

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_potential_of_parallel

module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardCompact
import Mathlib.Util.AssertNoSorry

/-! Subsequence compactness for isometries in moving charts. -/

open LeanGeometry.Kahler
open KAWA Matrix Filter Metric
open scoped Topology ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "T" => (V →L[ℝ] V)
local notation "B" => (V [⋀^Fin 2]→L[ℝ] ℝ)

example (hw : IsPositiveForm w)
    (e q : Chart n X) {z y : V} (hz : z ∈ e.val.target) (hy : y ∈ q.val.target)
    {x : ℕ → V} (hx : Tendsto x atTop (𝓝 y)) (J : ℕ → T)
    (hJ : ∀ j v, w.val q (x j) ![J j v, Complex.I • J j v] =
      w.val e z ![v, Complex.I • v]) :
    ∃ (φ : ℕ → ℕ) (K : T), StrictMono φ ∧ Function.Injective K ∧
      ∀ v, Tendsto (fun j ↦ J (φ j) v) atTop (𝓝 (K v)) :=
  hw.exists_tendsto_isometry e q hz hy hx J hJ

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_tendsto_isometry

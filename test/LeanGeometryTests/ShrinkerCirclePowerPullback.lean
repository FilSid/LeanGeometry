module

import LeanGeometry.Bridges.Kahler.ShrinkerCirclePowerPullback
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

open KAWA Set MulAction Filter
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x} {D : Submodule ℂ (Fin (m + 1) → ℂ)}
    (P : C.BranchPowerChart D)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "V" => (Fin m → ℂ)

assert_no_sorry differentiableAt_chart_comp_proj
assert_no_sorry differentiableAt_tangent_coordinate

example (B : D ≃L[ℂ] V) :
    DifferentiableOn ℂ (fun y ↦ B ((P.B.e (P.chart (C.proj (B.symm y : E)))).2))
      {p | (B.symm p : E) ∈ C.U ∧ C.proj (B.symm p : E) ∈ P.chart.source} :=
  fun p hp ↦ (P.differentiableAt_tangent_coordinate B p hp.1 hp.2).differentiableWithinAt

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

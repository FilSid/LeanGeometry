module

import LeanGeometry.Bridges.Kahler.ShrinkerCirclePowerParameters
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

open Set KAWA MulAction Filter
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} {C : hw.CircleQuotientChart u hgen t x}
    {D : Submodule ℂ (Fin (m + 1) → ℂ)}
    (P : C.BranchPowerChart D) (B : D ≃L[ℂ] (Fin m → ℂ))

local notation "E" => (Fin (m + 1) → ℂ)
local notation "V" => (Fin m → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

example (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) (F : Q → Y)
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (q : Q) (hq : q ∈ C.branch D ∩ P.chart.source) :
    let p := B (P.B.e (P.chart q)).2
    P.chart.symm (B.symm p : E) = q ∧
      DifferentiableAt ℝ (fun y ↦ F (P.chart.symm (B.symm y : E))) p := by
  obtain ⟨hb, hi⟩ := P.bijOn_tangent_coordinate B hD
  exact ⟨hi hq, P.differentiableAt_tangent_inverse B F hF _ (hb.mapsTo hq)⟩

assert_no_sorry bijOn_tangent_coordinate
assert_no_sorry differentiableAt_tangent_inverse

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

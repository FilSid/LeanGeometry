module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchCover
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction MeasureTheory Filter Function
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    (D : Submodule ℂ (Fin (m + 1) → ℂ)) (B : D ≃L[ℂ] (Fin m → ℂ))

local notation "E" => (Fin (m + 1) → ℂ)
local notation "V" => (Fin m → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

example (T : C.BranchPieces D B) (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) :
    ∃ S : C.BranchPieces D B, S.chart = T.chart ∧ S.piece = T.piece := by
  obtain ⟨hd, hc⟩ := T.partition hD
  exact C.exists_branchPieces_of_partition D B hD T.chart T.piece T.measurable T.mem hd hc

assert_no_sorry exists_branchPieces_of_partition
assert_no_sorry BranchPieces.partition

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

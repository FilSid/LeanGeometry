module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchParameters
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

open KAWA Set MulAction
open scoped Manifold ContDiff

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x} {D : Submodule ℂ (Fin n → ℂ)}
    (P : C.BranchPowerChart D)

local notation "E" => (Fin n → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

assert_no_sorry chart_symm_apply_of_mem
assert_no_sorry bijOn_chart_symm_branch

example (B : D ≃L[ℂ] (Fin m → ℂ))
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) :
    IsOpen ((fun p ↦ (B.symm p : E)) ⁻¹' P.U) ∧
    BijOn (fun p ↦ C.proj (B.symm p : E)) ((fun p ↦ (B.symm p : E)) ⁻¹' P.U)
      (C.branch D ∩ P.chart.source) :=
  ⟨P.isOpen_U.preimage (continuous_subtype_val.comp B.symm.continuous),
    (P.bijOn_chart_symm_branch B hD).congr fun p hp ↦ P.chart_symm_apply_of_mem (B.symm p) hp⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

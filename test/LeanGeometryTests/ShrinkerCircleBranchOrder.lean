module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchOrder
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter Set MulAction
open scoped Manifold ContDiff

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : Submodule ℂ (Fin (m + 1) → ℂ))

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "H" => (stabilizer Circle x.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

example (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) {q : Q} (hq : q ∈ C.branch D)
    (h : Nat.card (linearFixingSubgroup C.ρ D) < Nat.card (orbitStabilizer q))
    (P : C.BranchPowerChart D) : q ∉ P.chart.source := by
  intro hp
  have hm : q ∈ C.branch D ∩ ⋃ R : C.BranchPowerChart D, R.chart.source :=
    ⟨hq, mem_iUnion.mpr ⟨P, hp⟩⟩
  rw [C.branch_inter_iUnion_chart_source D hD] at hm
  exact h.ne' hm.2

assert_no_sorry mem_iUnion_chart_source_iff_orbitStabilizer_eq
assert_no_sorry orbitStabilizer_eq_iff_card_of_mem_branch
assert_no_sorry branch_inter_iUnion_chart_source
assert_no_sorry branch_sdiff_iUnion_chart_source

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

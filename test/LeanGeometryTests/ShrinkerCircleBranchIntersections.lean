module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchIntersections
import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationVolume
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Set MulAction
open scoped Manifold ContDiff

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x} {D M : Submodule ℂ (Fin (m + 1) → ℂ)}

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)
local notation "r" => (Nat.card (linearFixingSubgroup C.ρ D))

variable (C D M)

example (P : C.BranchPowerChart D) (R : C.BranchPowerChart M)
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes)
    (hM : letI := C.finite
      M ∈ (σ).reflectingHyperplanes) (hne : D ≠ M) :
    Disjoint (P.chart.source ∩ R.chart.source) (C.branch D ∪ C.branch M) := by
  refine disjoint_left.mpr ?_
  rintro q ⟨hp, hr⟩ (hd | hm)
  · exact disjoint_left.mp (R.disjoint_chart_source_branch hM hD hne.symm) hr hd
  · exact disjoint_left.mp (P.disjoint_chart_source_branch hD hM hne) hp hm

example
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes)
    (hM : letI := C.finite
      M ∈ (σ).reflectingHyperplanes) (hne : D ≠ M) :
    C.branch D ∩ C.branch M ⊆ {q | r < Nat.card (orbitStabilizer q) ∧
      Nat.card (linearFixingSubgroup C.ρ M) < Nat.card (orbitStabilizer q)} :=
  fun _ h ↦ ⟨(C.branch_inter_branch_subset_card_lt D M hD hM hne h).2,
    (C.branch_inter_branch_subset_card_lt M D hM hD hne.symm ⟨h.2, h.1⟩).2⟩

assert_no_sorry BranchPowerChart.disjoint_chart_source_branch
assert_no_sorry disjoint_generic_branch
assert_no_sorry branch_inter_branch_subset_card_lt

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

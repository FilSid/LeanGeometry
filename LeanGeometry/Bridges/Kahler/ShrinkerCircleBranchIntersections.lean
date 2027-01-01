module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchOrder
import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationVolume
import LeanGeometry.Geometry.Complex.ReflectionInvariant

/-! # Intersections of distinct branches in a circle quotient chart -/

public section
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

/-- The image of an ordinary power chart avoids every other branch of the slice. -/
theorem BranchPowerChart.disjoint_chart_source_branch (P : C.BranchPowerChart D)
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes)
    (hM : letI := C.finite
      M ∈ (σ).reflectingHyperplanes) (hne : D ≠ M) :
    Disjoint P.chart.source (C.branch M) := by
  let := C.finite
  rw [P.chart_source, disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, ⟨hwU, hwM⟩, he⟩
  obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact he.symm)
  obtain ⟨a, -, ha⟩ := (C.smul_eq_iff w hwU z (P.subset hz) g).mp hg
  have hm : z ∈ M := ha ▸ mapsTo_of_mem_reflectingHyperplanes hM a hwM
  exact P.notMem_other_reflectingHyperplane hD hM hne.symm hz hm

variable (C D M)

/-- Points of generic order on one branch lie on no other branch of the slice. -/
theorem disjoint_generic_branch
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes)
    (hM : letI := C.finite
      M ∈ (σ).reflectingHyperplanes) (hne : D ≠ M) :
    Disjoint {q | q ∈ C.branch D ∧ Nat.card (orbitStabilizer q) = r} (C.branch M) := by
  rw [← C.branch_inter_iUnion_chart_source D hD, disjoint_left]
  intro q hq
  obtain ⟨P, hp⟩ := mem_iUnion.mp hq.2
  exact disjoint_left.mp (P.disjoint_chart_source_branch hD hM hne) hp

/-- At every intersection with another branch the stabilizer order jumps. -/
theorem branch_inter_branch_subset_card_lt
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes)
    (hM : letI := C.finite
      M ∈ (σ).reflectingHyperplanes) (hne : D ≠ M) :
    C.branch D ∩ C.branch M ⊆ {q | q ∈ C.branch D ∧ r < Nat.card (orbitStabilizer q)} := by
  rw [← C.branch_sdiff_iUnion_chart_source D hD]
  rintro q ⟨hq, hm⟩
  refine ⟨hq, fun hp ↦ ?_⟩
  have hg : q ∈ C.branch D ∩ ⋃ P : C.BranchPowerChart D, P.chart.source := ⟨hq, hp⟩
  rw [C.branch_inter_iUnion_chart_source D hD] at hg
  exact disjoint_left.mp (C.disjoint_generic_branch D M hD hM hne) hg hm

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

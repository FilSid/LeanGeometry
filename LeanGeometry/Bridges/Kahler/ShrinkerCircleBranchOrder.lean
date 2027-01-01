module

public import LeanGeometry.Bridges.Kahler.ShrinkerCirclePowerTransition
import Mathlib.Algebra.Group.Subgroup.Finite

/-! # The part of a branch covered by ordinary power charts -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter Set MulAction
open scoped Manifold ContDiff

section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : Submodule ℂ (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "H" => (stabilizer Circle x.val)
local notation "K" => (linearFixingSubgroup C.ρ D)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

/-- A point of the branch admits an ordinary power chart precisely when its
circle stabilizer is the pointwise stabilizer of the hyperplane. -/
theorem mem_iUnion_chart_source_iff_orbitStabilizer_eq
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) {q : Q} (hq : q ∈ C.branch D) :
    q ∈ (⋃ P : C.BranchPowerChart D, P.chart.source) ↔
      orbitStabilizer q = (K).map (H).subtype := by
  let := C.finite
  constructor
  · intro h
    obtain ⟨P, hp⟩ := mem_iUnion.mp h
    exact (P.orbitStabilizer_eq hD ⟨q, hp⟩).1 hq
  · intro he
    obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hq
    obtain ⟨P, hp, -⟩ := C.exists_branchPowerChart D
      ((σ).finrank_quotient_of_mem_reflectingHyperplanes hD) hz he univ_mem
    exact mem_iUnion.mpr ⟨P, mem_image_of_mem _ hp⟩

/-- Along the branch, equality of the two orders implies equality of the subgroups. -/
theorem orbitStabilizer_eq_iff_card_of_mem_branch {q : Q} (hq : q ∈ C.branch D) :
    orbitStabilizer q = (K).map (H).subtype ↔ Nat.card (orbitStabilizer q) = Nat.card K := by
  let := C.finite
  constructor
  · intro he
    rw [he, Subgroup.card_map_of_injective (H).subtype_injective]
  · obtain ⟨z, ⟨hz, hd⟩, rfl⟩ := hq
    rw [C.orbitStabilizer_proj hz, Subgroup.card_map_of_injective (H).subtype_injective]
    intro hc
    have hle : K ≤ (σ).stabilizer z := iInf_le _ (⟨z, hd⟩ : D)
    exact congrArg (Subgroup.map (H).subtype) (Subgroup.eq_of_le_of_card_ge hle hc.le).symm

/-- The union of all ordinary power charts cuts out exactly the points of
the branch with generic stabilizer order. -/
theorem branch_inter_iUnion_chart_source
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) :
    (C.branch D ∩ ⋃ P : C.BranchPowerChart D, P.chart.source) =
      {q | q ∈ C.branch D ∧ Nat.card (orbitStabilizer q) = Nat.card K} := by
  ext q
  exact and_congr_right fun hq ↦
    (C.mem_iUnion_chart_source_iff_orbitStabilizer_eq D hD hq).trans
      (C.orbitStabilizer_eq_iff_card_of_mem_branch D hq)

/-- The exceptional points of this branch are exactly those of strictly larger order. -/
theorem branch_sdiff_iUnion_chart_source
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) :
    (C.branch D \ ⋃ P : C.BranchPowerChart D, P.chart.source) =
      {q | q ∈ C.branch D ∧ Nat.card K < Nat.card (orbitStabilizer q)} := by
  let := C.finite
  ext q
  refine and_congr_right fun hq ↦ ?_
  rw [C.mem_iUnion_chart_source_iff_orbitStabilizer_eq D hD hq,
    C.orbitStabilizer_eq_iff_card_of_mem_branch D hq]
  obtain ⟨z, ⟨hz, hd⟩, rfl⟩ := hq
  rw [C.orbitStabilizer_proj hz, Subgroup.card_map_of_injective (H).subtype_injective]
  have hle : K ≤ (σ).stabilizer z := iInf_le _ (⟨z, hd⟩ : D)
  exact ⟨fun h ↦ lt_of_le_of_ne (Subgroup.card_le_of_le hle) (Ne.symm h), ne_of_gt⟩

end

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

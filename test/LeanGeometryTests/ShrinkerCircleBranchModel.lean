module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchModel
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler Set MulAction KAWA
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ) (x : hw.circleLevel u hgen t)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

variable (C : hw.CircleQuotientChart u hgen t x) (D : Submodule ℂ (Fin (n - 1) → ℂ))
local notation "K" => (linearFixingSubgroup C.ρ D)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

example (hD : Module.finrank ℂ (E ⧸ D) = 1)
    {z : E} (hz : z ∈ C.U)
    (hs : orbitStabilizer (C.proj z) = (K).map (H).subtype)
    {W : Set E} (hW : W ∈ 𝓝 z) :
    ∃ P : C.BranchPowerChart D, z ∈ P.U ∧ P.U ⊆ W ∧ IsOpen P.U ∧ P.U ⊆ C.U ∧
      (∀ (g : K) (y : E), y ∈ P.U → C.ρ g.val y ∈ P.U) ∧
      (∀ (g : H) (y : E), y ∈ P.U → C.ρ g y ∈ P.U → g ∈ K) := by
  obtain ⟨P, hp, hw⟩ := C.exists_branchPowerChart D hD hz hs hW
  exact ⟨P, hp, hw, P.isOpen_U, P.subset, P.invariant, P.isolated⟩

-- The power in the local quotient model is the order of the actual
-- stabilizer in the original circle. The complement of the branch is free.
example (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) :
    ∃ S : Set (C.branch D), IsOpen S ∧ Dense S ∧
      ∀ q ∈ S, ∃ P : C.BranchPowerChart D, q.val ∈ C.proj '' P.U ∧
        IsOpen (C.proj '' P.U) ∧ IsOpen (P.B.powerMap '' P.U) ∧
        (∀ z : P.U, (P.e ⟨C.proj z.val, mem_image_of_mem _ z.property⟩ : ℂ × D) =
          ((P.B.e z.val).1 ^ Nat.card (orbitStabilizer q.val), (P.B.e z.val).2)) ∧
        (∀ y : ↥(C.proj '' P.U), y.val ∈ C.branch D ↔ (P.e y).val.1 = 0) ∧
        (∀ y : ↥(C.proj '' P.U), (P.e y).val.1 ≠ 0 → orbitStabilizer y.val = ⊥) := by
  obtain ⟨S, ho, hd, hs⟩ := C.exists_open_dense_branchPowerChart D hD
  refine ⟨S, ho, hd, fun q hq ↦ ?_⟩
  obtain ⟨P, hqP⟩ := hs q hq
  refine ⟨P, hqP, P.isOpen_image, P.isOpen_target, ?_, P.mem_branch_iff hD, ?_⟩
  · have hk : orbitStabilizer q.val = (K).map (H).subtype :=
      (P.orbitStabilizer_eq hD ⟨q.val, hqP⟩).1 q.property
    intro z
    rw [hk, Subgroup.card_map_of_injective (H).subtype_injective]
    exact P.e_proj z
  · exact fun y hy ↦ (P.orbitStabilizer_eq hD y).2 (mt (P.mem_branch_iff hD y).mp hy)

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.exists_branchPowerChart
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.exists_open_dense_branchPowerChart
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.B
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.U
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.isOpen_U
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.subset
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.invariant
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.isolated
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.isOpen_image
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.isOpen_target
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.e
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.e_proj
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.mem_branch_iff
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.orbitStabilizer_eq

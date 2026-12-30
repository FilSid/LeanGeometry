module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranch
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
local notation "L" => (hw.circleLevel u hgen t)
local notation "Q" => (orbitRel.Quotient Circle L)

variable (C : hw.CircleQuotientChart u hgen t x)

example : ContinuousOn C.proj C.U ∧ IsOpenMap ((C.U : Set E).domRestrict C.proj) ∧
    C.proj '' (C.U : Set E) = C.V ∧ ∀ z ∈ C.U, orbitStabilizer (C.proj z) =
      ((ContRepresentation.toRepresentation ℂ H E C.ρ).stabilizer z).map (H).subtype :=
  ⟨C.continuousOn_proj, C.isOpenMap_proj, C.image_proj, fun _ ↦ C.orbitStabilizer_proj⟩

example (g : H) (D : Submodule ℂ E) (hg : (C.ρ g).toLinearMap.fixedSubmodule = D)
    (hd : Module.finrank ℂ (E ⧸ D) = 1) :
    C.branch D = C.V ∩ {q | g.val ∈ orbitStabilizer q} ∧
    Quotient.mk (orbitRel Circle L) x ∈ C.branch D ∧
    ∃ r : ℕ, 1 < r ∧ 1 - 1 / (r : ℚ) ∈ Ioo 0 1 ∧
      ∃ W : Set (C.branch D), IsOpen W ∧ Dense W ∧ ∀ q ∈ W, Nat.card (orbitStabilizer q.val) = r := by
  let := C.finite
  obtain ⟨r, -, hr, hcoeff, hW⟩ := C.exists_branch_order D
    ((ContRepresentation.toRepresentation ℂ H E C.ρ).mem_reflectingHyperplanes.mpr
      ⟨g, hg.symm ▸ hd, hg⟩)
  exact ⟨hg ▸ C.branch_fixedSubmodule g, C.center_mem_branch D, r, hr, hcoeff, hW⟩

example {x' : L} (C' : hw.CircleQuotientChart u hgen t x')
    {D D' : Submodule ℂ E} (he : C.branch D = C'.branch D') :
    IsOpen {q : C.branch D | orbitStabilizer q.val =
      (linearFixingSubgroup C.ρ D).map (H).subtype} ∧
      Nat.card (linearFixingSubgroup C.ρ D) = Nat.card (linearFixingSubgroup C'.ρ D') := by
  refine ⟨(C.isOpen_dense_orbitStabilizer_branch D).1, ?_⟩
  rw [← Subgroup.card_map_of_injective (K := linearFixingSubgroup C.ρ D) (H).subtype_injective,
    C.branch_stabilizer_eq_of_eq C' he, Subgroup.card_map_of_injective
      (stabilizer Circle x'.val).subtype_injective]

-- A nonempty regular level contains a point free for the original action.
example [T2Space X] [PreconnectedSpace X] [FaithfulSMul Circle X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω fun y : X ↦ g • y)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) u t) (hne : Nonempty L) :
    IsOpen {q : Q | orbitStabilizer q = ⊥} ∧ Dense {q : Q | orbitStabilizer q = ⊥} ∧
    ∃ y : L, stabilizer Circle y.val = ⊥ := by
  obtain ⟨ho, hd⟩ := hw.isOpen_dense_free_circleReduction u hgen t hh hreg
  let : Nonempty Q := hne.map (Quotient.mk (orbitRel Circle L))
  obtain ⟨q, hq⟩ := hd.nonempty
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  rw [mem_ofPred_eq, orbitStabilizer_mk, SubMulAction.stabilizer_of_subMul] at hq
  exact ⟨ho, hd, y, hq⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.proj
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.continuousOn_proj
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.isOpenMap_proj
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.image_proj
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.orbitStabilizer_proj
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.branch
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.center_mem_branch
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.branch_fixedSubmodule
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.isOpen_dense_orbitStabilizer_branch
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.branch_stabilizer_eq_of_eq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.exists_branch_order
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.isOpen_dense_free_circleReduction

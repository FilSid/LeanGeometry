module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchSelector
import LeanGeometry.Bridges.Kahler.PoincareLelongRamification
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set MeasureTheory Filter Function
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

example (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) :
    letI := C.finite
    let b := (ramificationCoordinates C.ρ C.injective ⟨D, hD⟩).tangentEquiv
    let π := fun p : V ↦ C.proj (b.symm p : E)
    ∃ T : ℕ → Set V, (∀ i, MeasurableSet (T i)) ∧ Pairwise (Disjoint on T) ∧
      InjOn π (⋃ i, T i) ∧
      π '' (⋃ i, T i) = ⋃ P : C.BranchPowerChart D, π '' {p | (b.symm p : E) ∈ P.U} := by
  let := C.finite
  intro b π
  obtain ⟨T, hm, hd, -, hi, -, hc, ht⟩ := C.exists_branch_pieces D b hD
  refine ⟨T, hm, hd, hi, Set.Subset.antisymm ?_ (iUnion_subset fun P ↦ ?_)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨P, hP⟩ := ht i ⟨p, hi⟩
    exact mem_iUnion.mpr ⟨P, p, hP p hi, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hc P p hp

assert_no_sorry exists_branch_pieces

-- In the coordinates used by the ramification pairing the representative is unique.
example (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) :
    letI := C.finite
    let b := (ramificationCoordinates C.ρ C.injective ⟨D, hD⟩).tangentEquiv
    let π := fun p : V ↦ C.proj (b.symm p : E)
    ∃ S : Set V, MeasurableSet S ∧ S ⊆ {p | (b.symm p : E) ∈ C.U} ∧
      (∀ p ∈ S, ∃ P : C.BranchPowerChart D, (b.symm p : E) ∈ P.U) ∧
      ∀ᵐ p : V, (b.symm p : E) ∈ C.U → ∃! y, y ∈ S ∧ π y = π p := by
  let := C.finite
  intro b π
  obtain ⟨S, hm, hs, hi, hc, hp⟩ := C.exists_measurableSet_injOn_branch_proj D b hD
  refine ⟨S, hm, hs, hp, ?_⟩
  filter_upwards [hc] with p h hu
  obtain ⟨y, hy, he⟩ := h hu
  exact ⟨y, ⟨hy, he⟩, fun z hz ↦ hi hz.1 hy (hz.2.trans he.symm)⟩

assert_no_sorry exists_measurableSet_injOn_branch_proj

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

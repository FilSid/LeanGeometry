module

public import LeanGeometry.Geometry.Complex.LinearStabilizerMeasure
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchModel

/-! # Almost everywhere branch charts of a regular reduction

Use additive Haar measure on the reflecting hyperplane itself to measure
the discarded set of lifts, including all intersections with other branches.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open MeasureTheory Filter Set MulAction KAWA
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

namespace CircleQuotientChart

variable {hw u hgen t x} (C : hw.CircleQuotientChart u hgen t x)
    (D : Submodule ℂ (Fin (n - 1) → ℂ)) [MeasurableSpace D] [BorelSpace D]
    (μ : Measure D) [μ.IsAddHaarMeasure]
local notation "K" => (linearFixingSubgroup C.ρ D)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

/-- On a transverse subspace the actual circle stabilizer is almost everywhere the
embedded pointwise stabilizer. -/
theorem ae_orbitStabilizer_proj :
    ∀ᵐ z ∂μ, z.val ∈ C.U → orbitStabilizer (C.proj z.val) = (K).map (H).subtype := by
  let := C.finite
  filter_upwards [ae_stabilizer_eq_linearFixingSubgroup C.ρ D μ] with z he hz
  rw [C.orbitStabilizer_proj hz, he]

/-- At almost every lift on a reflecting hyperplane, the orbit projection has a
power chart of the exact circle stabilizer order inside each prescribed neighborhood. -/
theorem ae_exists_branchPowerChart (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) :
    ∀ᵐ z ∂μ, z.val ∈ C.U →
      Nat.card (orbitStabilizer (C.proj z.val)) = Nat.card K ∧
      1 < Nat.card (orbitStabilizer (C.proj z.val)) ∧
      ∀ W ∈ 𝓝 z.val, ∃ P : C.BranchPowerChart D, z.val ∈ P.U ∧ P.U ⊆ W ∧
        ∀ y : P.U, (P.e ⟨C.proj y.val, mem_image_of_mem _ y.property⟩ : ℂ × D) =
          ((P.B.e y.val).1 ^ Nat.card (orbitStabilizer (C.proj z.val)), (P.B.e y.val).2) := by
  let := C.finite
  filter_upwards [C.ae_orbitStabilizer_proj D μ] with z he hz
  have hs := he hz
  have hc : Nat.card (orbitStabilizer (C.proj z.val)) = Nat.card K := by
    rw [hs, Subgroup.card_map_of_injective (H).subtype_injective]
  rw [hc]
  refine ⟨rfl, one_lt_card_linearFixingSubgroup C.ρ D hD, ?_⟩
  intro W hW
  obtain ⟨P, hp, hw⟩ := C.exists_branchPowerChart D
    ((σ).finrank_quotient_of_mem_reflectingHyperplanes hD) hz hs hW
  exact ⟨P, hp, hw, P.e_proj⟩

end CircleQuotientChart
end LeanGeometry.Kahler.IsPositiveForm

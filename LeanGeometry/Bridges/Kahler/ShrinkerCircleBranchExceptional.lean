module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Exceptional points of a branch in tangential coordinates -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction MeasureTheory Filter
open scoped Manifold ContDiff

section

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

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "r" => (Nat.card (linearFixingSubgroup C.ρ D))

/-- In tangent coordinates the lifts with exceptional stabilizer order form
a null set. -/
theorem volume_branch_exceptional_parameters (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) :
    MeasureTheory.volume {p : V | (B.symm p : E) ∈ C.U ∧
      Nat.card (orbitStabilizer (C.proj (B.symm p : E))) ≠ r} = 0 := by
  let μ : Measure D := (MeasureTheory.volume : Measure V).map B.symm
  let : μ.IsAddHaarMeasure := B.symm.isAddHaarMeasure_map MeasureTheory.volume
  have h := ae_of_ae_map B.symm.continuous.measurable.aemeasurable
    (C.ae_exists_branchPowerChart D μ hD)
  refine measure_mono_null ?_ (ae_iff.mp h)
  exact fun p hp he ↦ hp.2 (he hp.1).1

/-- To map the exceptional part of a branch to a null set, it suffices
to differentiate the coordinate map within the exceptional lifts. -/
theorem volume_image_branch_exceptional_of_differentiableOn (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) (U : Set Q) (L : Q → V)
    (hd : DifferentiableOn ℝ (fun y ↦ L (C.proj (B.symm y : E)))
      {p : V | (B.symm p : E) ∈ C.U ∧ C.proj (B.symm p : E) ∈ U ∧
        Nat.card (orbitStabilizer (C.proj (B.symm p : E))) ≠ r}) :
    MeasureTheory.volume (L '' ((C.branch D ∩ U) \ {q | Nat.card (orbitStabilizer q) = r})) = 0 := by
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero MeasureTheory.volume hd
      (measure_mono_null (fun p hp ↦ And.intro hp.1 hp.2.2)
        (C.volume_branch_exceptional_parameters D B hD)))
  rintro _ ⟨q, ⟨⟨⟨z, ⟨hz, hzD⟩, rfl⟩, hu⟩, hn⟩, rfl⟩
  refine ⟨B ⟨z, hzD⟩, ?_, ?_⟩
  · rw [mem_ofPred_eq, B.symm_apply_apply]
    exact ⟨hz, hu, hn⟩
  · simp only [B.symm_apply_apply]

/-- In any coordinates differentiable along the branch lifts over `U`,
the points of nongeneric stabilizer order have measure zero. -/
theorem volume_image_branch_exceptional (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) (U : Set Q) (L : Q → V)
    (hd : ∀ p : V, (B.symm p : E) ∈ C.U → C.proj (B.symm p : E) ∈ U →
      DifferentiableAt ℝ (fun y ↦ L (C.proj (B.symm y : E))) p) :
    MeasureTheory.volume (L '' ((C.branch D ∩ U) \ {q | Nat.card (orbitStabilizer q) = r})) = 0 :=
  C.volume_image_branch_exceptional_of_differentiableOn D B hD U L
    fun p hp ↦ (hd p hp.1 hp.2.1).differentiableWithinAt

end

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

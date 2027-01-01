module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchExceptional
import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchOrder
import Mathlib.Util.AssertNoSorry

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

example (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) (U : Set Q) (L : Q → V)
    (hd : ∀ z ∈ C.U, C.proj z ∈ U → DifferentiableAt ℝ (L ∘ C.proj) z) :
    MeasureTheory.volume (L '' ((C.branch D \ ⋃ P : C.BranchPowerChart D, P.chart.source) ∩ U)) =
      0 := by
  let A : V →L[ℝ] E := (D.subtypeL.comp B.symm.toContinuousLinearMap).restrictScalars ℝ
  rw [C.branch_sdiff_iUnion_chart_source D hD]
  refine measure_mono_null (image_mono ?_)
    (C.volume_image_branch_exceptional D B hD U L ?_)
  · exact fun q hq ↦ ⟨⟨hq.1.1, hq.2⟩, ne_of_gt hq.1.2⟩
  · intro p hp hu
    change DifferentiableAt ℝ ((L ∘ C.proj) ∘ A) p
    exact (hd _ hp hu).comp p A.differentiableAt

end

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 2 → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω X] {w : ↥(closedForms 2 X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin 2 → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart 2 X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    (D : Submodule ℂ (Fin 1 → ℂ)) (B : D ≃L[ℂ] (Fin 0 → ℂ))

local notation "E" => (Fin 1 → ℂ)
local notation "V" => (Fin 0 → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

example (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) (U : Set Q) (L : Q → V) :
    MeasureTheory.volume (L '' ((C.branch D ∩ U) \
      {q | Nat.card (orbitStabilizer q) = Nat.card (linearFixingSubgroup C.ρ D)})) = 0 := by
  refine C.volume_image_branch_exceptional D B hD U L fun p _ _ ↦ ?_
  have he : (fun y ↦ L (C.proj (B.symm y : E))) = fun _ : V ↦ (0 : V) :=
    funext fun _ ↦ Subsingleton.elim _ _
  rw [he]
  exact differentiableAt_const _

assert_no_sorry volume_branch_exceptional_parameters
assert_no_sorry volume_image_branch_exceptional_of_differentiableOn
assert_no_sorry volume_image_branch_exceptional

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

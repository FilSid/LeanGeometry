module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchParameters
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationTestForm

/-! # Tangent coordinates and representatives on an ordinary branch -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

open Set KAWA MulAction Filter
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} {C : hw.CircleQuotientChart u hgen t x}
    {D : Submodule ℂ (Fin (m + 1) → ℂ)}
    (P : C.BranchPowerChart D) (B : D ≃L[ℂ] (Fin m → ℂ))

local notation "E" => (Fin (m + 1) → ℂ)
local notation "V" => (Fin m → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- The second component in reflection coordinates gives ordinary coordinates
on the branch, with inverse given by the inverse power chart on the hyperplane. -/
theorem bijOn_tangent_coordinate (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) :
    let L := fun q : Q ↦ B (P.B.e (P.chart q)).2
    let ι := fun p : V ↦ P.chart.symm (B.symm p : E)
    let W := {p : V | (B.symm p : E) ∈ P.U}
    BijOn L (C.branch D ∩ P.chart.source) W ∧ LeftInvOn ι L (C.branch D ∩ P.chart.source) := by
  let := C.finite
  intro L ι W
  have hb : BijOn ι W (C.branch D ∩ P.chart.source) := P.bijOn_chart_symm_branch B hD
  have hr : RightInvOn ι L W := by
    intro p hp
    change B (P.B.e (P.chart (P.chart.symm (B.symm p : E)))).2 = p
    rw [P.chart_symm_apply_of_mem (B.symm p) hp, P.chart_proj hp,
      P.B.map_normalPower, P.B.map_subtype]
    exact B.apply_symm_apply p
  have hl := hb.surjOn.leftInvOn_of_rightInvOn hr
  exact ⟨hb.symm ⟨hl, hr⟩, hl⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A representative with differentiable lift is differentiable in the
ordinary tangent coordinates along the branch. -/
theorem differentiableAt_tangent_inverse (F : Q → Y)
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (p : V) (hp : (B.symm p : E) ∈ P.U) :
    DifferentiableAt ℝ (fun y ↦ F (P.chart.symm (B.symm y : E))) p := by
  let A : V →L[ℝ] E := (D.subtypeL.comp B.symm.toContinuousLinearMap).restrictScalars ℝ
  have hu := P.subset hp
  have ho : A p ∈ C.liftedOverlap C :=
    ⟨hu, C.image_proj ▸ mem_image_of_mem _ hu⟩
  have hd : DifferentiableAt ℝ ((F ∘ C.proj) ∘ A) p := (hF _ ho).comp p A.differentiableAt
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(A.continuous.continuousAt (x := p)) (P.isOpen_U.mem_nhds hp)] with y hy
  exact congrArg F (P.chart_symm_apply_of_mem (B.symm y) hy)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchPieces
import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchOrder

/-! # Restriction of ordinary branch pieces to open sets of the quotient -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPieces

open Set KAWA MulAction MeasureTheory
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x}

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "V" => (Fin m → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

variable {D : Submodule ℂ (Fin (m + 1) → ℂ)} {B : D ≃L[ℂ] (Fin m → ℂ)}
    (S : C.BranchPieces D B)

private theorem mem_U_of_mem_iUnion {p : V} (hp : p ∈ ⋃ i, S.piece i) :
    (B.symm p : E) ∈ C.U := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  exact (S.chart i).subset (S.mem i p hi)

/-- The pieces above an open set give a measurable parametrization of
exactly the points of generic order on the branch in that set. -/
theorem bijOn_inter
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes)
    {U : Set Q} (hu : IsOpen U) :
    let π := fun p : V ↦ C.proj (B.symm p : E)
    let r := Nat.card (linearFixingSubgroup C.ρ D)
    MeasurableSet ((⋃ i, S.piece i) ∩ π ⁻¹' U) ∧
      BijOn π ((⋃ i, S.piece i) ∩ π ⁻¹' U)
        ((C.branch D ∩ U) ∩ {q | Nat.card (orbitStabilizer q) = r}) := by
  intro π r
  constructor
  · have hc : ContinuousOn π (⋃ i, S.piece i) :=
      C.continuousOn_proj.comp (continuous_subtype_val.comp B.symm.continuous).continuousOn
        (fun _ hp ↦ S.mem_U_of_mem_iUnion hp)
    obtain ⟨W, hw, he⟩ := continuousOn_iff'.mp hc U hu
    rw [inter_comm, he]
    exact hw.measurableSet.inter (MeasurableSet.iUnion S.measurable)
  · have h := S.bijOn hD
    rw [C.branch_inter_iUnion_chart_source D hD] at h
    rw [inter_right_comm]
    exact h.inter_mapsTo (mapsTo_preimage π U) inter_subset_right

/-- If the integrand vanishes off the preimage of a set, restricting the
pieces to that preimage preserves their integral. -/
theorem setIntegral_inter_eq (U : Set Q) {f : V → ℂ}
    (hf : ∀ p, (B.symm p : E) ∈ C.U → C.proj (B.symm p : E) ∉ U → f p = 0) :
    (∫ p in (⋃ i, S.piece i) ∩ (fun p : V ↦ C.proj (B.symm p : E)) ⁻¹' U, f p) =
      ∫ p in ⋃ i, S.piece i, f p := by
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (MeasurableSet.iUnion S.measurable) inter_subset_left ?_
  exact fun p hp ↦ hf p (S.mem_U_of_mem_iUnion hp.1) (fun h ↦ hp.2 ⟨hp.1, h⟩)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPieces

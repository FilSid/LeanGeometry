module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchMeasure
public import LeanGeometry.Bridges.Kahler.ShrinkerCirclePowerTransition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Ordinary power charts in tangential parameters -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "V" => (Fin m → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- In any tangential coordinates almost every lift in the chart has the
generic stabilizer order and projects into an ordinary power chart. -/
theorem ae_mem_branchPowerChart_source (D : Submodule ℂ E) (B : D ≃L[ℂ] V)
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes) :
    ∀ᵐ p : V, (B.symm p : E) ∈ C.U →
      Nat.card (orbitStabilizer (C.proj (B.symm p : E))) = Nat.card (linearFixingSubgroup C.ρ D) ∧
      ∃ P : C.BranchPowerChart D, C.proj (B.symm p : E) ∈ P.chart.source := by
  let μ : Measure D := (MeasureTheory.volume : Measure V).map B.symm
  let : μ.IsAddHaarMeasure := B.symm.isAddHaarMeasure_map MeasureTheory.volume
  have h := ae_of_ae_map B.symm.continuous.measurable.aemeasurable
    (C.ae_exists_branchPowerChart D μ hD)
  filter_upwards [h] with p hp hu
  obtain ⟨hr, -, hc⟩ := hp hu
  obtain ⟨P, hP, -⟩ := hc univ univ_mem
  exact ⟨hr, P, mem_image_of_mem _ hP⟩

/-- Pointwise convergence on the ordinary part of each branch gives almost
everywhere convergence in tangential coordinates, with a common exceptional
set for all the reflecting hyperplanes. -/
theorem ae_tendsto_tangent_of_tendsto_on_branchPowerChart (φ : ℕ → Q → ℝ) :
    letI := C.finite
    let I := ↥(ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes
    ∀ B : ∀ d : I, d.val ≃L[ℂ] V,
      (∀ (d : I) (P : C.BranchPowerChart d.val), ∀ q ∈ C.branch d.val ∩ P.chart.source,
        Tendsto (fun n ↦ φ n q) atTop (𝓝 1)) →
      ∀ᵐ p : V, ∀ d : I, ((B d).symm p : E) ∈ C.U →
        Tendsto (fun n ↦ φ n (C.proj ((B d).symm p : E))) atTop (𝓝 1) := by
  let := C.finite
  intro I B hφ
  refine ae_all_iff.mpr fun d ↦ ?_
  filter_upwards [C.ae_mem_branchPowerChart_source d.val (B d) d.property] with p hp hu
  obtain ⟨-, P, hP⟩ := hp hu
  exact hφ d P _ ⟨⟨_, ⟨hu, ((B d).symm p).property⟩, rfl⟩, hP⟩

-- Use the tangent equivalences appearing in the ramification pairing.

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

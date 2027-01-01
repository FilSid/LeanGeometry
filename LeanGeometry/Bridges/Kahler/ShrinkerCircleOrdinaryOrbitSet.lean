module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleFreeSheets
public import LeanGeometry.Bridges.Kahler.ShrinkerCirclePowerTransition

/-! # Free neighborhoods and ordinary power charts on the orbit space -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Set MulAction
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ)

local notation "E" => (Fin n → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- The open set covered by free chart images and the sources of ordinary
power charts for reflecting hyperplanes. -/
@[expose] noncomputable def ordinaryOrbitSet : Set Q :=
  ⋃ (x : hw.circleLevel u hgen t) (C : hw.CircleQuotientChart u hgen t x),
    letI := C.finite
    let σ := ContRepresentation.toRepresentation ℂ (stabilizer Circle x.val) E C.ρ
    C.freeOverlap C ∪ ⋃ d : ↥(σ.reflectingHyperplanes), ⋃ P : C.BranchPowerChart d.val,
      P.chart.source

theorem isOpen_ordinaryOrbitSet : IsOpen (hw.ordinaryOrbitSet u hgen t) := by
  refine isOpen_iUnion fun x ↦ isOpen_iUnion fun C ↦ ?_
  exact (C.isOpen_freeOverlap C).union (isOpen_iUnion fun _ ↦
    isOpen_iUnion fun P ↦ P.chart.open_source)

variable {hw u hgen t} {x : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

namespace CircleQuotientChart

theorem freeOverlap_subset_ordinaryOrbitSet :
    C.freeOverlap C ⊆ hw.ordinaryOrbitSet u hgen t := by
  intro q hq
  exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨C, Or.inl hq⟩⟩

theorem proj_mem_ordinaryOrbitSet_of_free {z : E} (hz : z ∈ C.U)
    (hs : orbitStabilizer (C.proj z) = ⊥) :
    C.proj z ∈ hw.ordinaryOrbitSet u hgen t := by
  have hv : C.proj z ∈ C.V := C.image_proj ▸ mem_image_of_mem _ hz
  exact C.freeOverlap_subset_ordinaryOrbitSet ⟨⟨hv, hv⟩, hs⟩

local notation "σ" => (ContRepresentation.toRepresentation ℂ (stabilizer Circle x.val) E C.ρ)

theorem chart_source_subset_ordinaryOrbitSet (D : Submodule ℂ E)
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) (P : C.BranchPowerChart D) :
    P.chart.source ⊆ hw.ordinaryOrbitSet u hgen t := by
  intro q hq
  let := C.finite
  exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨C, Or.inr
    (mem_iUnion.mpr ⟨⟨D, hD⟩, mem_iUnion.mpr ⟨P, hq⟩⟩)⟩⟩

end CircleQuotientChart
end LeanGeometry.Kahler.IsPositiveForm

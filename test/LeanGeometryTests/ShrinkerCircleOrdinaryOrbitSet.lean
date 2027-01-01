module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrdinaryOrbitSet
import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchOrder
import Mathlib.Util.AssertNoSorry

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

variable {hw u hgen t} {x : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

namespace CircleQuotientChart

local notation "σ" => (ContRepresentation.toRepresentation ℂ (stabilizer Circle x.val) E C.ρ)

example {z : E} (hz : z ∈ C.U) (hs : orbitStabilizer (C.proj z) = ⊥) :
    hw.ordinaryOrbitSet u hgen t ∈ 𝓝 (C.proj z) :=
  (hw.isOpen_ordinaryOrbitSet u hgen t).mem_nhds (C.proj_mem_ordinaryOrbitSet_of_free hz hs)

example (D : Submodule ℂ E) (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) {q : Q} (hq : q ∈ C.branch D)
    (hr : Nat.card (orbitStabilizer q) = Nat.card (linearFixingSubgroup C.ρ D)) :
    hw.ordinaryOrbitSet u hgen t ∈ 𝓝 q := by
  have hm : q ∈ C.branch D ∩ ⋃ P : C.BranchPowerChart D, P.chart.source := by
    rw [C.branch_inter_iUnion_chart_source D hD]
    exact ⟨hq, hr⟩
  obtain ⟨P, hp⟩ := mem_iUnion.mp hm.2
  exact (hw.isOpen_ordinaryOrbitSet u hgen t).mem_nhds
    (C.chart_source_subset_ordinaryOrbitSet D hD P hp)

assert_no_sorry ordinaryOrbitSet
assert_no_sorry isOpen_ordinaryOrbitSet
assert_no_sorry freeOverlap_subset_ordinaryOrbitSet
assert_no_sorry proj_mem_ordinaryOrbitSet_of_free
assert_no_sorry chart_source_subset_ordinaryOrbitSet

end CircleQuotientChart
end LeanGeometry.Kahler.IsPositiveForm

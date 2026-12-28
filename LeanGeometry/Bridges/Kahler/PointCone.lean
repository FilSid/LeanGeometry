module

public import LeanGeometry.Bridges.Kahler.WeakPotentialTests
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # The zero-dimensional cone

A connected regular part of dimension zero consists of one point.
Its dense embedding in a Hausdorff affine model is surjective. There
are no nonzero two-forms and the zero function is a weak potential.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Topology MeasureTheory
open scoped Manifold ContDiff

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X]

/-- In dimension zero the connected regular manifold is a singleton. -/
theorem subsingleton_of_chart_zero [PreconnectedSpace X] : Subsingleton X := by
  have : DiscreteTopology X := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    let e := achart (Fin 0 → ℂ) x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have he : e.val.source = {x} := by
      ext y
      constructor
      · intro hy
        exact e.val.injOn hy hx (Subsingleton.elim _ _)
      rintro rfl
      exact hx
    exact he ▸ e.val.open_source
  exact subsingleton_of_preconnected_totallyDisconnected

/-- The whole space is regular and any normalized potential is zero. -/
theorem dense_range_chart_zero [ConnectedSpace X] [TopologicalSpace Y] [T2Space Y]
    {j : X → Y} (hd : DenseRange j) (F : Y → ℝ) (o : Y) :
    Function.Surjective j ∧ Subsingleton Y ∧ ∀ y, F y - F o = 0 := by
  have : Subsingleton X := subsingleton_of_chart_zero
  let x : X := Classical.arbitrary X
  have he (y : Y) : y = j x := by
    have hs : range j ⊆ {j x} := by
      rintro _ ⟨z,rfl⟩
      exact congrArg j (Subsingleton.elim z x)
    exact closure_minimal hs isClosed_singleton (hd y)
  have h : Subsingleton Y := ⟨fun y z ↦ (he y).trans (he z).symm⟩
  exact ⟨fun y ↦ ⟨x,(he y).symm⟩,h,fun y ↦ by rw [Subsingleton.elim y o,sub_self]⟩

/-- The unique two-form has the zero function as weak potential. -/
theorem weakPotential_chart_zero (w : ↥(closedForms 0 X)) :
    w = 0 ∧ IsWeakPotential w ⊤ 0 := by
  have hw : w = 0 := by
    apply Subtype.ext
    change (w : RawForm 0 X) = 0
    funext e z
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    exact (w.val e z).map_eq_zero_of_eq (i := 0) (j := 1) v (Subsingleton.elim _ _) (by decide)
  refine ⟨hw,fun e ↦ ⟨?_,?_⟩⟩
  · exact locallyIntegrableOn_zero
  intro v η
  simp [hw,leviTestValue]

end LeanGeometry.Kahler

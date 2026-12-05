module

public import LeanGeometry.Ilmanen1995.SlitBoundaryHalfEdges

/-! # The two physical lifts of an isolated slit interior point -/

namespace LeanGeometry.Ilmanen1995

open Equiv Function Set

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

/-- If the chosen interior material point belongs to just one embedded
edge, its entire boundary fiber consists of its two distinct banks. -/
public theorem slitBoundaryProjection_fiber_eq_oppositeBanks
    {Edge X : Type*} (next : Perm (Edge × Bool)) (path : Edge → I → X)
    (hEnd : ∀ e, slitDirectedEdgePath path e 1 = slitDirectedEdgePath path (next e) 0)
    (d : Edge) (hInjective : Injective (path d)) (t : I°)
    (hOther : ∀ e, e ≠ d → path d ⟨t.val,Ioo_subset_Icc_self t.property⟩ ∉ range (path e)) :
    let s : I := ⟨t.val,Ioo_subset_Icc_self t.property⟩
    let π := slitBoundaryProjection next (slitDirectedEdgePath path) hEnd
    let x := slitBoundaryPoint next (d,false) s
    let y := slitBoundaryPoint next (d,true) (unitInterval.symm s)
    π ⁻¹' ({path d s} : Set X) = {x,y} ∧ x ≠ y := by
  intro s π x y
  have hRepr := slitBoundary_oppositeBanks_readout next path hEnd (d,false)
    (⟨(unitInterval.symm s).val,by
      change 0 < 1-t.val ∧ 1-t.val < 1
      exact ⟨sub_pos.mpr t.property.2,sub_lt_self _ t.property.1⟩⟩ : I°)
  have hInj : y ≠ x := by
    have hyx : slitBoundaryPoint next (d,true) (unitInterval.symm s) ≠
        slitBoundaryPoint next (d,false) (unitInterval.symm (unitInterval.symm s)) := hRepr.1
    simpa only [unitInterval.symm_symm] using hyx
  refine ⟨?_,hInj.symm⟩
  ext z
  obtain ⟨⟨⟨e,b⟩,u⟩,rfl⟩ := Quotient.exists_rep z
  change slitDirectedEdgePath path (e,b) u = path d s ↔ slitBoundaryPoint next (e,b) u ∈ {x,y}
  constructor
  · intro h
    let v : I := if b then unitInterval.symm u else u
    have hRead : path e v = path d s := h
    have hed : e = d := by
      by_contra he
      exact hOther e he ⟨v,hRead⟩
    subst e
    have hv : v = s := hInjective hRead
    cases b
    · have hu : u = s := hv
      exact mem_insert_iff.mpr (Or.inl (congrArg (slitBoundaryPoint next (d,false)) hu))
    · have hu : u = unitInterval.symm s := by
        change unitInterval.symm u = s at hv
        rw [← hv,unitInterval.symm_symm]
      exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr
        (congrArg (slitBoundaryPoint next (d,true)) hu)))
  · intro h
    rcases mem_insert_iff.mp h with h | h
    · exact congrArg π h
    · have hy : π y = path d s := by
        change path d (unitInterval.symm (unitInterval.symm s)) = path d s
        rw [unitInterval.symm_symm]
      exact (congrArg π (mem_singleton_iff.mp h)).trans hy

end LeanGeometry.Ilmanen1995

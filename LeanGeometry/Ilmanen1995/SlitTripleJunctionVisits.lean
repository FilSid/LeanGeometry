module

public import LeanGeometry.Ilmanen1995.SlitBoundaryHalfEdges
import Mathlib.Tactic.FinCases

/-! # The three actual corner visits at a transverse slit junction -/

namespace LeanGeometry.Ilmanen1995

open Equiv Function Set

local notation "I" => unitInterval

/-- Counterclockwise rotation of the three outgoing rays at one material
junction, transported along their actual endpoint labels. -/
@[expose] public def slitJunctionRotation {Edge X : Type*} (vertex : Edge × Bool → X)
    (p : X) (rays : Fin 3 ≃ {d // vertex d = p}) : Perm {d // vertex d = p} :=
  (rays.symm.trans (finRotate 3)).trans rays

private theorem vertexEdgeEndRotation_read {Edge X : Type*} (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) {p : X} (d : {d // vertex d = p}) :
    vertexEdgeEndRotation vertex rotate d.val = (rotate p d).val := by
  obtain ⟨d,h⟩ := d
  subst p
  rfl

/-- An arrival along the reverse of ray (i) continues along the preceding
counterclockwise ray. The three transitions use the actual material
endpoint fiber, even when this fiber is part of a larger graph. -/
public theorem slitDartContinuation_at_junction {Edge X : Type*} (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (p : X)
    (rays : Fin 3 ≃ {d // vertex d = p})
    (hRotate : rotate p = slitJunctionRotation vertex p rays) (i : Fin 3) :
    slitDartContinuation vertex rotate (slitDartReverse Edge (rays i).val) =
      (rays ((finRotate 3).symm i)).val := by
  let R := vertexEdgeEndRotation vertex rotate
  let j := (finRotate 3).symm i
  have hR : R (rays j).val = (rays i).val := by
    rw [show R (rays j).val = (rotate p (rays j)).val from vertexEdgeEndRotation_read vertex rotate (rays j),
      hRotate]
    unfold slitJunctionRotation
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, j, Equiv.apply_symm_apply]
  change R.symm ((slitDartReverse Edge) ((slitDartReverse Edge) _)) = _
  have hRev : slitDartReverse Edge (slitDartReverse Edge (rays i).val) = (rays i).val :=
    (slitDartReverse Edge).left_inv _
  rw [hRev]
  exact (R.symm_apply_eq).mpr hR.symm

/-- The corner after each outgoing junction ray pairs its signed material
bank with the corner before the next ray. -/
public theorem edgeSideCorner_at_junction {Edge X : Type*} (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (p : X)
    (rays : Fin 3 ≃ {d // vertex d = p})
    (hRotate : rotate p = slitJunctionRotation vertex p rays) (after : Edge × Bool → Bool)
    (i : Fin 3) :
    edgeSideCorner (vertexEdgeEndRotation vertex rotate) after ((rays i).val,after (rays i).val) =
      ((rays (finRotate 3 i)).val,!(after (rays (finRotate 3 i)).val)) := by
  rw [edgeSideCorner_apply_after, vertexEdgeEndRotation_read vertex rotate (rays i), hRotate]
  unfold slitJunctionRotation
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The four-flag successor and the directed bank continuation read the
same outgoing ray and its actual phase at a three-ray junction. -/
public theorem edgeSideSuccessor_at_junction {Edge X : Type*} (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (p : X)
    (rays : Fin 3 ≃ {d // vertex d = p})
    (hRotate : rotate p = slitJunctionRotation vertex p rays) (after : Edge × Bool → Bool)
    (hPhase : ∀ d, after (slitDartReverse Edge d) = !(after d)) (i : Fin 3) :
    let d := slitDartReverse Edge (rays i).val
    let g := (rays ((finRotate 3).symm i)).val
    edgeSideSuccessor vertex rotate after (d,after d) = (g,after g) := by
  intro d g
  rw [slitDartContinuation_readout vertex rotate after hPhase d,
    slitDartContinuation_at_junction vertex rotate p rays hRotate i]

private theorem slitDirectedEdgePath_zero_eq_vertex {Edge X : Type*} (vertex : Edge × Bool → X)
    (path : Edge → I → X) (hStart : ∀ e, path e 0 = vertex (e,false))
    (hEnd : ∀ e, path e 1 = vertex (e,true)) (d : Edge × Bool) :
    slitDirectedEdgePath path d 0 = vertex d := by
  obtain ⟨e,b⟩ := d
  cases b <;> simp [slitDirectedEdgePath,unitInterval.symm_zero,hStart,hEnd]

/-- If a material vertex is avoided by the open edges, its entire
cut-open boundary fiber consists of its outgoing endpoint occurrences.
The terminal representatives are read through the genuine continuation. -/
public theorem slitBoundaryProjection_fiber_eq_vertexCorners {Edge X : Type*}
    (vertex : Edge × Bool → X) (rotate : ∀ x, Perm {d // vertex d = x})
    (path : Edge → I → X) (hStart : ∀ e, path e 0 = vertex (e,false))
    (hEnd : ∀ e, path e 1 = vertex (e,true))
    (p : X) (hInterior : ∀ e (t : I), t ≠ 0 → t ≠ 1 → path e t ≠ p) :
    let next := slitDartContinuation vertex rotate
    let π := slitBoundaryProjection next (slitDirectedEdgePath path)
      (slitDirectedEdgePath_continue vertex rotate path hStart hEnd)
    π ⁻¹' ({p} : Set X) =
      range (fun d : {d // vertex d = p} ↦ slitBoundaryCorner next d.val) := by
  intro next π
  have hRead (d : Edge × Bool) : π (slitBoundaryCorner next d) = vertex d :=
    slitDirectedEdgePath_zero_eq_vertex vertex path hStart hEnd d
  apply subset_antisymm
  · intro z hz
    obtain ⟨⟨d,t⟩,rfl⟩ := Quotient.exists_rep z
    change π (slitBoundaryPoint next d t) = p at hz
    change slitBoundaryPoint next d t ∈ _
    by_cases ht₀ : t = 0
    · subst t
      have hV : vertex d = p := (hRead d).symm.trans hz
      exact ⟨⟨d,hV⟩,rfl⟩
    by_cases ht₁ : t = 1
    · subst t
      rw [slitBoundaryPoint_end] at hz ⊢
      have hV : vertex (next d) = p := (hRead (next d)).symm.trans hz
      exact ⟨⟨next d,hV⟩,rfl⟩
    · obtain ⟨e,b⟩ := d
      change slitDirectedEdgePath path (e,b) t = p at hz
      cases b
      · exact (hInterior e t ht₀ ht₁ hz).elim
      · have h0 : unitInterval.symm t ≠ 0 := by
          intro h
          apply ht₁
          have hh := congrArg unitInterval.symm h
          simpa only [unitInterval.symm_symm, unitInterval.symm_zero] using hh
        have h1 : unitInterval.symm t ≠ 1 := by
          intro h
          apply ht₀
          have hh := congrArg unitInterval.symm h
          simpa only [unitInterval.symm_symm, unitInterval.symm_one] using hh
        exact (hInterior e (unitInterval.symm t) h0 h1 hz).elim
  · rintro _ ⟨d,rfl⟩
    exact (hRead d.val).trans d.property

/-- The entire fiber over an isolated three-ray graph junction consists
of three distinct corner visits with the same material projection. -/
public theorem slitBoundaryProjection_three_junction_visits {Edge X : Type*}
    (vertex : Edge × Bool → X) (rotate : ∀ x, Perm {d // vertex d = x})
    (path : Edge → I → X) (hStart : ∀ e, path e 0 = vertex (e,false))
    (hEnd : ∀ e, path e 1 = vertex (e,true))
    (p : X) (rays : Fin 3 ≃ {d // vertex d = p})
    (hInterior : ∀ e (t : I), t ≠ 0 → t ≠ 1 → path e t ≠ p) :
    let next := slitDartContinuation vertex rotate
    let π := slitBoundaryProjection next (slitDirectedEdgePath path)
      (slitDirectedEdgePath_continue vertex rotate path hStart hEnd)
    let visits := fun i : Fin 3 ↦ slitBoundaryCorner next (rays i).val
    π ⁻¹' ({p} : Set X) = range visits ∧ Injective visits := by
  intro next π visits
  refine ⟨?_, (slitBoundaryCorner_injective next).comp (Subtype.val_injective.comp rays.injective)⟩
  rw [show π ⁻¹' ({p} : Set X) = _
    from slitBoundaryProjection_fiber_eq_vertexCorners vertex rotate path hStart hEnd p hInterior]
  apply subset_antisymm
  · rintro _ ⟨d,rfl⟩
    obtain ⟨i,hi⟩ := rays.surjective d
    exact ⟨i,congrArg (fun a : {d // vertex d = p} ↦ slitBoundaryCorner next a.val) hi⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨rays i,rfl⟩

end LeanGeometry.Ilmanen1995

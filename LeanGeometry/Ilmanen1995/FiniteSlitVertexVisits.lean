module

public import LeanGeometry.Ilmanen1995.SlitTripleJunctionVisits
public import Mathlib.Data.Fintype.EquivFin

/-! # Exact slit boundary visits at vertices of arbitrary finite valence -/

namespace LeanGeometry.Ilmanen1995

open Equiv Function Set

local notation "I" => unitInterval

/-- Rotation on the actual material endpoint fiber, in the supplied
counterclockwise order. -/
@[expose] public def slitVertexCyclicRotation {Edge X : Type*} {k : ℕ}
    (vertex : Edge × Bool → X) (p : X) (rays : Fin k ≃ {d // vertex d = p}) :
    Perm {d // vertex d = p} :=
  (rays.symm.trans (finRotate k)).trans rays

private theorem globalRotation_apply_at_vertex {Edge X : Type*} (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) {p : X} (d : {d // vertex d = p}) :
    vertexEdgeEndRotation vertex rotate d.val = (rotate p d).val := by
  obtain ⟨d,h⟩ := d
  subst p
  rfl

/-- At any vertex of finite valence, arrival along the reverse of ray
(i) continues along the preceding ray. This applies to a vertex of
the full graph, without truncating its incident edges. -/
public theorem slitDartContinuation_at_cyclic_vertex {Edge X : Type*} {k : ℕ}
    (vertex : Edge × Bool → X) (rotate : ∀ x, Perm {d // vertex d = x})
    (p : X) (rays : Fin k ≃ {d // vertex d = p})
    (hRotate : rotate p = slitVertexCyclicRotation vertex p rays) (i : Fin k) :
    slitDartContinuation vertex rotate (slitDartReverse Edge (rays i).val) =
      (rays ((finRotate k).symm i)).val := by
  let R := vertexEdgeEndRotation vertex rotate
  let j := (finRotate k).symm i
  have hR : R (rays j).val = (rays i).val := by
    rw [show R (rays j).val = (rotate p (rays j)).val from
      globalRotation_apply_at_vertex vertex rotate (rays j), hRotate]
    unfold slitVertexCyclicRotation
    simp only [trans_apply, symm_apply_apply, j, apply_symm_apply]
  have hRev : slitDartReverse Edge (slitDartReverse Edge (rays i).val) = (rays i).val :=
    (slitDartReverse Edge).left_inv _
  change R.symm (slitDartReverse Edge (slitDartReverse Edge (rays i).val)) = _
  rw [hRev]
  exact R.symm_apply_eq.mpr hR.symm

/-- The same local sector is read as the bank after one ray and the bank
before its successor, in the signed occurrence representation. -/
public theorem edgeSideCorner_at_cyclic_vertex {Edge X : Type*} {k : ℕ}
    (vertex : Edge × Bool → X) (rotate : ∀ x, Perm {d // vertex d = x})
    (p : X) (rays : Fin k ≃ {d // vertex d = p})
    (hRotate : rotate p = slitVertexCyclicRotation vertex p rays) (after : Edge × Bool → Bool) (i : Fin k) :
    edgeSideCorner (vertexEdgeEndRotation vertex rotate) after ((rays i).val, after (rays i).val) =
      ((rays (finRotate k i)).val, !(after (rays (finRotate k i)).val)) := by
  rw [edgeSideCorner_apply_after, globalRotation_apply_at_vertex vertex rotate (rays i), hRotate]
  unfold slitVertexCyclicRotation
  simp only [trans_apply, symm_apply_apply]

/-- The signed bank successor makes the same predecessor step as the
directed continuation at a vertex of arbitrary finite valence. -/
public theorem edgeSideSuccessor_at_cyclic_vertex {Edge X : Type*} {k : ℕ}
    (vertex : Edge × Bool → X) (rotate : ∀ x, Perm {d // vertex d = x})
    (p : X) (rays : Fin k ≃ {d // vertex d = p})
    (hRotate : rotate p = slitVertexCyclicRotation vertex p rays) (after : Edge × Bool → Bool)
    (hPhase : ∀ d, after (slitDartReverse Edge d) = !(after d)) (i : Fin k) :
    let d := slitDartReverse Edge (rays i).val
    let g := (rays ((finRotate k).symm i)).val
    edgeSideSuccessor vertex rotate after (d,after d) = (g,after g) := by
  intro d g
  rw [slitDartContinuation_readout vertex rotate after hPhase d,
    slitDartContinuation_at_cyclic_vertex vertex rotate p rays hRotate i]

/-- Each outgoing endpoint at a vertex avoiding the open material edges
labels one point of the material projection fiber. These are all the
points of that fiber, even when the walk returns to the same vertex. -/
@[expose] public noncomputable def slitBoundaryVertexFiberEquiv {Edge X : Type*}
    (vertex : Edge × Bool → X) (rotate : ∀ x, Perm {d // vertex d = x})
    (path : Edge → I → X) (hStart : ∀ e, path e 0 = vertex (e,false))
    (hEnd : ∀ e, path e 1 = vertex (e,true))
    (p : X) (hInterior : ∀ e (t : I), t ≠ 0 → t ≠ 1 → path e t ≠ p) :
    let next := slitDartContinuation vertex rotate
    let π := slitBoundaryProjection next (slitDirectedEdgePath path)
      (slitDirectedEdgePath_continue vertex rotate path hStart hEnd)
    {d // vertex d = p} ≃ ↥(π ⁻¹' ({p} : Set X)) := by
  intro next π
  have hFiber : π ⁻¹' ({p} : Set X) =
      range (fun d : {d // vertex d = p} ↦ slitBoundaryCorner next d.val) :=
    slitBoundaryProjection_fiber_eq_vertexCorners vertex rotate path hStart hEnd p hInterior
  let f (d : {d // vertex d = p}) : ↥(π ⁻¹' ({p} : Set X)) :=
    ⟨slitBoundaryCorner next d.val, hFiber.symm ▸ mem_range_self d⟩
  refine .ofBijective f ⟨?_,?_⟩
  · intro d e h
    exact Subtype.ext (slitBoundaryCorner_injective next (congrArg Subtype.val h))
  · intro z
    have hz := (Set.ext_iff.mp hFiber z.val).mp z.property
    obtain ⟨d,hd⟩ := hz
    exact ⟨d,Subtype.ext hd⟩

/-- The fiber correspondence sends a material endpoint label to its
actual outgoing corner visit. -/
@[simp] public theorem slitBoundaryVertexFiberEquiv_apply {Edge X : Type*}
    (vertex : Edge × Bool → X) (rotate : ∀ x, Perm {d // vertex d = x})
    (path : Edge → I → X) (hStart : ∀ e, path e 0 = vertex (e,false))
    (hEnd : ∀ e, path e 1 = vertex (e,true))
    (p : X) (hInterior : ∀ e (t : I), t ≠ 0 → t ≠ 1 → path e t ≠ p)
    (d : {d // vertex d = p}) :
    (slitBoundaryVertexFiberEquiv vertex rotate path hStart hEnd p hInterior d).val =
      slitBoundaryCorner (slitDartContinuation vertex rotate) d.val := rfl

/-- An exact finite ordering of the actual outgoing rays labels the
entire material vertex fiber, with one visit per ray. -/
@[expose] public noncomputable def slitBoundaryOrderedVertexFiber {Edge X : Type*} {k : ℕ}
    (vertex : Edge × Bool → X) (rotate : ∀ x, Perm {d // vertex d = x})
    (path : Edge → I → X) (hStart : ∀ e, path e 0 = vertex (e,false))
    (hEnd : ∀ e, path e 1 = vertex (e,true))
    (p : X) (hInterior : ∀ e (t : I), t ≠ 0 → t ≠ 1 → path e t ≠ p)
    (rays : Fin k ≃ {d // vertex d = p}) :
    let next := slitDartContinuation vertex rotate
    let π := slitBoundaryProjection next (slitDirectedEdgePath path)
      (slitDirectedEdgePath_continue vertex rotate path hStart hEnd)
    Fin k ≃ ↥(π ⁻¹' ({p} : Set X)) :=
  rays.trans (slitBoundaryVertexFiberEquiv vertex rotate path hStart hEnd p hInterior)

/-- The (i)-th actual vertex visit is entered along the reverse of the
following ray and leaves along ray (i). -/
public theorem slitBoundaryOrderedVertexFiber_enter {Edge X : Type*} {k : ℕ}
    (vertex : Edge × Bool → X) (rotate : ∀ x, Perm {d // vertex d = x})
    (path : Edge → I → X) (hStart : ∀ e, path e 0 = vertex (e,false))
    (hEnd : ∀ e, path e 1 = vertex (e,true))
    (p : X) (hInterior : ∀ e (t : I), t ≠ 0 → t ≠ 1 → path e t ≠ p)
    (rays : Fin k ≃ {d // vertex d = p})
    (hRotate : rotate p = slitVertexCyclicRotation vertex p rays) (i : Fin k) :
    slitBoundaryPoint (slitDartContinuation vertex rotate)
      (slitDartReverse Edge (rays (finRotate k i)).val) 1 =
      (slitBoundaryOrderedVertexFiber vertex rotate path hStart hEnd p hInterior rays i).val := by
  change _ = slitBoundaryCorner (slitDartContinuation vertex rotate) (rays i).val
  rw [slitBoundaryPoint_end, slitDartContinuation_at_cyclic_vertex vertex rotate p rays hRotate,
    symm_apply_apply]

end LeanGeometry.Ilmanen1995

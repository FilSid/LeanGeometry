module

public import LeanGeometry.Ilmanen1995.CoreFanCollarEuler
public import LeanGeometry.Ilmanen1995.NativeTriangleCenterFan
import LeanGeometry.Ilmanen1995.CommonSlitSubdivision
import Mathlib.Data.Fin.Rev

/-! # One ordered physical subdivision for every edge of the selected core -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Geometry Set

local notation "P" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1
local notation "Δ" => standardCoordinateTriangle

/-- The orientation of a local occurrence relative to the chosen
physical parametrization. Interior rank zero is the reference. -/
@[expose] public def nativeCoreReverse (J : SimplicialComplex ℝ P)
    (boundary : MeshFrontierEdge J → Bool) :
    ((MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J) → Bool
  | .inl (_,i) => decide (i = 1)
  | .inr e => boundary e

/-- The canonical affine path of each native edge. Frontier edges use
the prescribed direction of the physical chord. -/
@[expose] public noncomputable def nativeCoreMarkedPath (J : SimplicialComplex ℝ P)
    (side : PlanarMeshFace J × Fin 3 ≃ (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J)
    (a b : MeshFrontierEdge J → P) :
    (MeshInteriorEdge J ⊕ MeshFrontierEdge J) → ℝ → P
  | .inl e => planarMeshSidePath J (side.symm (.inl (e,0)))
  | .inr e => lineMap (a e) (b e)

/-- Exact ordered nodes of every physical core edge and the orientation
of every positive face-side occurrence. -/
public structure NativeCoreMarkedSubdivision (J : SimplicialComplex ℝ P)
    (side : PlanarMeshFace J × Fin 3 ≃ (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J)
    (a b : MeshFrontierEdge J → P) (marks : Set P) where
  count : MeshInteriorEdge J ⊕ MeshFrontierEdge J → ℕ
  pos : ∀ e, 0 < count e
  p : ∀ e, Fin (count e+1) → ℝ
  ordered : ∀ e, StrictMono (p e)
  first : ∀ e, p e 0 = 0
  last : ∀ e, p e (Fin.last (count e)) = 1
  nodes : ∀ e, range (p e) = insert 0 (insert 1 {t ∈ I | nativeCoreMarkedPath J side a b e t ∈ marks})
  reverseBoundary : MeshFrontierEdge J → Bool
  side_read : ∀ (q : PlanarMeshFace J × Fin 3) (t : ℝ),
    planarMeshSidePath J q t = nativeCoreMarkedPath J side a b (meshCoreSideEdge J (side q))
      (if nativeCoreReverse J reverseBoundary (side q) then 1-t else t)

private theorem nativeSide_injective (J : SimplicialComplex ℝ P) (q : PlanarMeshFace J × Fin 3) :
    Injective (planarMeshSidePath J q) := by
  let v := fun i ↦ (planarMeshPositiveVertices J q.1 i).val
  have hV : Injective v := Subtype.val_injective.comp (planarMeshPositiveVertices J q.1).injective
  have hNe : v q.2 ≠ v (finRotate 3 q.2) := hV.ne ((show ∀ i : Fin 3, i ≠ finRotate 3 i by decide) q.2)
  have h : planarMeshSidePath J q = lineMap (v q.2) (v (finRotate 3 q.2)) :=
    funext (planarMeshTriangle_coordinateTriangleEdge v q.2)
  rw [h]
  exact lineMap_injective ℝ hNe

/-- Order the pullback of the same physical finite set exactly once per
native edge. This work is compatible with the side equivalence of a
chosen finite pure core and already uses its literal affine paths. -/
public theorem exists_nativeCoreMarkedSubdivision (J : SimplicialComplex ℝ P)
    (side : PlanarMeshFace J × Fin 3 ≃ (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J)
    (hI : ∀ i j, planarMeshSideEndpoints J (side.symm (.inl (i,j))) = i.val)
    (a b : MeshFrontierEdge J → P)
    (hB : ∀ e, planarMeshSideEndpoints J (side.symm (.inr e)) = {a e,b e})
    {marks : Set P} (hFinite : marks.Finite) :
    Nonempty (NativeCoreMarkedSubdivision J side a b marks) := by
  let γ := nativeCoreMarkedPath J side a b
  have hNe (e : MeshFrontierEdge J) : a e ≠ b e := by
    intro he
    have h := (planarMeshSideEndpoints_mem_faces_card_two J (side.symm (.inr e))).2
    rw [hB e,he] at h
    simp at h
  have hInj (e : MeshInteriorEdge J ⊕ MeshFrontierEdge J) : Injective (γ e) := by
    rcases e with i | e
    · exact nativeSide_injective J _
    · exact lineMap_injective ℝ (hNe e)
  choose n p hn hp h₀ h₁ hNodes using fun e ↦
    exists_unitInterval_subdivision_nodes
      (hFinite.of_injOn (f := γ e) (s := {t ∈ I | γ e t ∈ marks}) (fun _ ht ↦ ht.2) (hInj e).injOn)
      (show {t ∈ I | γ e t ∈ marks} ⊆ I from inter_subset_left)
  have hBoundary (e : MeshFrontierEdge J) : ∃ reverse : Bool, ∀ t : ℝ,
      planarMeshSidePath J (side.symm (.inr e)) t = γ (.inr e) (if reverse then 1-t else t) := by
    rcases planarMeshSidePath_or_eq_reverse_of_endpoints J _ (hB e) with h | h
    · exact ⟨false,fun t ↦ h t⟩
    · exact ⟨true,fun t ↦ h t⟩
  choose rev hRev using hBoundary
  refine ⟨⟨n,hn,p,hp,h₀,h₁,hNodes,rev,?_⟩⟩
  intro q t
  have hq : q = side.symm (side q) := (side.symm_apply_apply q).symm
  conv_lhs => rw [hq]
  rcases side q with ⟨i,j⟩ | e
  · fin_cases j
    · rfl
    · have h := planarMeshCoreSidePairing_paths_reverse J side hI i (1-t)
      rw [show 1-(1-t) = t by ring] at h
      exact h.symm
  · exact hRev e t

namespace NativeCoreMarkedSubdivision

variable {J : SimplicialComplex ℝ P}
  {side : PlanarMeshFace J × Fin 3 ≃ (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J}
  {a b : MeshFrontierEdge J → P} {marks : Set P}
  (B : NativeCoreMarkedSubdivision J side a b marks)

/-- The local parameter nodes of an actual mesh triangle have exactly the
common count of the native edge, with rank reversed as needed. -/
@[expose] public noncomputable def localNode (s : PlanarMeshFace J × Fin 3)
    (j : Fin (B.count (meshCoreSideEdge J (side s))+1)) : ℝ :=
  if nativeCoreReverse J B.reverseBoundary (side s) then
    1-B.p (meshCoreSideEdge J (side s)) j.rev
  else B.p (meshCoreSideEdge J (side s)) j

public theorem localNode_ordered (s : PlanarMeshFace J × Fin 3) :
    StrictMono (B.localNode s) := by
  intro i j hij
  unfold localNode
  split
  · exact sub_lt_sub_left (B.ordered _ (Fin.rev_lt_rev.mpr hij)) 1
  · exact B.ordered _ hij

public theorem localNode_endpoints (s : PlanarMeshFace J × Fin 3) :
    B.localNode s 0 = 0 ∧ B.localNode s (Fin.last (B.count (meshCoreSideEdge J (side s)))) = 1 := by
  unfold localNode
  cases nativeCoreReverse J B.reverseBoundary (side s) <;>
    simp [Fin.rev_zero,Fin.rev_last,B.first,B.last]

/-- Each local child reads back the same actual affine child of the
canonical edge. The equality includes both endpoints and every parameter. -/
public theorem local_child_readout (s : PlanarMeshFace J × Fin 3)
    (j : Fin (B.count (meshCoreSideEdge J (side s)))) (t : ℝ) :
    let e := meshCoreSideEdge J (side s)
    let rev := nativeCoreReverse J B.reverseBoundary (side s)
    let k := if rev then j.rev else j
    planarMeshSidePath J s (lineMap (B.localNode s j.castSucc) (B.localNode s j.succ) t) =
      nativeCoreMarkedPath J side a b e (lineMap (B.p e k.castSucc) (B.p e k.succ)
        (if rev then 1-t else t)) := by
  intro e rev k
  rw [B.side_read]
  change nativeCoreMarkedPath J side a b e
      (if rev then 1 - lineMap (B.localNode s j.castSucc) (B.localNode s j.succ) t
        else lineMap (B.localNode s j.castSucc) (B.localNode s j.succ) t) = _
  congr 1
  cases h : rev
  · simp [localNode,show nativeCoreReverse J B.reverseBoundary (side s) = rev from rfl,h,k,e]
  · simp only [localNode,show nativeCoreReverse J B.reverseBoundary (side s) = rev from rfl,
      h,e,k,ite_true,Fin.rev_castSucc,Fin.rev_succ,lineMap_apply_ring']
    ring

/-- Every chosen native simplex is filled by its actual center fan using
the common physical subdivisions on its three sides. Positive child
orientation and the spoke reversal are preserved, and every outer
child agrees pointwise with the chosen canonical edge path. -/
public theorem nativeFace_fan (s : PlanarMeshFace J)
    (w : P) (hx : 0 < w.1) (hy : 0 < w.2) (hxy : w.1+w.2 < 1) :
    let edge (i : Fin 3) := meshCoreSideEdge J (side (s,i))
    let m (i : Fin 3) := B.count (edge i)
    let IChild := Σ i : Fin 3, Fin (m i)
    let V (i : Fin 3) := (planarMeshPositiveVertices J s i).val
    let Q := planarMeshTriangle V
    let c := Q w
    let u (j : IChild) := Q (coordinateTriangleEdge j.1 (B.localNode (s,j.1) j.2.castSucc))
    let v (j : IChild) := Q (coordinateTriangleEdge j.1 (B.localNode (s,j.1) j.2.succ))
    let next := refinedChordSuccessor (finRotate 3) m (fun i ↦ B.pos (edge i))
    let A (j : IChild) := planarMeshTriangle ![c,u j,v j]
    (⋃ j, A j '' Δ) = convexHull ℝ (s.val : Set P) ∧
    (∀ j z, 0 < (Module.Basis.finTwoProd ℝ).det
      ![fderiv ℝ (A j) z (1,0),fderiv ℝ (A j) z (0,1)]) ∧
    (∀ j t, A j (coordinateTriangleEdge 2 t) = A (next j) (coordinateTriangleEdge 0 (1-t))) ∧
    ∀ (j : IChild) (t : ℝ),
      let r := nativeCoreReverse J B.reverseBoundary (side (s,j.1))
      let k := if r then j.2.rev else j.2
      A j (coordinateTriangleEdge 1 t) = nativeCoreMarkedPath J side a b (edge j.1)
        (lineMap (B.p (edge j.1) k.castSucc) (B.p (edge j.1) k.succ) (if r then 1-t else t)) := by
  intro edge m IChild V Q c u v next A
  obtain ⟨hCover,hPos,hOuter,hInner,_⟩ := planarTriangle_centerFan V
    (planarMeshPositiveVertices_cross_pos J s) w hx hy hxy m (fun i ↦ B.pos (edge i))
    (fun i ↦ B.localNode (s,i)) (fun i ↦ B.localNode_ordered (s,i))
    (fun i ↦ (B.localNode_endpoints (s,i)).1) (fun i ↦ (B.localNode_endpoints (s,i)).2)
  refine ⟨hCover.trans (planarMeshTriangle_image_eq_mesh_face J s.property.1
    (planarMeshPositiveVertices J s)),hPos,hInner,?_⟩
  intro j t
  exact (hOuter j t).trans (B.local_child_readout (s,j.1) j.2 t)

end NativeCoreMarkedSubdivision
end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.Ilmanen1995.NativeCoreMarkedSubdivision
public import LeanGeometry.Ilmanen1995.CoreFanCollarSidePairing
import Mathlib.Data.Fin.Rev

/-! # Reading the actual outer side of a selected core fan triangle -/

namespace LeanGeometry.Ilmanen1995.NativeCoreMarkedSubdivision

open AffineMap Geometry Set

local notation "Plane" => ℝ × ℝ

variable {J : SimplicialComplex ℝ Plane}
  {side : PlanarMeshFace J × Fin 3 ≃ (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J}
  {a b : MeshFrontierEdge J → Plane} {marks : Set Plane}
  (B : NativeCoreMarkedSubdivision J side a b marks)

/-- The actual native fan triangle in the common material chart. -/
@[expose] public noncomputable def markedFanTriangleMap (w : Plane)
    (j : coreFanFaceIndex J side B.count) : Plane → Plane :=
  let Q := planarMeshTriangle (fun i ↦ (planarMeshPositiveVertices J j.1 i).val)
  planarMeshTriangle ![Q w,
    Q (coordinateTriangleEdge j.2.1 (B.localNode (j.1,j.2.1) j.2.2.castSucc)),
    Q (coordinateTriangleEdge j.2.1 (B.localNode (j.1,j.2.1) j.2.2.succ))]

/-- The core-fan child chosen by an actual refined boundary edge. The
old positive side is read from its incidence label, with the child rank
reversed precisely when its orientation opposes the canonical chord. -/
@[expose] public def frontierFanChild (g : coreFanCollarChordIndex J B.count) :
    coreFanFaceIndex J side B.count :=
  let s := side.symm (.inr g.1)
  have h : B.count (.inr g.1) = B.count (meshCoreSideEdge J (side (s.1,s.2))) := by
    rw [Prod.mk.eta,show side s = .inr g.1 from side.apply_symm_apply _]
    rfl
  ⟨s.1,s.2,Fin.cast h (if B.reverseBoundary g.1 then g.2.rev else g.2)⟩

/-- The whole oriented outer side of the selected native triangle
reads the canonical affine child, with its exact reflection. -/
public theorem frontierFanChild_outerPath (w : Plane) (hx : 0 < w.1) (hy : 0 < w.2)
    (hxy : w.1+w.2 < 1) (g : coreFanCollarChordIndex J B.count) (t : ℝ) :
    B.markedFanTriangleMap w (B.frontierFanChild g) (coordinateTriangleEdge 1 t) =
      lineMap (a g.1) (b g.1)
        (lineMap (B.p (.inr g.1) g.2.castSucc) (B.p (.inr g.1) g.2.succ)
          (if B.reverseBoundary g.1 then 1-t else t)) := by
  let s := side.symm (.inr g.1)
  have hSide : side (s.1,s.2) = .inr g.1 := side.apply_symm_apply _
  let n := B.count (meshCoreSideEdge J (side (s.1,s.2)))
  let j : Fin n := Fin.cast (by dsimp [n]; rw [hSide]; rfl) (if B.reverseBoundary g.1 then g.2.rev else g.2)
  have hJ : B.frontierFanChild g = ⟨s.1,s.2,j⟩ := rfl
  rw [hJ]
  have h := (B.nativeFace_fan s.1 w hx hy hxy).2.2.2 ⟨s.2,j⟩ t
  change B.markedFanTriangleMap w ⟨s.1,s.2,j⟩ (coordinateTriangleEdge 1 t) = _ at h
  let old := meshCoreSideEdge J (side (s.1,s.2))
  have hOld : old = .inr g.1 := by dsimp [old]; rw [hSide]; rfl
  let idx : Fin (B.count old) := if B.reverseBoundary g.1 then j.rev else j
  have hIndex : Fin.cast (congrArg B.count hOld) idx = g.2 := by
    cases hR : B.reverseBoundary g.1 <;>
      simp [idx,j,hR,Fin.cast_rev,Fin.cast_cast]
  have transportNode {u v : MeshInteriorEdge J ⊕ MeshFrontierEdge J}
      (he : u = v) (l : Fin (B.count u+1)) :
      B.p u l = B.p v (Fin.cast (congrArg (fun e ↦ B.count e+1) he) l) := by
    subst v
    rfl
  have hLower : B.p old idx.castSucc = B.p (.inr g.1) g.2.castSucc :=
    (transportNode hOld idx.castSucc).trans
      (congrArg (B.p (.inr g.1)) (Fin.ext (by
        change idx.val = g.2.val
        exact congrArg (fun l : Fin (B.count (.inr g.1)) ↦ l.val) hIndex)))
  have hUpper : B.p old idx.succ = B.p (.inr g.1) g.2.succ :=
    (transportNode hOld idx.succ).trans
      (congrArg (B.p (.inr g.1)) (Fin.ext (by
        change idx.val+1 = g.2.val+1
        exact congrArg (fun l : Fin (B.count (.inr g.1)) ↦ l.val+1) hIndex)))
  simp only [hSide,nativeCoreReverse] at h
  change _ = nativeCoreMarkedPath J side a b (.inr g.1)
    (lineMap (B.p old idx.castSucc) (B.p old idx.succ)
      (if B.reverseBoundary g.1 then 1-t else t)) at h
  rw [hLower,hUpper] at h
  exact h

end LeanGeometry.Ilmanen1995.NativeCoreMarkedSubdivision

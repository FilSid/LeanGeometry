module

public import LeanGeometry.Ilmanen1995.NativeCoreFrontierFanPath

/-! # Opposite parameterizations on the actual interior core fan sides -/

namespace LeanGeometry.Ilmanen1995.NativeCoreMarkedSubdivision

open AffineMap Geometry Set

local notation "Plane" => ℝ × ℝ

variable {J : SimplicialComplex ℝ Plane}
  {side : PlanarMeshFace J × Fin 3 ≃ (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J}
  {a b : MeshFrontierEdge J → Plane} {marks : Set Plane}
  (B : NativeCoreMarkedSubdivision J side a b marks)

/-- A head spoke is the next child triangle's tail spoke, with the
whole parameter reversed, including when turning to a new parent side. -/
public theorem markedFanTriangleMap_spoke_reverse (w : Plane) (hx : 0 < w.1) (hy : 0 < w.2)
    (hxy : w.1+w.2 < 1) (j : coreFanFaceIndex J side B.count) (t : ℝ) :
    B.markedFanTriangleMap w j (coordinateTriangleEdge 2 t) =
      B.markedFanTriangleMap w (coreFanSpokeSuccessor J side B.count B.pos j)
        (coordinateTriangleEdge 0 (1-t)) :=
  (B.nativeFace_fan j.1 w hx hy hxy).2.2.1 j.2 t

private theorem markedFanTriangleMap_interiorSide_read
    (w : Plane) (hx : 0 < w.1) (hy : 0 < w.2) (hxy : w.1+w.2 < 1)
    (g : Σ e : MeshInteriorEdge J, Fin (B.count (.inl e))) (r : Fin 2) (t : ℝ) :
    let H := coreFanOuterSidesEquiv J side B.count B.reverseBoundary
    B.markedFanTriangleMap w (H.symm (.inl (g,r))) (coordinateTriangleEdge 1 t) =
      nativeCoreMarkedPath J side a b (.inl g.1)
        (lineMap (B.p (.inl g.1) g.2.castSucc) (B.p (.inl g.1) g.2.succ)
          (if r = 0 then t else 1-t)) := by
  intro H
  let s := side.symm (.inl (g.1,r))
  have hSide : side (s.1,s.2) = .inl (g.1,r) := side.apply_symm_apply _
  let e := meshCoreSideEdge J (side (s.1,s.2))
  have he : e = .inl g.1 := by dsimp [e]; rw [hSide]; rfl
  let j : Fin (B.count e) := Fin.cast (congrArg B.count he.symm) (if r = 0 then g.2 else g.2.rev)
  have finTransport {u v : (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J}
      (h : u = v) (i : Fin (B.count (meshCoreSideEdge J u))) :
      (h ▸ i : Fin (B.count (meshCoreSideEdge J v))) =
        Fin.cast (congrArg (B.count ∘ meshCoreSideEdge J) h) i := by
    subst v
    rfl
  have hJ : H.symm (.inl (g,r)) = ⟨s.1,s.2,j⟩ := by
    simp only [H,coreFanOuterSidesEquiv,Equiv.symm_trans_apply,Equiv.sumCongr,
      Sum.map_inl,Sum.elim_inl,Equiv.sumSigmaDistrib,Equiv.sigmaCongrRight,
      Equiv.sigmaCongrLeft,Equiv.coe_fn_symm_mk]
    rw [finTransport]
    fin_cases r <;> rfl
  rw [hJ]
  have h := (B.nativeFace_fan s.1 w hx hy hxy).2.2.2 ⟨s.2,j⟩ t
  let r' := nativeCoreReverse J B.reverseBoundary (side (s.1,s.2))
  let k := if r' then j.rev else j
  change B.markedFanTriangleMap w ⟨s.1,s.2,j⟩ (coordinateTriangleEdge 1 t) =
    nativeCoreMarkedPath J side a b e (lineMap (B.p e k.castSucc) (B.p e k.succ)
      (if r' then 1-t else t)) at h
  have hR : r' = decide (r = 1) := by dsimp [r']; rw [hSide]; rfl
  have hK : Fin.cast (congrArg B.count he) k = g.2 := by
    fin_cases r <;> simp [k,j,hR,Fin.cast_rev,Fin.cast_cast]
  have hT : (if r' then 1-t else t) = (if r = 0 then t else 1-t) := by
    fin_cases r <;> simp [hR]
  rw [h,hT]
  let P (l : MeshInteriorEdge J ⊕ MeshFrontierEdge J) (i : Fin (B.count l)) :=
    nativeCoreMarkedPath J side a b l (lineMap (B.p l i.castSucc) (B.p l i.succ)
      (if r = 0 then t else 1-t))
  change P e k = P (.inl g.1) g.2
  rw [← hK]
  exact Eq.recOn he (motive := fun e' h ↦
    P e k = P e' (Fin.cast (congrArg B.count h) k)) rfl

/-- The two actual mesh children on the same interior-edge label agree
at every reversed closed parameter. The orientations are those of
the positively ordered parent mesh triangles. -/
public theorem markedFanTriangleMap_interiorSide_reverse
    (w : Plane) (hx : 0 < w.1) (hy : 0 < w.2) (hxy : w.1+w.2 < 1)
    (g : Σ e : MeshInteriorEdge J, Fin (B.count (.inl e))) (t : ℝ) :
    let H := coreFanOuterSidesEquiv J side B.count B.reverseBoundary
    B.markedFanTriangleMap w (H.symm (.inl (g,0))) (coordinateTriangleEdge 1 t) =
      B.markedFanTriangleMap w (H.symm (.inl (g,1))) (coordinateTriangleEdge 1 (1-t)) := by
  intro H
  rw [B.markedFanTriangleMap_interiorSide_read w hx hy hxy g 0 t,
    B.markedFanTriangleMap_interiorSide_read w hx hy hxy g 1 (1-t)]
  simp

end LeanGeometry.Ilmanen1995.NativeCoreMarkedSubdivision

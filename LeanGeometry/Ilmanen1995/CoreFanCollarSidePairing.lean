module

public import LeanGeometry.Ilmanen1995.CoreFanCollarEuler
public import LeanGeometry.Ilmanen1995.RefinedCyclicSuccessor

/-! # Exact side labels for the refined core and its collar panels -/

namespace LeanGeometry.Ilmanen1995

open Function Geometry Set

local notation "Param" => ℝ × ℝ

/-- The two incident core faces use opposite ranks on a subdivided
interior edge. Boundary reversal aligns its one core face with the
physical polygon's chosen chord order. -/
@[expose] public def coreFanOuterSidesEquiv (J : SimplicialComplex ℝ Param)
    (side : PlanarMeshFace J × Fin 3 ≃
      (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J)
    (n : MeshInteriorEdge J ⊕ MeshFrontierEdge J → ℕ)
    (reverseBoundary : MeshFrontierEdge J → Bool) :
    coreFanFaceIndex J side n ≃
      ((Σ i : MeshInteriorEdge J, Fin (n (.inl i))) × Fin 2) ⊕ coreFanCollarChordIndex J n := by
  let β (s : (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J) :=
    Fin (n (meshCoreSideEdge J s))
  let step₁ : coreFanFaceIndex J side n ≃
      (Σ p : PlanarMeshFace J × Fin 3, β (side p)) :=
    ⟨fun ⟨i,s,j⟩ ↦ ⟨(i,s),j⟩,fun ⟨⟨i,s⟩,j⟩ ↦ ⟨i,s,j⟩,
      fun ⟨_,_,_⟩ ↦ rfl,fun ⟨⟨_,_⟩,_⟩ ↦ rfl⟩
  let order (s : (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J) : Equiv.Perm (β s) :=
    match s with
    | .inl (_,j) => if j = 0 then Equiv.refl _ else Fin.revPerm
    | .inr i => if reverseBoundary i then Fin.revPerm else Equiv.refl _
  let step₂ : (Σ p : MeshInteriorEdge J × Fin 2, β (.inl p)) ≃
      (Σ i : MeshInteriorEdge J, Fin (n (.inl i))) × Fin 2 :=
    ⟨fun ⟨⟨i,s⟩,j⟩ ↦ (⟨i,j⟩,s),fun ⟨⟨i,j⟩,s⟩ ↦ ⟨(i,s),j⟩,
      fun ⟨⟨_,_⟩,_⟩ ↦ rfl,fun ⟨⟨_,_⟩,_⟩ ↦ rfl⟩
  exact step₁.trans ((Equiv.sigmaCongrLeft side).trans
    ((Equiv.sigmaCongrRight order).trans
      ((Equiv.sumSigmaDistrib β).trans (Equiv.sumCongr step₂ (Equiv.refl _)))))

private abbrev FanCollarTriangles (F C : Type*) := F ⊕ (C × Bool)

private abbrev FanCollarInteriorEdges (IE F C : Type*) := (IE ⊕ C) ⊕ (F ⊕ (C × Bool))

private abbrev FanCollarSides (IE F C : Type*) := (FanCollarInteriorEdges IE F C × Fin 2) ⊕ C

private def fanCollarEncode {IE F C : Type*}
    (outer : F ≃ (IE × Fin 2) ⊕ C) (spokeNext : Equiv.Perm F) (panelNext : Equiv.Perm C) :
    FanCollarTriangles F C × Fin 3 → FanCollarSides IE F C
  | (.inl f,j) =>
      if j = 0 then .inl (.inr (.inl f),0)
      else if j = 1 then
        match outer f with
        | .inl (e,k) => .inl (.inl (.inl e),k)
        | .inr e => .inl (.inl (.inr e),0)
      else .inl (.inr (.inl (spokeNext f)),1)
  | (.inr (c,false),j) =>
      if j = 0 then .inl (.inl (.inr c),1)
      else if j = 1 then .inl (.inr (.inr (c,false)),0)
      else .inl (.inr (.inr (c,true)),0)
  | (.inr (c,true),j) =>
      if j = 0 then .inr c
      else if j = 1 then .inl (.inr (.inr (c,false)),1)
      else .inl (.inr (.inr (panelNext c,true)),1)

private def fanCollarDecode {IE F C : Type*}
    (outer : F ≃ (IE × Fin 2) ⊕ C) (spokeNext : Equiv.Perm F) (panelNext : Equiv.Perm C) :
    FanCollarSides IE F C → FanCollarTriangles F C × Fin 3
  | .inl (.inl (.inl e), k) => (.inl (outer.symm (.inl (e,k))),1)
  | .inl (.inl (.inr c), k) =>
      if k = 0 then (.inl (outer.symm (.inr c)),1) else (.inr (c,false),0)
  | .inl (.inr (.inl f), k) =>
      if k = 0 then (.inl f,0) else (.inl (spokeNext.symm f),2)
  | .inl (.inr (.inr (c,false)), k) =>
      if k = 0 then (.inr (c,false),1) else (.inr (c,true),1)
  | .inl (.inr (.inr (c,true)), k) =>
      if k = 0 then (.inr (c,false),2) else (.inr (panelNext.symm c,true),2)
  | .inr c => (.inr (c,true),0)

/-- Exact side labels for a center fan and two triangles per collar panel.
A child preserves its old side, and its head spoke uses the next child.
The strip's interior sides are the shared diagonal and the normal across
successive panels. The strip's top side is the remaining boundary edge. -/
public def fanCollarSideEquiv {IE F C : Type*}
    (outer : F ≃ (IE × Fin 2) ⊕ C) (spokeNext : Equiv.Perm F) (panelNext : Equiv.Perm C) :
    ((F ⊕ (C × Bool)) × Fin 3) ≃
      ((((IE ⊕ C) ⊕ (F ⊕ (C × Bool))) × Fin 2) ⊕ C) where
  toFun := fanCollarEncode outer spokeNext panelNext
  invFun := fanCollarDecode outer spokeNext panelNext
  left_inv := by
    rintro ⟨f | ⟨c,t⟩,j⟩
    · fin_cases j
      · simp [fanCollarEncode,fanCollarDecode]
      · dsimp [fanCollarEncode]
        cases he : outer f with
        | inl k =>
          rcases k with ⟨e,r⟩
          simp only [fanCollarDecode,← he,Equiv.symm_apply_apply]
        | inr k => simp [fanCollarDecode,← he]
      · simp [fanCollarEncode,fanCollarDecode]
    · cases t <;> fin_cases j <;> simp [fanCollarEncode,fanCollarDecode]
  right_inv := by
    rintro (⟨(e | c) | (f | ⟨d,t⟩),k⟩ | c)
    · simp [fanCollarEncode,fanCollarDecode]
    · fin_cases k <;> simp [fanCollarEncode,fanCollarDecode]
    · fin_cases k <;> simp [fanCollarEncode,fanCollarDecode]
    · cases t <;> fin_cases k <;> simp [fanCollarEncode,fanCollarDecode]
    · simp [fanCollarEncode,fanCollarDecode]

/-- The labels read back the three original sides of each fan or
panel triangle. Bool false denotes a diagonal among strip seams,
and Bool true denotes the normal at the start of its panel. -/
public theorem fanCollarSideEquiv_readouts {IE F C : Type*}
    (outer : F ≃ (IE × Fin 2) ⊕ C) (spokeNext : Equiv.Perm F) (panelNext : Equiv.Perm C) :
    let side := fanCollarSideEquiv outer spokeNext panelNext
    (∀ f, side (.inl f,0) = .inl (.inr (.inl f),0) ∧
      side (.inl f,1) = (match outer f with
      | .inl (e,k) => .inl (.inl (.inl e),k)
      | .inr c => .inl (.inl (.inr c),0)) ∧
      side (.inl f,2) = .inl (.inr (.inl (spokeNext f)),1)) ∧
    ∀ c, side (.inr (c,false),0) = .inl (.inl (.inr c),1) ∧
      side (.inr (c,false),1) = .inl (.inr (.inr (c,false)),0) ∧
      side (.inr (c,false),2) = .inl (.inr (.inr (c,true)),0) ∧
      side (.inr (c,true),0) = .inr c ∧
      side (.inr (c,true),1) = .inl (.inr (.inr (c,false)),1) ∧
      side (.inr (c,true),2) = .inl (.inr (.inr (panelNext c,true)),1) := by
  exact ⟨fun _ ↦ ⟨rfl,rfl,rfl⟩,fun _ ↦ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

/-- Within each original oriented triangle, the spoke successor follows its
three sides and all their children in order. It never moves to a different
original triangle. -/
@[expose] public def coreFanSpokeSuccessor (J : SimplicialComplex ℝ Param)
    (side : PlanarMeshFace J × Fin 3 ≃
      (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J)
    (n : MeshInteriorEdge J ⊕ MeshFrontierEdge J → ℕ) (hn : ∀ e, 0 < n e) :
    Equiv.Perm (coreFanFaceIndex J side n) :=
  Equiv.sigmaCongrRight fun f ↦ refinedChordSuccessor (finRotate 3)
    (fun j ↦ n (meshCoreSideEdge J (side (f,j)))) (fun j ↦ hn (meshCoreSideEdge J (side (f,j))))

/-- The side incidence uses the same actual index types as the Euler count.
Shared refined edges retain one label each. Spokes and normal seams are
matched by the supplied cyclic orders of the actual children and panels. -/
@[expose] public def coreFanCollarSideEquiv (J : SimplicialComplex ℝ Param)
    (side : PlanarMeshFace J × Fin 3 ≃
      (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J)
    (n : MeshInteriorEdge J ⊕ MeshFrontierEdge J → ℕ)
    (reverseBoundary : MeshFrontierEdge J → Bool)
    (spokeNext : Equiv.Perm (coreFanFaceIndex J side n))
    (panelNext : Equiv.Perm (coreFanCollarChordIndex J n)) :
    let F := coreFanFaceIndex J side n
    let C := coreFanCollarChordIndex J n
    let EI := (Σ e : MeshInteriorEdge J ⊕ MeshFrontierEdge J, Fin (n e)) ⊕ (F ⊕ (C × Bool))
    ((F ⊕ (C × Bool)) × Fin 3) ≃ ((EI × Fin 2) ⊕ C) :=
  (fanCollarSideEquiv (coreFanOuterSidesEquiv J side n reverseBoundary) spokeNext panelNext).trans
    (Equiv.sumCongr (Equiv.prodCongr
      (Equiv.sumCongr (Equiv.sumSigmaDistrib (fun e ↦ Fin (n e))).symm (Equiv.refl _))
        (Equiv.refl _)) (Equiv.refl _))

end LeanGeometry.Ilmanen1995

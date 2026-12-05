module

public import LeanGeometry.Ilmanen1995.RegularBallGlobalSideIncidence
import all LeanGeometry.Ilmanen1995.RegularBallGlobalSideIncidence
import LeanGeometry.Ilmanen1995.NativeCoreInteriorFanPaths
import LeanGeometry.Ilmanen1995.NativeCoreFrontierFanLabel

/-! # The actual finite local side table preserves the whole material paths -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData.IndexedMaterialTriangles

open Function Geometry Set Topology
open scoped unitInterval

variable {M A : Type*} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M]
  {U : Set M} {F : MaterialFaceSlitFamily U} {k : ℕ} {path : A → I → M}
  {d : RegularBallSharedChordData F k path} {f : ConnectedComponents ↥U}
  (τ : d.IndexedMaterialTriangles f)

local notation "Δ" => standardCoordinateTriangle

/-- The parameterized actual material side of an indexed triangle. -/
@[expose] public def materialSide (c : (τ.Core ⊕ (d.Panel f × Fin 2)) × Fin 3) (t : I) : M :=
  (τ.lift c.1 (closedCoordinateTriangleSide c.2 t)).project.val

set_option maxHeartbeats 1200000 in
omit [T2Space M] [LocallyConnectedSpace M] in
/-- Every pair in the native local side table reads the same closed
material path. Spokes, old mesh edges, and strip seams have literal
reverse traversal, and the core–strip seam has its recorded reflection. -/
public theorem localSideEquiv_pair_materialSide (e : τ.localInnerSides) :
    let s := τ.localSideEquiv d τ.chordIndex
    ∃ rev : Bool, ∀ t : I, τ.materialSide (s.symm (.inl (e,0))) t =
      τ.materialSide (s.symm (.inl (e,1))) (shoreParameter rev t) := by
  intro s
  let J := τ.coreMesh
  let B := τ.subdivision
  let H := coreFanOuterSidesEquiv J τ.coreSides B.count B.reverseBoundary
  let o := d.nativeCoreFanOuterSideEquiv f J τ.coreSides B τ.chordIndex
  let nxt := coreFanSpokeSuccessor J τ.coreSides B.count B.pos
  let w : ℝ × ℝ := (1/3,1/3)
  have hx : 0 < w.1 := by norm_num [w]
  have hy : 0 < w.2 := by norm_num [w]
  have hxy : w.1+w.2 < 1 := by norm_num [w]
  have inv c e (h : s c = e) : s.symm e = c := by rw [← h,s.symm_apply_apply]
  have houtI e (i : Fin 2) : o (H.symm (.inl (e,i))) = .inl (e,i) := by
    unfold o nativeCoreFanOuterSideEquiv
    simp only [Equiv.trans_apply]
    change (Equiv.sumCongr (Equiv.refl _) τ.chordIndex.symm) (H (H.symm (.inl (e,i)))) = _
    rw [H.apply_symm_apply]
    rfl
  have houtB p : o (B.frontierFanChild (τ.chordIndex p)) = .inr p := by
    rw [B.frontierFanChild_eq_coreFanOuterSidesEquiv_symm]
    unfold o nativeCoreFanOuterSideEquiv
    simp only [Equiv.trans_apply]
    change (Equiv.sumCongr (Equiv.refl _) τ.chordIndex.symm)
      (H (H.symm (.inr (τ.chordIndex p)))) = _
    rw [H.apply_symm_apply]
    exact congrArg Sum.inr (τ.chordIndex.symm_apply_apply p)
  have hCore j i t :
      w = (1/3,1/3) ∧ τ.chart (.inl (τ.coreLabel.symm j)) (closedCoordinateTriangleSide i t).val =
        B.markedFanTriangleMap w j (coordinateTriangleEdge i t.val) := by
    refine ⟨rfl,?_⟩
    rw [τ.coreFanReadout _ _ (closedCoordinateTriangleSide i t).property,
      τ.coreLabel.apply_symm_apply]
    rfl
  have readCore j i t := (hCore j i t).2
  have hMat (c c') (t t' : I)
      (h : τ.chart c.1 (closedCoordinateTriangleSide c.2 t).val =
        τ.chart c'.1 (closedCoordinateTriangleSide c'.2 t').val) :
      τ.materialSide c t = τ.materialSide c' t' := by
    rw [τ.readout,τ.readout] at h
    let a := F.chart f
    have hOn (i) (z : Δ) : (τ.lift i z).project.val ∈ a.source := by
      apply F.closure_source f
      exact closure_mono (show F.finalFace f ⊆ _ from sdiff_subset) (τ.lift i z).project.property
    exact a.injOn (hOn _ _) (hOn _ _) (Complex.equivRealProdCLM.injective h)
  have readOut := fanCollarSideEquiv_readouts o nxt (d.panelNext f)
  have hLocCore (j) (l) :
      s (.inl (τ.coreLabel.symm j),l) = fanCollarSideEquiv o nxt (d.panelNext f) (.inl j,l) := by
    unfold s localSideEquiv
    change fanCollarSideEquiv o nxt (d.panelNext f) (.inl (τ.coreLabel (τ.coreLabel.symm j)),l) = _
    rw [τ.coreLabel.apply_symm_apply]
  have hLocPanel₀ (p) (j) :
      s (.inr (p,0),j) = fanCollarSideEquiv o nxt (d.panelNext f) (.inr (p,false),j) := by
    unfold s localSideEquiv
    rfl
  have hLocPanel₁ (p) (j) :
      s (.inr (p,1),j) = fanCollarSideEquiv o nxt (d.panelNext f) (.inr (p,true),j) := by
    unfold s localSideEquiv
    rfl
  rcases e with (e | p) | (j | ⟨p, u⟩)
  · have h₀ : s (.inl (τ.coreLabel.symm (H.symm (.inl (e,0)))),1) =
        .inl (.inl (.inl e),0) := by
      rw [hLocCore,(readOut.1 _).2.1,houtI]
    have h₁ : s (.inl (τ.coreLabel.symm (H.symm (.inl (e,1)))),1) =
        .inl (.inl (.inl e),1) := by
      rw [hLocCore,(readOut.1 _).2.1,houtI]
    refine ⟨true,fun t ↦ ?_⟩
    rw [inv _ _ h₀,inv _ _ h₁]
    apply hMat
    rw [readCore,readCore]
    exact B.markedFanTriangleMap_interiorSide_reverse w hx hy hxy e t.val
  · let j := B.frontierFanChild (τ.chordIndex p)
    have h₀ : s (.inl (τ.coreLabel.symm j),1) = .inl (.inl (.inr p),0) := by
      rw [hLocCore,(readOut.1 _).2.1,houtB]
    have h₁ : s (.inr (p,0),0) = .inl (.inl (.inr p),1) :=
      (hLocPanel₀ p 0).trans ((readOut.2 p).1)
    let a := B.reverseBoundary (τ.chordIndex p).1
    let b := τ.chordReverse p
    let rev := xor a b
    have hq (t : I) : shoreParameter a (shoreParameter b (shoreParameter rev t)) = t := by
      rcases ha : a with _ | _ <;> rcases hb : b with _ | _ <;>
        simp [rev,ha,hb,shoreParameter]
    refine ⟨rev,fun t ↦ ?_⟩
    rw [inv _ _ h₀,inv _ _ h₁]
    have h := τ.sharedChord p (shoreParameter rev t)
    change τ.lift (.inr (p,0)) (closedCoordinateTriangleSide 0 (shoreParameter rev t)) =
      τ.lift (.inl (τ.coreLabel.symm j)) (closedCoordinateTriangleSide 1
        (shoreParameter a (shoreParameter b (shoreParameter rev t)))) at h
    rw [hq] at h
    exact congrArg (fun x : MaterialCutOpen (F.finalFace f) ↦ x.project.val) h.symm
  · let prev := nxt.symm j
    have h₀ : s (.inl (τ.coreLabel.symm j),0) = .inl (.inr (.inl j),0) :=
      (hLocCore j 0).trans ((readOut.1 j).1)
    have h₁ : s (.inl (τ.coreLabel.symm prev),2) = .inl (.inr (.inl j),1) := by
      rw [hLocCore,(readOut.1 _).2.2,nxt.apply_symm_apply]
    refine ⟨true,fun t ↦ ?_⟩
    rw [inv _ _ h₀,inv _ _ h₁]
    apply hMat
    rw [readCore,readCore]
    have h := B.markedFanTriangleMap_spoke_reverse w hx hy hxy prev (1-t.val)
    rw [show nxt prev = j from nxt.apply_symm_apply j,sub_sub_cancel] at h
    exact h.symm
  · cases u
    · have h₀ : s (.inr (p,0),1) = .inl (.inr (.inr (p,false)),0) :=
        (hLocPanel₀ p 1).trans ((readOut.2 p).2.1)
      have h₁ : s (.inr (p,1),1) = .inl (.inr (.inr (p,false)),1) :=
        (hLocPanel₁ p 1).trans ((readOut.2 p).2.2.2.2.1)
      refine ⟨true,fun t ↦ ?_⟩
      rw [inv _ _ h₀,inv _ _ h₁]
      exact congrArg (fun x : MaterialCutOpen (F.finalFace f) ↦ x.project.val) (τ.diagonal p t)
    · let prev := (d.panelNext f).symm p
      have h₀ : s (.inr (p,0),2) = .inl (.inr (.inr (p,true)),0) :=
        (hLocPanel₀ p 2).trans ((readOut.2 p).2.2.1)
      have h₁ : s (.inr (prev,1),2) = .inl (.inr (.inr (p,true)),1) := by
        rw [hLocPanel₁,(readOut.2 prev).2.2.2.2.2,(d.panelNext f).apply_symm_apply]
      refine ⟨true,fun t ↦ ?_⟩
      rw [inv _ _ h₀,inv _ _ h₁]
      have h := τ.radial prev (unitInterval.symm t)
      rw [(d.panelNext f).apply_symm_apply,unitInterval.symm_symm] at h
      exact congrArg (fun x : MaterialCutOpen (F.finalFace f) ↦ x.project.val) h.symm

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData.IndexedMaterialTriangles

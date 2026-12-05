module

public import LeanGeometry.Ilmanen1995.RegularBallActualLocalSidePaths
import all LeanGeometry.Ilmanen1995.RegularBallGlobalSideIncidence

/-! # Actual material paths on the two sides of every global edge -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open scoped unitInterval

variable {M A Inner Sphere : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : A → I → M} (d : RegularBallSharedChordData F k path)

set_option maxHeartbeats 950000 in
/-- Every interior label of the native global mesh has two actual
triangle sides parametrizing the same closed material curve. The
traversal is literal or reflected, according to the local chart and
the two selected physical bank directions. -/
public theorem nativeMaterialTriangleSideEquiv_pair
    (τ : ∀ f, d.IndexedMaterialTriangles f)
    (inner : Inner → A) (sphere : Sphere → A)
    (bank : (Σ f, Fin (d.length f)) ≃ (Inner × Bool) ⊕ Sphere)
    (hEdge : ∀ v, Sum.elim (inner ∘ Prod.fst) sphere (bank v) = (d.dart v.1 v.2).1) :
    let EI := (Σ f, (τ f).localInnerSides) ⊕ (Σ e : Inner, d.physicalPanelRanks (inner e))
    let localSide f := (τ f).localSideEquiv d (τ f).chordIndex
    let sides := d.nativeMaterialTriangleSideEquiv localSide inner sphere bank hEdge
    let read (a : (Σ f, (τ f).Core ⊕ (d.Panel f × Fin 2)) × Fin 3) (t : I) :=
      ((τ a.1.1).lift a.1.2 (closedCoordinateTriangleSide a.2 t)).project.val
    ∀ e : EI, ∃ rev : Bool, ∀ t : I,
      read (sides.symm (.inl (e,0))) t = read (sides.symm (.inl (e,1))) (shoreParameter rev t) := by
  intro EI localSide sides read e
  let physical := d.physicalPanelBankEquiv inner sphere bank hEdge
  cases e with
  | inl a =>
    obtain ⟨f,e⟩ := a
    let c (b : Fin 2) := (localSide f).symm (.inl (e,b))
    have hInv (b : Fin 2) : sides.symm (.inl (.inl ⟨f,e⟩,b)) = (⟨f,(c b).1⟩,(c b).2) := by
      apply sides.injective
      rw [sides.apply_symm_apply]
      have h := surfaceTriangleSideEquiv_apply localSide physical f (c b).1 (c b).2
      rw [show localSide f ((c b).1,(c b).2) = .inl (e,b) from (localSide f).apply_symm_apply _] at h
      change Sum.inl (Sum.inl ⟨f,e⟩,b) =
        surfaceTriangleSideEquiv localSide physical (⟨f,(c b).1⟩,(c b).2)
      rw [h]
    obtain ⟨rev,hRev⟩ := (τ f).localSideEquiv_pair_materialSide e
    refine ⟨rev,fun t ↦ ?_⟩
    rw [hInv,hInv]
    exact hRev t
  | inr e =>
    let p (b : Fin 2) := physical.symm (.inl (e,b))
    let r (b : Fin 2) := !d.shoreReversed ⟨(p b).1,(p b).2.1,(p b).2.2.1⟩
    let c (b : Fin 2) : (Σ f, (τ f).Core ⊕ (d.Panel f × Fin 2)) × Fin 3 :=
      (⟨(p b).1,.inr ((p b).2,1)⟩,0)
    have hInv (b : Fin 2) : sides.symm (.inl (.inr e,b)) = c b := by
      apply sides.injective
      rw [sides.apply_symm_apply]
      have h := surfaceTriangleSideEquiv_apply localSide physical (p b).1 (.inr ((p b).2,1)) 0
      rw [(τ (p b).1).localSideEquiv_outer d (τ (p b).1).chordIndex] at h
      dsimp only at h
      have hp : physical ⟨(p b).1,(p b).2⟩ = .inl (e,b) := physical.apply_symm_apply _
      rw [hp] at h
      change Sum.inl (Sum.inr e,b) = surfaceTriangleSideEquiv localSide physical (c b)
      rw [h]
    have hRead (b : Fin 2) (t : I) :
        read (c b) t = d.physicalPanelEdgePath ⟨inner e.1,e.2⟩ (shoreParameter (r b) t) := by
      change ((τ (p b).1).lift (.inr ((p b).2,1))
        (closedCoordinateTriangleSide 0 t)).project.val = _
      rw [(τ (p b).1).outer]
      let u := p b
      have h := d.panelOuterPath_eq_physicalPanelBankEquiv inner sphere bank hEdge u.1 u.2
        (unitInterval.symm t)
      change d.outerChild ⟨u.1,u.2.1,u.2.2.1⟩ u.2.2.2 (unitInterval.symm t) =
        d.physicalPanelEdgePath (d.physicalPanelEdgeReadout inner sphere (physical (p b)))
          (shoreParameter (d.shoreReversed ⟨u.1,u.2.1,u.2.2.1⟩) (unitInterval.symm t)) at h
      rw [physical.apply_symm_apply] at h
      have hTime : shoreParameter (d.shoreReversed ⟨u.1,u.2.1,u.2.2.1⟩) (unitInterval.symm t) =
          shoreParameter (r b) t := by
        dsimp only [r,u]
        cases d.shoreReversed ⟨(p b).1,(p b).2.1,(p b).2.2.1⟩ <;> simp [shoreParameter]
      rw [hTime] at h
      exact h
    refine ⟨xor (r 0) (r 1),fun t ↦ ?_⟩
    rw [hInv,hInv,hRead,hRead]
    have hTime : shoreParameter (r 1) (shoreParameter (xor (r 0) (r 1)) t) = shoreParameter (r 0) t := by
      cases r 0 <;> cases r 1 <;> simp [shoreParameter]
    rw [hTime]

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData

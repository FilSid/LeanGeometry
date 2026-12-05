module

public import LeanGeometry.Ilmanen1995.RegularBallCommonPanelCover
public import LeanGeometry.Ilmanen1995.MaterialOriginalEdgeSubdivisionSides

/-! # Physically indexed outer collar sides -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open scoped unitInterval

variable {M E Interior Boundary : Type*} [TopologicalSpace M] {U : Set M}
  {F : MaterialFaceSlitFamily U} {k : ℕ} {path : E → I → M}
  (d : RegularBallSharedChordData F k path)

local notation "Visit" => (Σ f, Fin (d.length f))
local notation "Chord" => (Σ f, Fin (d.length f) × Fin k)

private def baseEdge (inner : Interior → E) (sphere : Boundary → E) :
    (Interior × Bool) ⊕ Boundary → E :=
  Sum.elim (inner ∘ Prod.fst) sphere

private def physicalIntervalOrder (b : Bool) : Equiv.Perm (Fin k) where
  toFun := fun j ↦ if b then j.rev else j
  invFun := fun j ↦ if b then j.rev else j
  left_inv := by intro j; cases b <;> simp
  right_inv := by intro j; cases b <;> simp

/-- Labels of outer edges of the material collar panels. The two ordered
subdivision indices remember the original subdivision and then the shared
refinement of that physical interval. -/
public abbrev physicalPanelRanks (e : E) :=
  Σ i : Fin k, Fin (d.nodes.count (e,i))

/-- The rank of a local panel child in the common physical subdivision. -/
@[expose] public def physicalPanelRank (v : Chord)
    (j : Fin (d.nodes.count (d.physicalKey v))) : d.physicalPanelRanks (d.dart v.1 v.2.1).1 :=
  ⟨(d.physicalKey v).2,materialSubdivisionCellIndex (d.shoreReversed v) j⟩

private def labelPhysicalPanelRanks
    (inner : Interior → E) (sphere : Boundary → E) :
    (Σ b : (Interior × Bool) ⊕ Boundary, d.physicalPanelRanks (baseEdge inner sphere b)) ≃
      ((Σ e : Interior, d.physicalPanelRanks (inner e)) × Fin 2) ⊕
        (Σ e : Boundary, d.physicalPanelRanks (sphere e)) := by
  let unpair :
      (Σ b : Interior × Bool, d.physicalPanelRanks (inner b.1)) ≃
        (Σ e : Interior, d.physicalPanelRanks (inner e)) × Fin 2 :=
    ⟨fun ⟨⟨e,b⟩,i⟩ ↦ (⟨e,i⟩,finTwoEquiv.symm b),
      fun ⟨⟨e,i⟩,b⟩ ↦ ⟨(e,finTwoEquiv b),i⟩,
      fun ⟨⟨_,_⟩,_⟩ ↦ by simp,fun ⟨⟨_,_⟩,_⟩ ↦ by simp⟩
  exact (Equiv.sumSigmaDistrib (fun b ↦ d.physicalPanelRanks (baseEdge inner sphere b))).trans
    (Equiv.sumCongr unpair (Equiv.refl _))

/-- Match the actual locally ordered outer panels with the physical
interior and sphere child edges. The unrefined table lists the actual
incident banks. Refinement uses the same rank on both banks after
correcting each local traversal to the physical direction. -/
public def physicalPanelSideEquiv
    (inner : Interior → E) (sphere : Boundary → E)
    (bank : Visit ≃ (Interior × Bool) ⊕ Boundary)
    (hEdge : ∀ v, Sum.elim (inner ∘ Prod.fst) sphere (bank v) = (d.dart v.1 v.2).1) :
    (Σ v : Chord, Fin (d.nodes.count (d.physicalKey v))) ≃
      ((Σ e : Interior, d.physicalPanelRanks (inner e)) × Fin 2) ⊕
        (Σ e : Boundary, d.physicalPanelRanks (sphere e)) := by
  let visitOrder (v : Visit) :
      (Σ i : Fin k, Fin (d.nodes.count (d.physicalKey ⟨v.1,v.2,i⟩))) ≃
        d.physicalPanelRanks (d.dart v.1 v.2).1 :=
    (Equiv.sigmaCongrRight (fun _ ↦ materialSubdivisionCellIndex (d.dart v.1 v.2).2)).trans
      (Equiv.sigmaCongrLeft
        (β := fun i : Fin k ↦ Fin (d.nodes.count ((d.dart v.1 v.2).1,i)))
        (physicalIntervalOrder (d.dart v.1 v.2).2))
  let regroup : (Σ v : Chord, Fin (d.nodes.count (d.physicalKey v))) ≃
      Σ v : Visit, Σ i : Fin k, Fin (d.nodes.count (d.physicalKey ⟨v.1,v.2,i⟩)) :=
    ⟨fun ⟨⟨f,i,m⟩,j⟩ ↦ ⟨⟨f,i⟩,m,j⟩,fun ⟨⟨f,i⟩,m,j⟩ ↦ ⟨⟨f,i,m⟩,j⟩,
      fun ⟨⟨_,_,_⟩,_⟩ ↦ rfl,fun ⟨⟨_,_⟩,_,_⟩ ↦ rfl⟩
  let ordered : (Σ v : Chord, Fin (d.nodes.count (d.physicalKey v))) ≃
      Σ v : Visit, d.physicalPanelRanks (d.dart v.1 v.2).1 :=
    regroup.trans (Equiv.sigmaCongrRight visitOrder)
  let lifted : (Σ v : Visit, d.physicalPanelRanks (d.dart v.1 v.2).1) ≃
      Σ b : (Interior × Bool) ⊕ Boundary, d.physicalPanelRanks (baseEdge inner sphere b) :=
    Equiv.sigmaCongr bank (fun v ↦ Equiv.cast (congrArg d.physicalPanelRanks (hEdge v).symm))
  exact ordered.trans (lifted.trans (d.labelPhysicalPanelRanks inner sphere))

/-- Decode a final physical label to its material edge and common rank. -/
@[expose] public def physicalPanelEdgeReadout (inner : Interior → E) (sphere : Boundary → E) :
    (((Σ e : Interior, d.physicalPanelRanks (inner e)) × Fin 2) ⊕
        (Σ e : Boundary, d.physicalPanelRanks (sphere e))) → (Σ e : E, d.physicalPanelRanks e)
  | .inl (⟨e,i⟩,_) => ⟨inner e,i⟩
  | .inr ⟨e,i⟩ => ⟨sphere e,i⟩

/-- The side equivalence reads the actual physical edge and both of its
canonical indices. This equality does not depend on which bank number
was assigned, nor on the orientation of a material chart. -/
public theorem physicalPanelSideEquiv_readout
    (inner : Interior → E) (sphere : Boundary → E)
    (bank : Visit ≃ (Interior × Bool) ⊕ Boundary)
    (hEdge : ∀ v, Sum.elim (inner ∘ Prod.fst) sphere (bank v) = (d.dart v.1 v.2).1)
    (v : Chord) (j : Fin (d.nodes.count (d.physicalKey v))) :
    d.physicalPanelEdgeReadout inner sphere (d.physicalPanelSideEquiv inner sphere bank hEdge ⟨v,j⟩) =
      ⟨(d.dart v.1 v.2.1).1,d.physicalPanelRank v j⟩ := by
  obtain ⟨f,i,m⟩ := v
  let r := d.physicalPanelRank ⟨f,i,m⟩ j
  let key (b : (Interior × Bool) ⊕ Boundary) := baseEdge inner sphere b
  unfold physicalPanelSideEquiv
  change d.physicalPanelEdgeReadout inner sphere
    (d.labelPhysicalPanelRanks inner sphere
      ⟨bank ⟨f,i⟩, Equiv.cast (congrArg d.physicalPanelRanks (hEdge ⟨f,i⟩).symm) r⟩) =
      ⟨(d.dart f i).1,r⟩
  have hDecode (p : Σ b : (Interior × Bool) ⊕ Boundary, d.physicalPanelRanks (key b)) :
      d.physicalPanelEdgeReadout inner sphere (d.labelPhysicalPanelRanks inner sphere p) = ⟨key p.1,p.2⟩ := by
    rcases p with ⟨⟨_,_⟩ | _,_⟩ <;> rfl
  have hCast {a b : E} (h : a = b) (u : d.physicalPanelRanks b) :
      (⟨a,Equiv.cast (congrArg d.physicalPanelRanks h.symm) u⟩ : Σ e : E, d.physicalPanelRanks e) =
        ⟨b,u⟩ := by
    subst b
    rfl
  rw [hDecode]
  exact hCast (hEdge ⟨f,i⟩) r

/-- Read the actual forward affine parameter of a labeled physical side. -/
@[expose] public noncomputable def physicalPanelEdgePath (p : Σ e : E, d.physicalPanelRanks e) (t : I) : M :=
  path p.1 (refinedUnitEdgeParameter p.2.1
    (unitAffine (d.nodes.physical (p.1,p.2.1) p.2.2.castSucc)
      (d.nodes.physical (p.1,p.2.1) p.2.2.succ) t))

/-- The physical side table recovers the same material path on both
banks. The parameter is reflected precisely for a backward local phase. -/
public theorem outerChild_eq_physicalPanelEdgePath
    (inner : Interior → E) (sphere : Boundary → E)
    (bank : Visit ≃ (Interior × Bool) ⊕ Boundary)
    (hEdge : ∀ v, Sum.elim (inner ∘ Prod.fst) sphere (bank v) = (d.dart v.1 v.2).1)
    (v : Chord) (j : Fin (d.nodes.count (d.physicalKey v))) (t : I) :
    d.outerChild v j t =
      d.physicalPanelEdgePath
        (d.physicalPanelEdgeReadout inner sphere
          (d.physicalPanelSideEquiv inner sphere bank hEdge ⟨v,j⟩))
        (shoreParameter (d.shoreReversed v) t) := by
  rw [d.physicalPanelSideEquiv_readout]
  have h := d.outerChild_canonical v
    (materialSubdivisionCellIndex (d.shoreReversed v) j) (shoreParameter (d.shoreReversed v) t)
  rw [shoreParameter_involutive] at h
  have hRank : (if d.shoreReversed v then (materialSubdivisionCellIndex (d.shoreReversed v) j).rev
      else materialSubdivisionCellIndex (d.shoreReversed v) j) = j := by
    cases d.shoreReversed v <;> simp [materialSubdivisionCellIndex]
  rw [hRank] at h
  let e := d.physicalKey v
  let i := materialSubdivisionCellIndex (d.shoreReversed v) j
  let t' := shoreParameter (d.shoreReversed v) t
  have he (p : E × Fin k) (l : Fin (d.nodes.count p)) :
      d.physicalPanelEdgePath ⟨p.1,⟨p.2,l⟩⟩ t' =
        path p.1 (refinedUnitEdgeParameter p.2
          (unitAffine (d.nodes.physical p l.castSucc) (d.nodes.physical p l.succ) t')) := by
    obtain ⟨p,k⟩ := p
    rfl
  change d.outerChild v j t = d.physicalPanelEdgePath ⟨e.1,⟨e.2,i⟩⟩ t'
  rw [he]
  exact h

/-- Index each panel by its physical child and its incidence rank.
An interior edge contributes two panel occurrences and a sphere edge
one. Both counts are inherited from the actual unrefined bank table. -/
public def physicalPanelBankEquiv
    (inner : Interior → E) (sphere : Boundary → E)
    (bank : Visit ≃ (Interior × Bool) ⊕ Boundary)
    (hEdge : ∀ v, Sum.elim (inner ∘ Prod.fst) sphere (bank v) = (d.dart v.1 v.2).1) :
    (Σ f, d.Panel f) ≃
      ((Σ e : Interior, d.physicalPanelRanks (inner e)) × Fin 2) ⊕
        (Σ e : Boundary, d.physicalPanelRanks (sphere e)) :=
  let curry : (Σ f, d.Panel f) ≃ Σ v : Chord, Fin (d.nodes.count (d.physicalKey v)) :=
    ⟨fun ⟨f,i,j,l⟩ ↦ ⟨⟨f,i,j⟩,l⟩,fun ⟨⟨f,i,j⟩,l⟩ ↦ ⟨f,i,j,l⟩,
      fun ⟨_,_,_,_⟩ ↦ rfl,fun ⟨⟨_,_,_⟩,_⟩ ↦ rfl⟩
  curry.trans (d.physicalPanelSideEquiv inner sphere bank hEdge)

/-- The physically indexed edge of a panel agrees with its actual material
outer path at every parameter of the closed unit interval. -/
public theorem panelOuterPath_eq_physicalPanelBankEquiv
    (inner : Interior → E) (sphere : Boundary → E)
    (bank : Visit ≃ (Interior × Bool) ⊕ Boundary)
    (hEdge : ∀ v, Sum.elim (inner ∘ Prod.fst) sphere (bank v) = (d.dart v.1 v.2).1)
    (f : ConnectedComponents ↥U) (u : d.Panel f) (t : I) :
    d.outerChild ⟨f,u.1,u.2.1⟩ u.2.2 t =
      d.physicalPanelEdgePath
        (d.physicalPanelEdgeReadout inner sphere
          (d.physicalPanelBankEquiv inner sphere bank hEdge ⟨f,u⟩))
        (shoreParameter (d.shoreReversed ⟨f,u.1,u.2.1⟩) t) := by
  obtain ⟨i,j,l⟩ := u
  exact d.outerChild_eq_physicalPanelEdgePath inner sphere bank hEdge ⟨f,i,j⟩ l t

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData

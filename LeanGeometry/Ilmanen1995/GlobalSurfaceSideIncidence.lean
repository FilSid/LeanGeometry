module

public import LeanGeometry.Ilmanen1995.CoreFanCollarSidePairing

/-! # Global triangle-side incidence after reattaching the cut shores -/

namespace LeanGeometry.Ilmanen1995

/-- Keep the local interior edge with its face index. Reattach the outer
panel sides only through their physical shore table. The two banks of a
physical interior edge have separate ranks, even within the same face. -/
@[expose] public def surfaceTriangleSideEquiv
    {Face Interior Boundary : Type*} {Triangle LocalInner Outer : Face → Type*}
    (localSide : ∀ f, Triangle f × Fin 3 ≃ (LocalInner f × Fin 2) ⊕ Outer f)
    (physical : (Σ f, Outer f) ≃ (Interior × Fin 2) ⊕ Boundary) :
    ((Σ f, Triangle f) × Fin 3) ≃ ((((Σ f, LocalInner f) ⊕ Interior) × Fin 2) ⊕ Boundary) :=
  (Equiv.sigmaProdDistrib Triangle (Fin 3)).trans
    ((Equiv.sigmaCongrRight localSide).trans
      ((Equiv.sigmaSumDistrib (fun f ↦ LocalInner f × Fin 2) Outer).trans
        ((Equiv.sumCongr (Equiv.sigmaProdDistrib LocalInner (Fin 2)).symm physical).trans
          ((Equiv.sumAssoc _ _ _).symm.trans
            (Equiv.sumCongr (Equiv.sumProdDistrib _ _ _).symm (Equiv.refl _))))))

/-- Reading a global side changes the edge label only. In particular an
outer triangle edge keeps its locally computed rank in the physical table. -/
public theorem surfaceTriangleSideEquiv_apply
    {Face Interior Boundary : Type*} {Triangle LocalInner Outer : Face → Type*}
    (localSide : ∀ f, Triangle f × Fin 3 ≃ (LocalInner f × Fin 2) ⊕ Outer f)
    (physical : (Σ f, Outer f) ≃ (Interior × Fin 2) ⊕ Boundary)
    (f : Face) (i : Triangle f) (j : Fin 3) :
    surfaceTriangleSideEquiv localSide physical (⟨f,i⟩,j) =
      match localSide f (i,j) with
      | .inl (e,b) => .inl (.inl ⟨f,e⟩,b)
      | .inr e =>
        match physical ⟨f,e⟩ with
        | .inl (q,b) => .inl (.inr q,b)
        | .inr q => .inr q := by
  unfold surfaceTriangleSideEquiv
  simp only [Equiv.trans_apply, Equiv.sigmaProdDistrib_apply, Equiv.sigmaCongrRight_apply]
  cases localSide f (i,j) with
  | inl eb => obtain ⟨e,b⟩ := eb; rfl
  | inr e =>
    simp only [Equiv.sigmaSumDistrib_apply, Sum.map_inr]
    generalize hw : physical ⟨f,e⟩ = w
    have hMap : ((Equiv.sigmaProdDistrib LocalInner (Fin 2)).symm.sumCongr physical)
        (.inr ⟨f,e⟩) = .inr w := by
      change Sum.inr (physical ⟨f,e⟩) = Sum.inr w
      rw [hw]
    rw [hMap]
    cases w with
    | inl qb => obtain ⟨q,b⟩ := qb; rfl
    | inr q => rfl

/-- Attach the physical bank labels to the exterior sides of a refined
center fan and collar. Only the outer panel side is reclassified. -/
@[expose] public def fanCollarSurfaceSideEquiv
    {Face Interior Boundary : Type*} {IE Fan C : Face → Type*}
    (outer : ∀ f, Fan f ≃ (IE f × Fin 2) ⊕ C f)
    (spokeNext : ∀ f, Equiv.Perm (Fan f)) (panelNext : ∀ f, Equiv.Perm (C f))
    (physical : (Σ f, C f) ≃ (Interior × Fin 2) ⊕ Boundary) :
    ((Σ f, Fan f ⊕ (C f × Bool)) × Fin 3) ≃
      ((((Σ f, (IE f ⊕ C f) ⊕ (Fan f ⊕ (C f × Bool))) ⊕ Interior) × Fin 2) ⊕ Boundary) :=
  surfaceTriangleSideEquiv (fun f ↦ fanCollarSideEquiv (outer f) (spokeNext f) (panelNext f)) physical

/-- The exterior panel edge uses precisely its physical bank label. -/
public theorem fanCollarSurfaceSideEquiv_outer
    {Face Interior Boundary : Type*} {IE Fan C : Face → Type*}
    (outer : ∀ f, Fan f ≃ (IE f × Fin 2) ⊕ C f)
    (spokeNext : ∀ f, Equiv.Perm (Fan f)) (panelNext : ∀ f, Equiv.Perm (C f))
    (physical : (Σ f, C f) ≃ (Interior × Fin 2) ⊕ Boundary)
    (f : Face) (c : C f) :
    fanCollarSurfaceSideEquiv outer spokeNext panelNext physical (⟨f,.inr (c,true)⟩,0) =
      match physical ⟨f,c⟩ with
      | .inl (q,b) => .inl (.inr q,b)
      | .inr q => .inr q := by
  have hLocal := ((fanCollarSideEquiv_readouts (outer f) (spokeNext f) (panelNext f)).2 c).2.2.2.1
  have h := surfaceTriangleSideEquiv_apply
    (fun i ↦ fanCollarSideEquiv (outer i) (spokeNext i) (panelNext i)) physical f (.inr (c,true)) 0
  rw [hLocal] at h
  exact h

end LeanGeometry.Ilmanen1995

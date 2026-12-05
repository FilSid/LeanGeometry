module

public import LeanGeometry.Ilmanen1995.RegularBallTriangleVertices
public import LeanGeometry.Ilmanen1995.RegularBallGlobalSideIncidence
import all LeanGeometry.Ilmanen1995.RegularBallGlobalSideIncidence

/-! # Decoding the physical sphere sides of the actual triangle table -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function Set
open scoped unitInterval

local notation "Plane" => ℝ × ℝ

variable {M E A Inner Sphere : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

/-- A decoded one-sided edge is the outer side of its actual lifted
panel triangle. Its whole material path, in the recorded direction,
is the canonical physical child attached to that boundary label. -/
public theorem IndexedRegularBallCut.nativeBoundarySide_read
    (inner : Inner → A) (sphere : Sphere → A)
    (bank : (Σ f, Fin (d.length f)) ≃ (Inner × Bool) ⊕ Sphere)
    (hEdge : ∀ v, Sum.elim (inner ∘ Prod.fst) sphere (bank v) = (d.dart v.1 v.2).1) :
    let localSide f := (C.pieces f).localSideEquiv d (C.pieces f).chordIndex
    let sides := d.nativeMaterialTriangleSideEquiv localSide inner sphere bank hEdge
    ∀ e : Σ b : Sphere, d.physicalPanelRanks (sphere b),
      let a := sides.symm (.inr e)
      ∃ rev : Bool, a.2 = 0 ∧ ∀ t : I,
        C.materialFace a.1 (closedCoordinateTriangleSide a.2 t).val =
          d.physicalPanelEdgePath ⟨sphere e.1,e.2⟩ (shoreParameter rev t) := by
  intro localSide sides e a
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let physical := d.physicalPanelBankEquiv inner sphere bank hEdge
  let p := physical.symm (.inr e)
  let b : (Σ f, (C.pieces f).Core ⊕ (d.Panel f × Fin 2)) × Fin 3 :=
    (⟨p.1,.inr (p.2,1)⟩,0)
  have hSide : sides b = .inr e := by
    have hh := surfaceTriangleSideEquiv_apply localSide physical p.1 (.inr (p.2,1)) 0
    rw [(C.pieces p.1).localSideEquiv_outer d (C.pieces p.1).chordIndex] at hh
    dsimp only at hh
    have hp : physical ⟨p.1,p.2⟩ = .inr e := physical.apply_symm_apply _
    change sides b = _ at hh
    rwa [hp] at hh
  have he : a = b := (sides.symm_apply_eq.mpr hSide.symm)
  refine ⟨!d.shoreReversed ⟨p.1,p.2.1,p.2.2.1⟩,congrArg Prod.snd he,?_⟩
  intro t
  rw [he]
  have hM : C.materialFace b.1 (closedCoordinateTriangleSide b.2 t).val =
      ((C.pieces p.1).lift (.inr (p.2,1)) (closedCoordinateTriangleSide 0 t)).project.val :=
    C.material p.1 (.inr (p.2,1)) (closedCoordinateTriangleSide 0 t)
  rw [hM,(C.pieces p.1).outer]
  have hh := d.panelOuterPath_eq_physicalPanelBankEquiv inner sphere bank hEdge p.1 p.2 (unitInterval.symm t)
  change _ = d.physicalPanelEdgePath (d.physicalPanelEdgeReadout inner sphere (physical p))
    (shoreParameter (d.shoreReversed ⟨p.1,p.2.1,p.2.2.1⟩) (unitInterval.symm t)) at hh
  rw [show physical p = .inr e from physical.apply_symm_apply _] at hh
  change _ = d.physicalPanelEdgePath ⟨sphere e.1,e.2⟩
    (shoreParameter (d.shoreReversed ⟨p.1,p.2.1,p.2.2.1⟩) (unitInterval.symm t)) at hh
  cases hv : d.shoreReversed ⟨p.1,p.2.1,p.2.2.1⟩ <;> simpa [hv,shoreParameter] using hh

/-- Every inverse boundary pair in the actual side table lies on the
material radial sphere, including its two ends. -/
public theorem IndexedRegularBallCut.nativeBoundarySide_mem_sphere
    (inner : Inner → A) (sphere : Sphere → A)
    (bank : (Σ f, Fin (d.length f)) ≃ (Inner × Bool) ⊕ Sphere)
    (hEdge : ∀ v, Sum.elim (inner ∘ Prod.fst) sphere (bank v) = (d.dart v.1 v.2).1)
    (hSphere : ∀ e : Σ b : Sphere, d.physicalPanelRanks (sphere b),
      range (d.physicalPanelEdgePath ⟨sphere e.1,e.2⟩) ⊆ S.position ⁻¹' Metric.sphere y r) :
    let localSide f := (C.pieces f).localSideEquiv d (C.pieces f).chordIndex
    let sides := d.nativeMaterialTriangleSideEquiv localSide inner sphere bank hEdge
    ∀ e : Σ b : Sphere, d.physicalPanelRanks (sphere b), ∀ t : I,
      let a := sides.symm (.inr e)
      C.materialFace a.1 (closedCoordinateTriangleSide a.2 t).val ∈ S.position ⁻¹' Metric.sphere y r := by
  intro localSide sides e t a
  obtain ⟨rev,_,hRead⟩ := C.nativeBoundarySide_read inner sphere bank hEdge e
  rw [show C.materialFace a.1 (closedCoordinateTriangleSide a.2 t).val =
    d.physicalPanelEdgePath ⟨sphere e.1,e.2⟩ (shoreParameter rev t) from hRead t]
  exact hSphere e (mem_range_self _)

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

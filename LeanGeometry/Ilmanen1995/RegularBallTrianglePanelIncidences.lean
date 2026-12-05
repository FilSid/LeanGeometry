module

public import LeanGeometry.Ilmanen1995.RegularBallMaterialPanelSeams
import Mathlib.Tactic.Linarith

/-! # Exact face-by-face intersections across an actual panel seam -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open Set Function Topology
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Δ" => standardCoordinateTriangle

private theorem diagonal_eq_normal_iff (s t : I) :
    closedCoordinateTriangleSide 1 s = closedCoordinateTriangleSide 2 t ↔ s = 1 ∧ t = 0 := by
  constructor
  · intro he
    have h := congrArg Subtype.val he
    have h₁ : 1-s.val = 0 := congrArg Prod.fst h
    have h₂ : s.val = 1-t.val := congrArg Prod.snd h
    exact ⟨Subtype.ext (by change s.val = 1; linarith),
      Subtype.ext (by change t.val = 0; linarith)⟩
  · rintro ⟨rfl,rfl⟩
    apply Subtype.ext
    change ((1 : ℝ)-1, (1 : ℝ)) = (0,1-0)
    simp

variable {M E : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)
  (f : ConnectedComponents ↥U)

local notation "X" => MaterialCutOpen (F.finalFace f)

/-- The two native triangles in a child panel have complementary
incidence with its two endpoint fibers. The triangle without a given
normal edge touches that normal at just the diagonal's corresponding
vertex. -/
public theorem panelTriangle_endpointFiber_inter
    (i : d.Panel f) (L : Fin 2 → Δ → X)
    (hi : ∀ j, Injective (L j))
    (hInter : range (L 0) ∩ range (L 1) =
      range (fun t : I ↦ L 0 (closedCoordinateTriangleSide 1 t)))
    (hLeft : ∀ t : I, L 0 (closedCoordinateTriangleSide 2 t) = (d.C f).track.annulus (d.panelStart f i,t))
    (hRight : ∀ t : I, L 1 (closedCoordinateTriangleSide 2 t) =
      (d.C f).track.annulus (d.panelFinish f i,unitInterval.symm t))
    (hDiag : ∀ t : I, L 0 (closedCoordinateTriangleSide 1 t) =
      L 1 (closedCoordinateTriangleSide 1 (unitInterval.symm t))) :
    let S := range (fun t : I ↦ (d.C f).track.annulus (d.panelStart f i,t))
    let T := range (fun t : I ↦ (d.C f).track.annulus (d.panelFinish f i,t))
    S ⊆ range (L 0) ∧ T ⊆ range (L 1) ∧
      range (L 1) ∩ S = {(d.C f).track.annulus (d.panelStart f i,0)} ∧
      range (L 0) ∩ T = {(d.C f).track.annulus (d.panelFinish f i,1)} := by
  intro S T
  have hS : S ⊆ range (L 0) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨closedCoordinateTriangleSide 2 t,hLeft t⟩
  have hT : T ⊆ range (L 1) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨closedCoordinateTriangleSide 2 (unitInterval.symm t),by
      rw [hRight,unitInterval.symm_symm]⟩
  refine ⟨hS,hT,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨hx,⟨t,rfl⟩⟩
      have hB : (d.C f).track.annulus (d.panelStart f i,t) ∈ range (L 0) ∩ range (L 1) :=
        ⟨hS ⟨t,rfl⟩,hx⟩
      obtain ⟨s,hs⟩ := hInter ▸ hB
      have he := hi 0 (hs.trans (hLeft t).symm)
      rw [(diagonal_eq_normal_iff s t).mp he |>.2]
      exact mem_singleton _
    · rintro rfl
      refine ⟨⟨closedCoordinateTriangleSide 1 (unitInterval.symm 1),?_⟩,⟨0,rfl⟩⟩
      rw [← hDiag 1,(diagonal_eq_normal_iff 1 0).mpr ⟨rfl,rfl⟩,hLeft]
  · ext x
    constructor
    · rintro ⟨hx,⟨t,rfl⟩⟩
      have hB : (d.C f).track.annulus (d.panelFinish f i,t) ∈ range (L 0) ∩ range (L 1) :=
        ⟨hx,hT ⟨t,rfl⟩⟩
      obtain ⟨s,hs⟩ := hInter ▸ hB
      have hR : L 1 (closedCoordinateTriangleSide 2 (unitInterval.symm t)) =
          (d.C f).track.annulus (d.panelFinish f i,t) := by rw [hRight,unitInterval.symm_symm]
      have he := hi 1 ((hDiag s).symm.trans (hs.trans hR.symm))
      have ht := (diagonal_eq_normal_iff (unitInterval.symm s) (unitInterval.symm t)).mp he |>.2
      have ht' : t = 1 := by simpa using congrArg unitInterval.symm ht
      rw [ht']
      exact mem_singleton _
    · rintro rfl
      refine ⟨⟨closedCoordinateTriangleSide 1 0,?_⟩,⟨1,rfl⟩⟩
      rw [hDiag,unitInterval.symm_zero,(diagonal_eq_normal_iff 1 0).mpr ⟨rfl,rfl⟩,
        hRight,unitInterval.symm_zero]

/-- All four actual intersections across two consecutive panels.
The incident pair of triangles shares the entire normal; the other
pairs meet at the indicated inner or outer vertex, or are disjoint. -/
public theorem consecutive_panelTriangle_intersections
    (L : d.Panel f → Fin 2 → Δ → X)
    (hi : ∀ i j, Injective (L i j))
    (hCover : ∀ i, (⋃ j, range (L i j)) = materialAnnulusOver (d.C f).track.annulus (d.panelArc f i))
    (hInter : ∀ i, range (L i 0) ∩ range (L i 1) =
      range (fun t : I ↦ L i 0 (closedCoordinateTriangleSide 1 t)))
    (hLeft : ∀ i (t : I), L i 0 (closedCoordinateTriangleSide 2 t) = (d.C f).track.annulus (d.panelStart f i,t))
    (hRight : ∀ i (t : I), L i 1 (closedCoordinateTriangleSide 2 t) =
      (d.C f).track.annulus (d.panelFinish f i,unitInterval.symm t))
    (hDiag : ∀ i (t : I), L i 0 (closedCoordinateTriangleSide 1 t) =
      L i 1 (closedCoordinateTriangleSide 1 (unitInterval.symm t))) (i : d.Panel f) :
    let j := d.panelNext f i
    let θ := d.panelFinish f i
    (range (L i 0) ∩ range (L j 0) = {(d.C f).track.annulus (θ,1)}) ∧
    (range (L i 1) ∩ range (L j 1) = {(d.C f).track.annulus (θ,0)}) ∧
    (range (L i 0) ∩ range (L j 1) = ∅) ∧
    (range (L i 1) ∩ range (L j 0) = range (fun t : I ↦ (d.C f).track.annulus (θ,t))) := by
  classical
  intro j θ
  let N := range (fun t : I ↦ (d.C f).track.annulus (θ,t))
  have hS : d.panelStart f j = θ := (d.panelFinish_eq_start_next f i).symm
  have hCoverI (v : d.Panel f) (b : Fin 2) :
      range (L v b) ⊆ materialAnnulusOver (d.C f).track.annulus (d.panelArc f v) :=
    hCover v ▸ subset_iUnion (fun b ↦ range (L v b)) b
  have hij : i ≠ j := (d.panelNext_noShortCycle f i).1.symm
  have hMeet (b c : Fin 2) : range (L i b) ∩ range (L j c) ⊆ N := by
    have h := (inter_subset_inter (hCoverI i b) (hCoverI j c)).trans
      ((d.panelStrips_inter_next f i j hij).subset)
    simpa only [j,θ,N,ite_eq_left rfl,ite_true] using h
  obtain ⟨_,hi1,_,hi0⟩ := d.panelTriangle_endpointFiber_inter f i (L i) (hi i) (hInter i)
    (hLeft i) (hRight i) (hDiag i)
  obtain ⟨hj0,_,hj1,_⟩ := d.panelTriangle_endpointFiber_inter f j (L j) (hi j) (hInter j)
    (hLeft j) (hRight j) (hDiag j)
  change N ⊆ range (L i 1) at hi1
  change range (L i 0) ∩ N = {(d.C f).track.annulus (θ,1)} at hi0
  rw [hS] at hj0 hj1
  change N ⊆ range (L j 0) at hj0
  change range (L j 1) ∩ N = {(d.C f).track.annulus (θ,0)} at hj1
  have h10 (x : X) (hx : x ∈ range (L i 0) ∩ N) : x = (d.C f).track.annulus (θ,1) :=
    mem_singleton_iff.mp (hi0 ▸ hx)
  have h01 (x : X) (hx : x ∈ range (L j 1) ∩ N) : x = (d.C f).track.annulus (θ,0) :=
    mem_singleton_iff.mp (hj1 ▸ hx)
  refine ⟨?_,?_,?_,subset_antisymm (hMeet 1 0) (subset_inter hi1 hj0)⟩
  · apply subset_antisymm
    · exact fun x hx ↦ mem_singleton_iff.mpr (h10 x ⟨hx.1,hMeet 0 0 hx⟩)
    · rintro x rfl
      have hx : (d.C f).track.annulus (θ,1) ∈ range (L i 0) ∩ N := hi0.symm ▸ mem_singleton _
      exact ⟨hx.1,hj0 hx.2⟩
  · apply subset_antisymm
    · exact fun x hx ↦ mem_singleton_iff.mpr (h01 x ⟨hx.2,hMeet 1 1 hx⟩)
    · rintro x rfl
      have hx : (d.C f).track.annulus (θ,0) ∈ range (L j 1) ∩ N := hj1.symm ▸ mem_singleton _
      exact ⟨hi1 hx.2,hx.1⟩
  · apply eq_empty_of_forall_notMem
    intro x hx
    have hxN := hMeet 0 1 hx
    have h := (h10 x ⟨hx.1,hxN⟩).symm.trans (h01 x ⟨hx.2,hxN⟩)
    have he := congrArg Prod.snd ((d.C f).track.embedded.injective h)
    exact one_ne_zero he

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData

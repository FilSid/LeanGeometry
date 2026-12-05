module

public import LeanGeometry.Ilmanen1995.RegularBallPanelCycle
public import LeanGeometry.Ilmanen1995.RegularBallLiftedPanelCover

/-! # The material normal seams and diagonals of the actual refined panels -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open AffineMap Set Function Topology
open scoped unitInterval ContDiff

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

variable {M E : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)
  (f : ConnectedComponents ↥U)

/-- Ends of different panels coincide exactly at successors in the
actual cyclic order. In particular a geometric coincidence of their
projected shore vertices alone does not make an intersection. -/
public theorem panelEndpoint_inter (u v : d.Panel f) (hne : u ≠ v) :
    ({d.panelStart f u,d.panelFinish f u} : Set S¹) ∩ {d.panelStart f v,d.panelFinish f v} =
      {x | (d.panelNext f u = v ∧ x = d.panelFinish f u) ∨
        (d.panelNext f v = u ∧ x = d.panelFinish f v)} := by
  have hFin : Injective (d.panelFinish f) := by
    intro a b he
    rw [d.panelFinish_eq_start_next f a,d.panelFinish_eq_start_next f b] at he
    exact (d.panelNext f).injective (d.panelStart_injective f he)
  ext x
  simp only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,mem_ofPred_eq]
  constructor
  · rintro ⟨hu | hu,hv | hv⟩
    · exact (hne (d.panelStart_injective f (hu.symm.trans hv))).elim
    · exact Or.inr ⟨(d.panelFinish_eq_start_iff f v u).mp (hv.symm.trans hu),hv⟩
    · exact Or.inl ⟨(d.panelFinish_eq_start_iff f u v).mp (hu.symm.trans hv),hu⟩
    · exact (hne (hFin (hu.symm.trans hv))).elim
  · rintro (⟨h,hx⟩ | ⟨h,hx⟩)
    · exact ⟨Or.inr hx,Or.inl (hx.trans ((d.panelFinish_eq_start_iff f u v).mpr h))⟩
    · exact ⟨Or.inl (hx.trans ((d.panelFinish_eq_start_iff f v u).mpr h)),Or.inr hx⟩

open scoped Classical in
/-- Distinct child panels have no intersection unless consecutive.
Consecutive panels meet exactly over the common material endpoint
fiber. Both orientations are included, also at the periodic wrap. -/
public theorem panelStrips_inter_next (u v : d.Panel f) (hne : u ≠ v) :
    let A := (d.C f).track.annulus
    materialAnnulusOver A (d.panelArc f u) ∩ materialAnnulusOver A (d.panelArc f v) =
      if d.panelNext f u = v then range (fun t : I ↦ A (d.panelFinish f u,t))
      else if d.panelNext f v = u then range (fun t : I ↦ A (d.panelFinish f v,t))
      else ∅ := by
  classical
  intro A
  rw [d.panelStrips_inter f u v hne]
  change materialAnnulusOver A
    (({d.panelStart f u,d.panelFinish f u} : Set S¹) ∩ {d.panelStart f v,d.panelFinish f v}) = _
  rw [d.panelEndpoint_inter f u v hne]
  by_cases h : d.panelNext f u = v
  · have h' : d.panelNext f v ≠ u := by
      intro he
      exact (d.panelNext_noShortCycle f u).2 (h.symm ▸ he)
    rw [ite_eq_left h]
    simp only [h,h',true_and,false_and,or_false]
    ext x
    constructor
    · rintro ⟨⟨θ,t⟩,⟨hθ,_⟩,rfl⟩
      change θ = d.panelFinish f u at hθ
      exact ⟨t,congrArg (fun w ↦ A (w,t)) hθ.symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨(d.panelFinish f u,t),⟨rfl,mem_univ _⟩,rfl⟩
  · rw [ite_eq_right h]
    by_cases h' : d.panelNext f v = u
    · rw [ite_eq_left h']
      simp only [h,h',false_and,true_and,false_or]
      ext x
      constructor
      · rintro ⟨⟨θ,t⟩,⟨hθ,_⟩,rfl⟩
        change θ = d.panelFinish f v at hθ
        exact ⟨t,congrArg (fun w ↦ A (w,t)) hθ.symm⟩
      · rintro ⟨t,rfl⟩
        exact ⟨(d.panelFinish f v,t),⟨rfl,mem_univ _⟩,rfl⟩
    · rw [ite_eq_right h']
      simp [materialAnnulusOver,h,h']

/-- Exact native complex affine path of one panel's inner child. -/
@[expose] public noncomputable def panelInnerChord (i : d.Panel f) : ℝ →ᵃ[ℝ] ℂ :=
  let track := (d.C f).track
  let P := track.P i.1
  let l := (i.2.1.val : ℝ)/(k : ℝ)
  let r := ((i.2.1.val : ℝ)+1)/(k : ℝ)
  let s := track.η*(track.a-track.h)
  let c := lineMap (P (l,s)) (P (r,s))
  let a := (d.nodes.inner ⟨f,(i.1,i.2.1)⟩ i.2.2.castSucc).val
  let b := (d.nodes.inner ⟨f,(i.1,i.2.1)⟩ i.2.2.succ).val
  lineMap (c a) (c b)

/-- The original material visit at a point of the panel's affine inner chord. -/
@[expose] public noncomputable def panelInnerPhaseAt (i : d.Panel f) (t : ℝ) : S¹ :=
  let arc := (d.C f).chord i.1 i.2.1
  let a := (d.nodes.inner ⟨f,(i.1,i.2.1)⟩ i.2.2.castSucc).val
  let b := (d.nodes.inner ⟨f,(i.1,i.2.1)⟩ i.2.2.succ).val
  materialVisitPhase i.1 (arc.q (lineMap a b t))

variable [T2Space M]

/-- Choose the native smooth charts and their lifted material faces
simultaneously, retaining the exact internal side paths. The normal at
the terminal visit of each panel is the normal at the initial visit
of its successor with the parameter reflected. -/
public theorem exists_liftedPanelCover_with_material_seams :
    let A := (d.C f).track.annulus
    ∃ chart : d.Panel f → Fin 2 → Plane → ℂ,
      ∃ lift : d.Panel f → Fin 2 → Δ → MaterialCutOpen (F.finalFace f),
      (∀ i j, ∃ V : Set Plane, IsOpen V ∧ Δ ⊆ V ∧
        ContDiffOn ℝ 2 (chart i j) V ∧ IsClosedEmbedding (fun z : Δ ↦ chart i j z.val) ∧
        ∀ z ∈ Δ, Injective (fderiv ℝ (chart i j) z)) ∧
      (∀ i j, IsClosedEmbedding (lift i j)) ∧
      (∀ i j z, F.chart f (lift i j z).project.val = chart i j z.val) ∧
      (∀ i, (⋃ j, range (lift i j)) = materialAnnulusOver A (d.panelArc f i)) ∧
      (∀ i, range (lift i 0) ∩ range (lift i 1) =
        range (fun t : I ↦ lift i 0 (closedCoordinateTriangleSide 1 t))) ∧
      (∀ i (t : I),
        chart i 0 (t.val,0) = d.panelInnerChord f i t.val ∧
        lift i 0 (closedCoordinateTriangleSide 0 t) = A (d.panelInnerPhaseAt f i t.val,1) ∧
        (lift i 1 (closedCoordinateTriangleSide 0 t)).project.val =
          d.outerChild ⟨f,(i.1,i.2.1)⟩ i.2.2 (unitInterval.symm t) ∧
        lift i 0 (closedCoordinateTriangleSide 2 t) = A (d.panelStart f i,t) ∧
        lift i 1 (closedCoordinateTriangleSide 2 t) = A (d.panelFinish f i,unitInterval.symm t) ∧
        lift i 0 (closedCoordinateTriangleSide 1 t) =
          lift i 1 (closedCoordinateTriangleSide 1 (unitInterval.symm t)) ∧
        lift i 1 (closedCoordinateTriangleSide 2 t) =
          lift (d.panelNext f i) 0 (closedCoordinateTriangleSide 2 (unitInterval.symm t))) ∧
      (⋃ i, ⋃ j, range (lift i j)) = range A ∧
      (d.C f).track.core ∪ (⋃ i, ⋃ j, range (lift i j)) = univ := by
  intro A
  have hLocal (i : d.Panel f) :
      ∃ chart : Fin 2 → Plane → ℂ, ∃ lift : Fin 2 → Δ → MaterialCutOpen (F.finalFace f),
        (∀ j, ∃ V : Set Plane, IsOpen V ∧ Δ ⊆ V ∧ ContDiffOn ℝ 2 (chart j) V ∧
          IsClosedEmbedding (fun z : Δ ↦ chart j z.val) ∧
          ∀ z ∈ Δ, Injective (fderiv ℝ (chart j) z)) ∧
        (∀ j, IsClosedEmbedding (lift j)) ∧
        (∀ j z, F.chart f (lift j z).project.val = chart j z.val) ∧
        (⋃ j, range (lift j)) = materialAnnulusOver A (d.panelArc f i) ∧
        (range (lift 0) ∩ range (lift 1) =
          range (fun t : I ↦ lift 0 (closedCoordinateTriangleSide 1 t))) ∧
        ∀ t : I, chart 0 (t.val,0) = d.panelInnerChord f i t.val ∧
          lift 0 (closedCoordinateTriangleSide 0 t) = A (d.panelInnerPhaseAt f i t.val,1) ∧
          (lift 1 (closedCoordinateTriangleSide 0 t)).project.val =
          d.outerChild ⟨f,(i.1,i.2.1)⟩ i.2.2 (unitInterval.symm t) ∧
          lift 0 (closedCoordinateTriangleSide 2 t) = A (d.panelStart f i,t) ∧
          lift 1 (closedCoordinateTriangleSide 2 t) = A (d.panelFinish f i,unitInterval.symm t) ∧
          lift 0 (closedCoordinateTriangleSide 1 t) =
            lift 1 (closedCoordinateTriangleSide 1 (unitInterval.symm t)) := by
    obtain ⟨K,hSmooth,_,hInter,_,hEdges,_,L,hEmbed,hCover,hProj,hEq,_,hSides⟩ :=
      d.exists_refinedPanel_triangles ⟨f,(i.1,i.2.1)⟩ i.2.2
    let P := (d.C f).track.P i.1
    let H := P ∘ K
    let G := H ∘ radialWedgeFlip
    let chart : Fin 2 → Plane → ℂ := ![H,G]
    have hMatInter : range (L 0) ∩ range (L 1) =
        range (fun t : I ↦ L 0 (closedCoordinateTriangleSide 1 t)) := by
      ext x
      constructor
      · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
        have hUV : H u.val = G v.val := (hEq 0 1 u v).1 (hu.trans hv.symm)
        have hHx : H u.val ∈ H '' Δ ∩ G '' Δ :=
          ⟨mem_image_of_mem H u.property,⟨v.val,v.property,hUV.symm⟩⟩
        obtain ⟨t,ht,he⟩ := hInter ▸ hHx
        let s : I := unitInterval.symm ⟨t,ht⟩
        have hs : (closedCoordinateTriangleSide 1 s).val = (t,1-t) := by
          change (1-(1-t),1-t) = _
          rw [sub_sub_cancel]
        have hEq' : L 0 (closedCoordinateTriangleSide 1 s) = L 0 u := by
          apply (hEq 0 0 _ _).2
          change H (closedCoordinateTriangleSide 1 s).val = H u.val
          rw [hs]
          exact he
        exact ⟨s,hEq'.trans hu⟩
      · rintro ⟨t,rfl⟩
        exact ⟨mem_range_self _,⟨closedCoordinateTriangleSide 1 (unitInterval.symm t),
          (hSides t).2.2.2.2.symm⟩⟩
    refine ⟨chart,L,?_,hEmbed,hProj,hCover,hMatInter,?_⟩
    · intro j
      obtain ⟨V,hV,hTri,hC,hE,hD⟩ := hSmooth j
      exact ⟨V,hV,hTri,hC,hE,hD⟩
    · intro t
      exact ⟨(hEdges t.val t.property).1,(hSides t).1,(hSides t).2.1,
        (hSides t).2.2.1,(hSides t).2.2.2.1,(hSides t).2.2.2.2⟩
  choose chart lift hSmooth hEmb hProj hStrips hInter hSides using hLocal
  refine ⟨chart,lift,hSmooth,hEmb,hProj,hStrips,hInter,?_,?_⟩
  · intro i t
    obtain ⟨hChord,hLower,hOuter,hLeft,hRight,hDiag⟩ := hSides i t
    refine ⟨hChord,hLower,hOuter,hLeft,hRight,hDiag,?_⟩
    rw [hRight,d.panelFinish_eq_start_next f i,(hSides (d.panelNext f i) (unitInterval.symm t)).2.2.2.1]
  · simp_rw [hStrips]
    exact d.iUnion_panelStrip f

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData

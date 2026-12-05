module

public import LeanGeometry.Ilmanen1995.RegularBallClosedCutCover
public import LeanGeometry.Ilmanen1995.RegularBallNativeMaterialCoreFan
public import LeanGeometry.Ilmanen1995.RegularBallCorePanelMaterialSeam
public import LeanGeometry.Ilmanen1995.RegularBallMaterialPanelSeams
import LeanGeometry.Ilmanen1995.RegularBallPanelInteriorDisjoint
import LeanGeometry.Ilmanen1995.LocalTriangleFamily
import LeanGeometry.Ilmanen1995.RegularBallCutOpenFace
import all LeanGeometry.Ilmanen1995.PlanarMeshVertexFan

/-! # A finite triangle cover of the actual closed material cut -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Geometry Set Topology
open scoped ContDiff unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

namespace RegularBallSharedChordData

variable {M A : Type*} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M]
  {U : Set M} {F : MaterialFaceSlitFamily U} {k : ℕ} {path : A → I → M}
  (d : RegularBallSharedChordData F k path) (f : ConnectedComponents ↥U)

local notation "mesh[" a ", " b "]" =>
  transportMeshToCartesian coreCartesian (MarkedNativeChordCore.K (RegularBallSharedChordData.C a b))

/-- The center fans of one marked core and both triangles of each of its
actual collar panels in a single finite index. Each coordinate map
reads the chosen material triangle, including the full closed sides. -/
public structure IndexedMaterialTriangles where
  coreSides : PlanarMeshFace mesh[d, f] × Fin 3 ≃ (MeshInteriorEdge mesh[d, f] × Fin 2) ⊕ MeshFrontierEdge mesh[d, f]
  coreA : MeshFrontierEdge mesh[d, f] → Plane
  coreB : MeshFrontierEdge mesh[d, f] → Plane
  coreInnerEndpoints : ∀ i j, planarMeshSideEndpoints mesh[d, f] (coreSides.symm (.inl (i,j))) = i.val
  coreOuterEndpoints : ∀ i, planarMeshSideEndpoints mesh[d, f] (coreSides.symm (.inr i)) = i.val
  coreFrontierEndpoints : ∀ i, i.val = {coreA i,coreB i}
  subdivision : NativeCoreMarkedSubdivision mesh[d, f] coreSides coreA coreB (coreCartesian '' d.nativeCorePhysicalMarks f)
  Core : Type
  finiteCore : Finite Core
  coreLabel : Core ≃ Σ s : PlanarMeshFace mesh[d, f], Σ i : Fin 3,
    Fin (subdivision.count (meshCoreSideEdge mesh[d, f] (coreSides (s,i))))
  lift : Core ⊕ (d.Panel f × Fin 2) → Δ → MaterialCutOpen (F.finalFace f)
  chart : Core ⊕ (d.Panel f × Fin 2) → Plane → Plane
  smooth : ∀ i, ContDiff ℝ 2 (chart i)
  rank : ∀ i z, z ∈ Δ → Injective (fderiv ℝ (chart i) z)
  injOn : ∀ i, InjOn (chart i) Δ
  closedLift : ∀ i, IsClosedEmbedding (lift i)
  coreFanReadout : ∀ i z, z ∈ Δ →
    chart (.inl i) z = subdivision.markedFanTriangleMap (1/3,1/3) (coreLabel i) z
  chordIndex : d.Panel f ≃ coreFanCollarChordIndex mesh[d, f] subdivision.count
  chordReverse : d.Panel f → Bool
  sharedChord : ∀ p (t : I), lift (.inr (p,0)) (closedCoordinateTriangleSide 0 t) =
    lift (.inl (coreLabel.symm (subdivision.frontierFanChild (chordIndex p)))) (closedCoordinateTriangleSide 1
      (shoreParameter (subdivision.reverseBoundary (chordIndex p).1) (shoreParameter (chordReverse p) t)))
  readout : ∀ i z, chart i z.val =
    Complex.equivRealProdCLM (F.chart f (lift i z).project.val)
  coreCover : (⋃ i : Core, range (lift (.inl i))) = (d.C f).track.core
  panelCover : ∀ p, (⋃ i : Fin 2, range (lift (.inr (p,i)))) =
    materialAnnulusOver (d.C f).track.annulus (d.panelArc f p)
  cover : (⋃ i, range (lift i)) = univ
  panelInteriors : Pairwise (Disjoint on fun p : d.Panel f × Fin 2 ↦ interior (range (lift (.inr p))))
  bottom : ∀ p (t : I), lift (.inr (p,0)) (closedCoordinateTriangleSide 0 t) =
    (d.C f).track.annulus (d.panelInnerPhaseAt f p t.val,1)
  outer : ∀ p (t : I),
    (lift (.inr (p,1)) (closedCoordinateTriangleSide 0 t)).project.val =
      d.outerChild ⟨f,(p.1,p.2.1)⟩ p.2.2 (unitInterval.symm t)
  diagonal : ∀ p (t : I), lift (.inr (p,0)) (closedCoordinateTriangleSide 1 t) =
    lift (.inr (p,1)) (closedCoordinateTriangleSide 1 (unitInterval.symm t))
  radial : ∀ p (t : I), lift (.inr (p,1)) (closedCoordinateTriangleSide 2 t) =
    lift (.inr (d.panelNext f p,0)) (closedCoordinateTriangleSide 2 (unitInterval.symm t))

set_option maxHeartbeats 950000 in
/-- The finite triangles are obtained from the actual marked core and
the same synchronized outer paths, preserving both sorts of lifts. -/
public theorem exists_indexedMaterialTriangles (hA : IsOpen (F.finalFace f)) :
    Nonempty (d.IndexedMaterialTriangles f) := by
  let w : Plane := (1/3,1/3)
  have h₁ : 0 < w.1 := by norm_num [w]
  have h₂ : 0 < w.2 := by norm_num [w]
  have h₃ : w.1+w.2 < 1 := by norm_num [w]
  obtain ⟨side,a,b,hSideI,hSideB,hEnds,⟨B⟩⟩ :=
    exists_nativeCoreFanSubdivision_with_frontierEndpoints d f
  obtain ⟨Lc,hPos,hLc,hCore,hReadc,_,hRing⟩ :=
    d.exists_nativeMaterialCoreFan_of_subdivision f hA w h₁ h₂ h₃ side a b B
  let C := d.C f
  let J := transportMeshToCartesian coreCartesian C.K
  let N (s : PlanarMeshFace J) (i : Fin 3) := B.count (meshCoreSideEdge J (side (s,i)))
  let Core := Σ s : PlanarMeshFace J, Σ i : Fin 3, Fin (N s i)
  let Q (s : PlanarMeshFace J) := planarMeshTriangle (fun j ↦ (planarMeshPositiveVertices J s j).val)
  let V (j : Core) : Fin 3 → Plane :=
    ![Q j.1 w,
      Q j.1 (coordinateTriangleEdge j.2.1 (B.localNode (j.1,j.2.1) j.2.2.castSucc)),
      Q j.1 (coordinateTriangleEdge j.2.1 (B.localNode (j.1,j.2.1) j.2.2.succ))]
  let Ac (j : Core) := planarMeshTriangle (V j)
  let : Finite J.faces := (transportMeshToCartesian_frontier_data coreCartesian C.K C.finite C.pure).1.to_subtype
  have hFinJ : Finite (PlanarMeshFace J) :=
    Finite.of_injective (fun s : PlanarMeshFace J ↦ (⟨s.val,s.property.1⟩ : J.faces)) fun _ _ h ↦
      Subtype.ext (congrArg (fun e : J.faces ↦ e.val) h)
  have hFinCore : Finite Core := inferInstance
  obtain ⟨Cp,Lp,hSp,hLp,hReadp,hPanels,hPanelInter,hEdges,_,hCover⟩ :=
    d.exists_liftedPanelCover_with_material_seams f
  let T := Core ⊕ (d.Panel f × Fin 2)
  let lift : T → Δ → MaterialCutOpen (F.finalFace f) := Sum.elim Lc (fun x ↦ Lp x.1 x.2)
  let localChart : T → Plane → Plane := Sum.elim Ac
    (fun x ↦ Complex.equivRealProdCLM ∘ Cp x.1 x.2)
  have hLocal (i : T) : ∃ U : Set Plane, IsOpen U ∧ Δ ⊆ U ∧ ContDiffOn ℝ 2 (localChart i) U := by
    cases i with
    | inl i =>
      exact ⟨univ,isOpen_univ,subset_univ _,((contDiff_planarMeshTriangle (V i)).of_le (by norm_num)).contDiffOn⟩
    | inr p =>
      obtain ⟨U,hU,hΔ,hC,_,_⟩ := hSp p.1 p.2
      exact ⟨U,hU,hΔ,Complex.equivRealProdCLM.contDiff.comp_contDiffOn hC⟩
  obtain ⟨chart,hChart,hGerm⟩ := exists_global_smooth_triangle_faces hLocal
  have hCoreRank (i : Core) : Injective (planarMeshTriangleLinear (V i)) := by
    have hp := hPos i 0
    change 0 < (Module.Basis.finTwoProd ℝ).det
      ![fderiv ℝ (planarMeshTriangle (V i)) 0 (1,0),
        fderiv ℝ (planarMeshTriangle (V i)) 0 (0,1)] at hp
    rw [basis_det_fderiv_planarMeshTriangle] at hp
    exact planarMeshTriangleLinear_injective _ hp
  have hRank (i : T) (z : Plane) (hz : z ∈ Δ) : Injective (fderiv ℝ (chart i) z) := by
    rw [(hGerm i z hz).fderiv_eq]
    cases i with
    | inl i =>
      change Injective (fderiv ℝ (planarMeshTriangle (V i)) z)
      have hD : HasFDerivAt (planarMeshTriangle (V i)) (planarMeshTriangleLinear (V i)) z :=
        (planarMeshTriangleLinear (V i)).hasFDerivAt.const_add ((V i) 0)
      rw [hD.fderiv]
      exact hCoreRank i
    | inr p =>
      obtain ⟨U,hU,hΔ,hC,_,hR⟩ := hSp p.1 p.2
      let L := Complex.equivRealProdCLM
      change Injective (fderiv ℝ (L.toContinuousLinearMap ∘ Cp p.1 p.2) z)
      have hd : HasFDerivAt (Cp p.1 p.2) (fderiv ℝ (Cp p.1 p.2) z) z :=
        ((hC.contDiffAt (hU.mem_nhds (hΔ hz))).differentiableAt
          (by decide : (2 : ℕ∞ω) ≠ 0)).hasFDerivAt
      rw [(L.toContinuousLinearMap.hasFDerivAt.comp z hd).fderiv]
      exact L.injective.comp (hR z hz)
  have hInjective (i : T) : InjOn (chart i) Δ := by
    intro z hz z' hz' h
    rw [(hGerm i z hz).eq_of_nhds,(hGerm i z' hz').eq_of_nhds] at h
    cases i with
    | inl i =>
      have h' : planarMeshTriangle (V i) z = planarMeshTriangle (V i) z' := h
      exact hCoreRank i (add_left_cancel h')
    | inr p =>
      have h' : Complex.equivRealProdCLM (Cp p.1 p.2 z) =
          Complex.equivRealProdCLM (Cp p.1 p.2 z') := h
      obtain ⟨_,_,_,_,hEmb,_⟩ := hSp p.1 p.2
      exact congrArg Subtype.val (hEmb.injective (Complex.equivRealProdCLM.injective h') :
        (⟨z,hz⟩ : Δ) = ⟨z',hz'⟩)
  have hRead (i : T) (z : Δ) :
      chart i z.val = Complex.equivRealProdCLM (F.chart f (lift i z).project.val) := by
    rw [(hGerm i z.val z.property).eq_of_nhds]
    cases i with
    | inl i =>
      change _ = Complex.equivRealProdCLM (F.chart f (Lc i z).project.val)
      exact (hReadc i z).symm
    | inr p =>
      change Complex.equivRealProdCLM (Cp p.1 p.2 z.val) = _
      exact congrArg Complex.equivRealProdCLM (hReadp p.1 p.2 z).symm
  have hAll : (⋃ i, range (lift i)) = univ := by
    rw [iUnion_sum]
    change (⋃ i, range (Lc i)) ∪ (⋃ p : d.Panel f × Fin 2, range (Lp p.1 p.2)) = _
    rw [hCore,iUnion_prod']
    exact hCover
  obtain ⟨φ,rev,hMatch⟩ := d.exists_nativePanelCoreChildEquiv f (J := J) rfl hEnds B
  have hChord := d.liftedPanelInner_eq_coreFan f B w h₁ h₂ h₃ φ rev hMatch Lc hRing
    (fun p ↦ Lp p 0) (fun p t ↦ (hEdges p t).2.1)
  have hPanelDisj := d.panelTriangle_interiors_pairwise_disjoint f Lp hLp hPanels hPanelInter
    (fun p t ↦ (hEdges p t).2.2.2.1) (fun p t ↦ (hEdges p t).2.2.2.2.1)
    (fun p t ↦ (hEdges p t).2.2.2.2.2.1)
  refine ⟨⟨side,a,b,hSideI,hSideB,hEnds,B,Core,hFinCore,Equiv.refl _,lift,chart,hChart,hRank,
    hInjective,Sum.rec hLc (fun p ↦ hLp p.1 p.2),?_,φ,rev,hChord,hRead,hCore,hPanels,hAll,hPanelDisj,
    ?_, ?_, ?_, ?_⟩⟩
  · intro i z hz
    exact (hGerm (.inl i) z hz).eq_of_nhds
  · exact fun p t ↦ (hEdges p t).2.1
  · exact fun p t ↦ (hEdges p t).2.2.1
  · exact fun p t ↦ (hEdges p t).2.2.2.2.2.1
  · exact fun p t ↦ (hEdges p t).2.2.2.2.2.2

end RegularBallSharedChordData
end LeanGeometry.Ilmanen1995

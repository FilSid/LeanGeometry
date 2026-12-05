module

public import LeanGeometry.Ilmanen1995.RegularBallCorePanelPairing
public import LeanGeometry.Ilmanen1995.RegularBallMaterialPanelSeams
public import LeanGeometry.Ilmanen1995.NativeCoreFrontierFanPath

/-! # Literal material readout of the matched inner panel edge -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open AffineMap Function Geometry Set Topology
open scoped unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Q" => Schoenflies.Plane
local notation "S¹" => AddCircle (1 : ℝ)
local notation "Δ" => standardCoordinateTriangle

variable {M E : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)
  (f : ConnectedComponents ↥U)

/-- The panel and the inner chord child have the same three actual
labels, with the visit and original subdivision stored as a pair
rather than as nested dependent indices. -/
@[expose] public def panelInnerChildEquiv : d.Panel f ≃ d.CommonInnerChild f where
  toFun i := ⟨(i.1,i.2.1),i.2.2⟩
  invFun c := ⟨c.1.1,c.1.2,c.2⟩
  left_inv := by rintro ⟨i,j,r⟩; rfl
  right_inv := by rintro ⟨⟨i,j⟩,r⟩; rfl

/-- At every parameter the actual straight inner panel path is the
ring point of the same lifted material annulus. -/
public theorem panelInnerChild_eq_ring [T2Space M] (i : d.Panel f) (t : I) :
    let C := d.C f
    let e := d.panelInnerChildEquiv f i
    let θ := d.panelInnerPhaseAt f i t.val
    lineMap (d.innerChildStart f e) (d.innerChildFinish f e) t.val =
      C.track.e.symm (θ,C.track.mesh.height θ) := by
  intro C e θ
  let v : Σ f, Fin (d.length f) × Fin k := ⟨f,(i.1,i.2.1)⟩
  let a := (d.nodes.inner v i.2.2.castSucc).val
  let b := (d.nodes.inner v i.2.2.succ).val
  let P := C.track.P i.1
  let s := C.track.η*(C.track.a-C.track.h)
  let x := (i.2.1.val : ℝ)/(k : ℝ)
  let y := ((i.2.1.val : ℝ)+1)/(k : ℝ)
  let q : ℝ →ᵃ[ℝ] ℂ := lineMap (P (x,s)) (P (y,s))
  obtain ⟨K,_,_,_,_,hEdges,_,L,_,_,hProj,_,_,hSides⟩ :=
    d.exists_refinedPanel_triangles v i.2.2
  have hP : F.chart f (L 0 (closedCoordinateTriangleSide 0 t)).project.val =
      (P ∘ K) (t.val,0) := hProj 0 (closedCoordinateTriangleSide 0 t)
  have hL : L 0 (closedCoordinateTriangleSide 0 t) = C.track.annulus (θ,1) := (hSides t).1
  have hE : (P ∘ K) (t.val,0) = lineMap (q a) (q b) t.val := (hEdges t.val t.property).1
  have hr := C.track.positive θ (1 : I) (by change (0:ℝ)<1; exact zero_lt_one)
  change complexToSchoenfliesPlane (F.chart f (C.track.annulus (θ,1)).project.val) =
    C.track.e.symm (θ,C.track.a-(1 : ℝ)*(C.track.a-C.track.mesh.height θ)) at hr
  have hHeight : C.track.a-(1 : ℝ)*(C.track.a-C.track.mesh.height θ) = C.track.mesh.height θ := by ring
  rw [← hL,hP,hE,hHeight] at hr
  have hMark (t : ℝ) : complexToSchoenfliesPlane (q t) = d.innerChord f (i.1,i.2.1) t :=
    (C.chord i.1 i.2.1).polygon_read t
  calc
    _ = lineMap (complexToSchoenfliesPlane (q a)) (complexToSchoenfliesPlane (q b)) t.val := by
      rw [hMark,hMark]
      rfl
    _ = complexToSchoenfliesPlane (lineMap (q a) (q b) t.val) :=
      (complexToSchoenfliesPlane.toLinearEquiv.toAffineEquiv.toAffineMap.apply_lineMap _ _ _).symm
    _ = _ := hr

/-- The same selected core-pairing theorem with the actual native panel
index. Its orientation and affine parameter are unchanged. -/
public theorem exists_nativePanelCoreChildEquiv
    {J : SimplicialComplex ℝ Plane} (hJ : J = transportMeshToCartesian coreCartesian (d.C f).K)
    {side : PlanarMeshFace J × Fin 3 ≃ (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J}
    {a b : MeshFrontierEdge J → Plane} (hEnds : ∀ e, e.val = {a e,b e})
    (B : NativeCoreMarkedSubdivision J side a b (coreCartesian '' d.nativeCorePhysicalMarks f)) :
    ∃ φ : d.Panel f ≃ (Σ e : MeshFrontierEdge J, Fin (B.count (.inr e))),
      ∃ reverse : d.Panel f → Bool, ∀ i (t : ℝ),
        let e := d.panelInnerChildEquiv f i
        coreCartesian (lineMap (d.innerChildStart f e) (d.innerChildFinish f e) t) =
          lineMap (a (φ i).1) (b (φ i).1)
            (lineMap (B.p (.inr (φ i).1) (φ i).2.castSucc)
              (B.p (.inr (φ i).1) (φ i).2.succ) (if reverse i then 1-t else t)) := by
  obtain ⟨φ,r,hr⟩ := d.exists_corePanelChildEquiv f hJ hEnds B
  exact ⟨(d.panelInnerChildEquiv f).trans φ,r ∘ d.panelInnerChildEquiv f,fun i t ↦ hr _ t⟩

/-- For the same native core subdivision and the actual annulus lifts,
a panel's entire inner edge is the same material curve as the outer
side of the selected core fan child. The local parameter is obtained
by composing the two explicit orientation reflections. -/
public theorem liftedPanelInner_eq_coreFan [T2Space M]
    {J : SimplicialComplex ℝ Plane}
    {side : PlanarMeshFace J × Fin 3 ≃ (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J}
    {a b : MeshFrontierEdge J → Plane}
    (B : NativeCoreMarkedSubdivision J side a b (coreCartesian '' d.nativeCorePhysicalMarks f))
    (w : Plane) (hx : 0 < w.1) (hy : 0 < w.2) (hxy : w.1+w.2 < 1)
    (φ : d.Panel f ≃ coreFanCollarChordIndex J B.count) (reverse : d.Panel f → Bool)
    (hMatch : ∀ i (t : ℝ),
      let e := d.panelInnerChildEquiv f i
      coreCartesian (lineMap (d.innerChildStart f e) (d.innerChildFinish f e) t) =
        lineMap (a (φ i).1) (b (φ i).1)
          (lineMap (B.p (.inr (φ i).1) (φ i).2.castSucc)
            (B.p (.inr (φ i).1) (φ i).2.succ) (if reverse i then 1-t else t)))
    (LC : coreFanFaceIndex J side B.count → Δ → MaterialCutOpen (F.finalFace f))
    (hRing : ∀ j z θ, LC j z = (d.C f).track.annulus (θ,1) ↔
      B.markedFanTriangleMap w j z.val =
        coreCartesian ((d.C f).track.e.symm (θ,(d.C f).track.mesh.height θ)))
    (LP : d.Panel f → Δ → MaterialCutOpen (F.finalFace f))
    (hBottom : ∀ i (t : I), LP i (closedCoordinateTriangleSide 0 t) =
      (d.C f).track.annulus (d.panelInnerPhaseAt f i t.val,1)) :
    ∀ i (t : I), LP i (closedCoordinateTriangleSide 0 t) =
      LC (B.frontierFanChild (φ i)) (closedCoordinateTriangleSide 1
        (shoreParameter (B.reverseBoundary (φ i).1) (shoreParameter (reverse i) t))) := by
  intro i t
  let g := φ i
  let s := shoreParameter (B.reverseBoundary g.1) (shoreParameter (reverse i) t)
  let θ := d.panelInnerPhaseAt f i t.val
  rw [hBottom]
  symm
  apply (hRing (B.frontierFanChild g) (closedCoordinateTriangleSide 1 s) θ).mpr
  change B.markedFanTriangleMap w (B.frontierFanChild g) (coordinateTriangleEdge 1 s.val) = _
  rw [B.frontierFanChild_outerPath w hx hy hxy g s.val]
  have hParam : (if B.reverseBoundary g.1 then 1-s.val else s.val) =
      if reverse i then 1-t.val else t.val := by
    cases hR : B.reverseBoundary g.1 <;> cases hP : reverse i <;>
      simp [s,shoreParameter,hR,hP,unitInterval.coe_symm_eq]
  rw [hParam]
  exact (hMatch i t.val).symm.trans (congrArg coreCartesian (d.panelInnerChild_eq_ring f i t))

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData

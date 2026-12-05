module

public import LeanGeometry.Ilmanen1995.RegularBallSynchronizedPolygons
public import LeanGeometry.Ilmanen1995.NativeChordPhaseNodes
import LeanGeometry.Ilmanen1995.NativeForwardPanelInjectivity

/-! # Common physical nodes from every actual core of a regular cut -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology Schoenflies
open scoped ContDiff unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Q" => Schoenflies.Plane
local notation "Plane" => ℝ × ℝ

/-- An actual cut face, with one triangulated core of the same material
annulus and the ordered readout of every native chord. -/
public structure MarkedNativeChordCore {M : Type*} [TopologicalSpace M]
    {U : Set M} {F : MaterialFaceSlitFamily U} {f : ConnectedComponents ↥U}
    (phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    {n : ℕ} (γ : Fin n → ℝ → ℂ) (k m : ℕ) where
  track : RegularBallCoordinateArrangement.NativeRefinedChordTrackData phase γ k m
  K : Geometry.SimplicialComplex ℝ Q
  finite : K.faces.Finite
  space : K.space = track.mesh.triangulation.space
  frontier : _root_.frontier K.space = track.mesh.polygon.carrier
  pure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3
  chord : ∀ (i : Fin n) (j : Fin k),
    @NativeChordMarkData n k m track.a track.η track.δ track.R track.h
      track.e track.mesh track.size track.P K i j

/-- The selected material collar supplies the same affine chord as
the planar triangulation, so its actual core vertices give the marks. -/
public theorem RegularBallCoordinateArrangement.NativeRefinedChordTrackData.exists_markedChordCore
    {M : Type*} [TopologicalSpace M] {U : Set M}
    {F : MaterialFaceSlitFamily U} {f : ConnectedComponents ↥U}
    {phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))}
    {n k m : ℕ} {γ : Fin n → ℝ → ℂ}
    (d : NativeRefinedChordTrackData phase γ k m) :
    ∃ C : MarkedNativeChordCore phase γ k m, C.track = d := by
  obtain ⟨K,hK,hSpace,hFrontier,hPure,hChord⟩ :=
    d.mesh.exists_nativeChordMarkData d.size d.step_pos.ne' d.target d.sample d.P d.signed d.chord
  exact ⟨⟨d,K,hK,hSpace,hFrontier,hPure,fun i j ↦ Classical.choice (hChord i j)⟩,rfl⟩

/-- For each face record the same marked native core and the projection
of its original visit. The shared physical nodes are formed across all
visits, independently of their local chord parameters. -/
public structure RegularBallSharedChordData {M E : Type*} [TopologicalSpace M]
    {U : Set M} (F : MaterialFaceSlitFamily U) (k : ℕ) (path : E → I → M) where
  fineness : 2 ≤ k
  length : ConnectedComponents ↥U → ℕ
  positive : ∀ f, 0 < length f
  phase : ∀ f, S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))
  readout : ∀ f, Fin (length f) → ℝ → ℂ
  readout_native : ∀ f (i : Fin (length f)) (t : I), readout f i t.val =
    F.chart f (phase f (materialVisitPhase i t.val)).val.project.val
  polygonSize : ConnectedComponents ↥U → ℕ
  C : ∀ f, MarkedNativeChordCore (phase f) (readout f) k (polygonSize f)
  dart : ∀ f, Fin (length f) → E × Bool
  forward_inj : ∀ f (i : Fin (length f)) (j : Fin k),
    let track := (C f).track
    let l := (j.val : ℝ)/(k : ℝ)
    let r := ((j.val : ℝ)+1)/(k : ℝ)
    InjOn (track.P i)
      {z | z.1 ∈ Icc l r ∧ z.2 ∈ Icc 0 (track.η*(track.a-track.mesh.height (materialVisitPhase i z.1)))}
  outer_readout : ∀ f (i : Fin (length f)) (j : Fin k) (t : I),
    let u := refinedUnitEdgeParameter j t
    ((C f).track.annulus (materialVisitPhase i u.val,0)).project.val =
      slitDirectedEdgePath path (dart f i) u
  nodes : SynchronizedChordNodes
    (fun v : Σ f, Fin (length f) × Fin k ↦ physicalRefinedEdge (dart v.1 v.2.1) v.2.2)
    (fun v : Σ f, Fin (length f) × Fin k ↦ (dart v.1 v.2.1).2)
    (fun v : Σ f, Fin (length f) × Fin k ↦ ((C v.1).chord v.2.1 v.2.2).phase)
    (fun v : Σ f, Fin (length f) × Fin k ↦ ((C v.1).chord v.2.1 v.2.2).nodes)

namespace RegularBallSharedChordData

variable {M E : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)

/-- The subdivided outside of an actual collar panel agrees pointwise
with the canonical affine physical child. Its material phase is
computed from the two pulled-back inner chord endpoints. -/
public theorem outer_child_readout (v : Σ f, Fin (d.length f) × Fin k)
    (j : Fin (d.nodes.count (physicalRefinedEdge (d.dart v.1 v.2.1) v.2.2))) (t : I) :
    let track := (d.C v.1).track
    let arc := (d.C v.1).chord v.2.1 v.2.2
    let l := arc.q (d.nodes.inner v j.castSucc).val
    let r := arc.q (d.nodes.inner v j.succ).val
    let b := (d.dart v.1 v.2.1).2
    let key := physicalRefinedEdge (d.dart v.1 v.2.1) v.2.2
    let i := if b then j.rev else j
    (track.annulus (materialVisitPhase v.2.1 (lineMap l r t.val),0)).project.val =
      path key.1 (refinedUnitEdgeParameter key.2
        (unitAffine (d.nodes.physical key i.castSucc) (d.nodes.physical key i.succ)
          (shoreParameter b t))) := by
  intro track arc l r b key i
  let u := unitAffine (d.nodes.localOuter v j.castSucc) (d.nodes.localOuter v j.succ) t
  have param_eq : (refinedUnitEdgeParameter v.2.2 u).val = lineMap l r t.val := by
    have hL := arc.phase_read (d.nodes.inner v j.castSucc)
    have hR := arc.phase_read (d.nodes.inner v j.succ)
    change (refinedUnitEdgeParameter v.2.2 (arc.phase (d.nodes.inner v j.castSucc))).val = l at hL
    change (refinedUnitEdgeParameter v.2.2 (arc.phase (d.nodes.inner v j.succ))).val = r at hR
    rw [show arc.phase (d.nodes.inner v j.castSucc) = d.nodes.localOuter v j.castSucc
      from d.nodes.phase_inner v j.castSucc] at hL
    rw [show arc.phase (d.nodes.inner v j.succ) = d.nodes.localOuter v j.succ
      from d.nodes.phase_inner v j.succ] at hR
    rw [← hL,← hR]
    simp only [u,refinedUnitEdgeParameter,unitAffine,lineMap_apply_module,smul_eq_mul]
    ring
  rw [← param_eq]
  have h := d.outer_readout v.1 v.2.1 v.2.2 u
  dsimp only at h
  rw [show track = (d.C v.1).track from rfl,h,
    slitDirectedEdgePath_refined_physical]
  exact congrArg (fun s ↦ path key.1 (refinedUnitEdgeParameter key.2 s))
    (d.nodes.localOuter_affine_physical v j t)

end RegularBallSharedChordData

/-- The genuine occurrences in each material cut-open face, retained
with the common marked chord data. The Boolean is the original starting
endpoint of the material visit. -/
public structure RegularBallSharedChordShoreLabels
    {M ι : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
    {α : ι → ℝ → M} {N : ι ⊕ F.Cut → ℕ} {q : ∀ i, Fin (N i+1) → ℝ}
    {k : ℕ} (d : RegularBallSharedChordData F k (materialSlitEdgePath (Sum.elim α F.path) q)) where
  count : ConnectedComponents ↥U → ℕ
  index : ∀ f, Fin (count f) ≃ F.RefinedBoundaryOpenShore α q f
  start : ∀ f, Fin (count f) → Bool
  next : ∀ f, Equiv.Perm (Fin (count f))
  boundary : ∀ f, SlitBoundaryOccurrence (next f) ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))
  order : ∀ f, Fin (d.length f) ≃ Fin (count f)
  single_cycle : ∀ f, Nat.card (EdgeSideOrbit (next f)) = 1
  continuation : ∀ f i, order f (finRotate (d.length f) i) = next f (order f i)
  boundary_readout : ∀ f i (t : I),
    ((boundary f) (slitBoundaryPoint (next f) i t)).val.project.val =
      slitDirectedEdgePath (materialSlitEdgePath (Sum.elim α F.path) q)
        ((index f i).1,start f i) t
  phase_readout : ∀ f i (t : I), d.phase f (materialVisitPhase i t.val) =
    boundary f (slitBoundaryPoint (next f) (order f i) t)
  dart_eq : ∀ f i, d.dart f i = ((index f (order f i)).1,start f (order f i))

namespace ProperImmersedSurfaceSlice

/-- The regular-cut arrangement and actual marked cores, with one
physical subdivision for every refined material edge. -/
@[expose] public def HasRegularBallCommonChordNodes
    {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) (r : ℝ) : Prop :=
    let L := S.position ⁻¹' Metric.sphere y r
    let K := ConnectedComponents ↥L
    Finite K ∧ ∃ (β : K → ℝ → ↥L) (N : K → ℕ),
      (∀ k, 0 < N k ∧ Continuous (β k) ∧ Periodic (β k) (N k : ℝ) ∧
        InjOn (β k) (Ioc 0 (N k : ℝ)) ∧ β k '' Ioc 0 (N k : ℝ) = ConnectedComponents.mk ⁻¹' {k}) ∧
      ∃ D : RegularBallCoordinateArrangement S y r,
        (∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target) ∧
        let U := S.position ⁻¹' Metric.ball y r \ D.graph
        Finite (ConnectedComponents ↥U) ∧
        ∃ (F : MaterialFaceSlitFamily U) (idx : ConnectedComponents ↥U → Fin D.n),
          (∀ f, F.chart f = materialComplexChart (S.charts (D.chartIndex (idx f)))) ∧
          (∀ f, PlanarCrosscutChainMinimizing
            (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f)) ∧
          let B : K ⊕ Fin D.n → Set M := Sum.elim
            (fun k ↦ (Subtype.val ∘ β k) '' Ioc 0 (N k : ℝ)) (fun i ↦ {x | D.score (some i) x = 0})
          let γ : K ⊕ Fin D.n → ℝ → M := Sum.elim (fun k ↦ Subtype.val ∘ β k) D.coordinateCirclePeriod
          let b : K ⊕ Fin D.n → ℝ := Sum.elim (fun k ↦ (N k : ℝ)) (fun _ ↦ 1)
          ∃ (n : K ⊕ Fin D.n → ℕ) (p : ∀ k, Fin (n k+1) → ℝ),
            MaterialPeriodicSubdivision γ (fun _ ↦ 0) b B n p ∧
            let O := Σ k, Fin (n k)
            let α := periodicGraphEdgePath γ p
            let Γ := Sum.elim α F.path
            ∃ (m : O ⊕ F.Cut → ℕ) (q : ∀ i, Fin (m i+1) → ℝ),
              MaterialIntervalSubdivision Γ (materialIntervalEndpointSet Γ) m q ∧
              (⋃ e : Σ i, Fin (m i), periodicGraphClosedEdge Γ q e) =
                (D.graph ∪ ⋃ d : F.Cut, F.path d '' Icc (0 : ℝ) 1) ∧
              ∃ k : ℕ, 1 < k ∧ Nonempty (RegularBallSharedChordData F k (materialSlitEdgePath Γ q))

/-- A regular cut with common physical chord nodes and its original
labeled material shore visits. -/
@[expose] public def HasRegularBallCommonChordNodesWithShoreLabels
    {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) (r : ℝ) : Prop :=
    let L := S.position ⁻¹' Metric.sphere y r
    let K := ConnectedComponents ↥L
    Finite K ∧ ∃ (β : K → ℝ → ↥L) (N : K → ℕ),
      (∀ k, 0 < N k ∧ Continuous (β k) ∧ Periodic (β k) (N k : ℝ) ∧
        InjOn (β k) (Ioc 0 (N k : ℝ)) ∧ β k '' Ioc 0 (N k : ℝ) = ConnectedComponents.mk ⁻¹' {k}) ∧
      ∃ D : RegularBallCoordinateArrangement S y r,
        (∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target) ∧
        let U := S.position ⁻¹' Metric.ball y r \ D.graph
        Finite (ConnectedComponents ↥U) ∧
        ∃ (F : MaterialFaceSlitFamily U) (idx : ConnectedComponents ↥U → Fin D.n),
          (∀ f, F.chart f = materialComplexChart (S.charts (D.chartIndex (idx f)))) ∧
          (∀ f, PlanarCrosscutChainMinimizing
            (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f)) ∧
          let B : K ⊕ Fin D.n → Set M := Sum.elim
            (fun k ↦ (Subtype.val ∘ β k) '' Ioc 0 (N k : ℝ)) (fun i ↦ {x | D.score (some i) x = 0})
          let γ : K ⊕ Fin D.n → ℝ → M := Sum.elim (fun k ↦ Subtype.val ∘ β k) D.coordinateCirclePeriod
          let b : K ⊕ Fin D.n → ℝ := Sum.elim (fun k ↦ (N k : ℝ)) (fun _ ↦ 1)
          ∃ (n : K ⊕ Fin D.n → ℕ) (p : ∀ k, Fin (n k+1) → ℝ),
            MaterialPeriodicSubdivision γ (fun _ ↦ 0) b B n p ∧
            let O := Σ k, Fin (n k)
            let α := periodicGraphEdgePath γ p
            let Γ := Sum.elim α F.path
            ∃ (m : O ⊕ F.Cut → ℕ) (q : ∀ i, Fin (m i+1) → ℝ),
              MaterialIntervalSubdivision Γ (materialIntervalEndpointSet Γ) m q ∧
              (⋃ e : Σ i, Fin (m i), periodicGraphClosedEdge Γ q e) =
                (D.graph ∪ ⋃ d : F.Cut, F.path d '' Icc (0 : ℝ) 1) ∧
              ∃ k : ℕ, 1 < k ∧
                ∃ d : RegularBallSharedChordData F k (materialSlitEdgePath Γ q),
                  Nonempty (RegularBallSharedChordShoreLabels d)

set_option maxHeartbeats 1800000 in
/-- A regular cut gives marked cores and actual physical subdivisions.
The vertices contributed from all appearances of a material edge are
merged once, then pulled back by the actual phase of every chord. -/
public theorem exists_common_chord_nodes_with_shore_labels_of_regular_ball
    {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) :
    HasRegularBallCommonChordNodesWithShoreLabels S y r := by
  unfold HasRegularBallCommonChordNodesWithShoreLabels
  intro L K
  have hAll := S.exists_synchronized_phase_polygons_of_regular_ball y hr hReg
  unfold HasSynchronizedRegularBallPhasePolygons at hAll
  obtain ⟨hK,β,N,hTrace,D,hC2,hF,F,idx,hCharts,hMin,n,p,hGraph,m,q,hEdge,hCarrier,
    coarse,hCoarse,hFaces⟩ := hAll
  let : Finite K := hK
  let : Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) := hF
  refine ⟨hK,β,N,hTrace,D,hC2,hF,F,idx,hCharts,hMin,n,p,hGraph,m,q,hEdge,hCarrier,?_⟩
  choose count index start next H hRead hOne visits hVisits order phase hNext hPhase track
    cutoff mOld hCutoff hSize hTrack hOuter hPoly hNative using hFaces
  have hU : IsOpen (S.position ⁻¹' Metric.ball y r \ D.graph) :=
    (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hFaceOpen (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) :
      IsOpen (F.finalFace f) := by
    rw [← F.prefixFace_length f]
    exact F.isOpen_prefixFace f hU _
  have hReadout (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) :=
    (hPoly f).exists_native_refinedChordTracks_withSamples (hVisits f) (hFaceOpen f) fun i t ↦
      (hTrack f i t).trans (congrArg
        (fun b : ↥(MaterialCutOpen.boundary (F.finalFace f)) ↦ F.chart f b.val.project.val)
        (hPhase f i t).symm)
  choose chordCutoff hChords using hReadout
  classical
  let _ : Fintype (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) := Fintype.ofFinite _
  let k := Finset.univ.sup chordCutoff + 2
  have hk (f) : chordCutoff f ≤ k :=
    (Finset.le_sup (f := chordCutoff) (Finset.mem_univ f)).trans (Nat.le_add_right _ _)
  have hk' : 1 < k := by dsimp [k]; omega
  have hCores f : ∃ mc, Nonempty (MarkedNativeChordCore (phase f) (track f) k mc) := by
    obtain ⟨mc,⟨d⟩⟩ := hChords f k (hk f) ((by decide : 0 < 1).trans hk')
    obtain ⟨C,_⟩ := d.exists_markedChordCore
    exact ⟨mc,⟨C⟩⟩
  choose meshCount hC using hCores
  let C f := Classical.choice (hC f)
  let dart f (i : Fin (visits f)) := ((index f (order f i)).1,start f (order f i))
  let V := Σ f, Fin (visits f) × Fin k
  obtain ⟨nodes⟩ := exists_synchronizedChordNodes
    (fun v : V ↦ physicalRefinedEdge (dart v.1 v.2.1) v.2.2)
    (fun v : V ↦ (dart v.1 v.2.1).2)
    (fun v : V ↦ ((C v.1).chord v.2.1 v.2.2).phase)
    (fun v : V ↦ ((C v.1).chord v.2.1 v.2.2).nodes)
    (fun v : V ↦ ((C v.1).chord v.2.1 v.2.2).nodes_finite)
  have hDart f (i : Fin (visits f)) (t : I) :
      (phase f (materialVisitPhase i t.val)).val.project.val = _ :=
    (congrArg (fun b : ↥(MaterialCutOpen.boundary (F.finalFace f)) ↦ b.val.project.val)
      (hPhase f i t)).trans (hRead f (order f i) t)
  have hNativeRead f (i : Fin (visits f)) (t : I) :
      track f i t.val = F.chart f (phase f (materialVisitPhase i t.val)).val.project.val :=
    (hTrack f i t).trans (congrArg
      (fun b : ↥(MaterialCutOpen.boundary (F.finalFace f)) ↦ F.chart f b.val.project.val)
      (hPhase f i t).symm)
  refine ⟨k,hk',⟨hk',visits,hVisits,phase,track,hNativeRead,meshCount,C,dart,?_,?_,nodes⟩,
    ⟨⟨count,index,start,next,H,order,hOne,hNext,hRead,hPhase,fun _ _ ↦ rfl⟩⟩⟩
  · intro f i j
    let d := (C f).track
    have hPZero (i : Fin (visits f)) (t : I) :
        d.P i (t.val,0) = F.chart f (phase f (materialVisitPhase i t.val)).val.project.val :=
      ((d.forward i).2.2 t).trans (hNativeRead f i t)
    exact RegularBallCoordinateArrangement.injective_native_closed_forwardPanel F f (hFaceOpen f) (phase f) hk'
      d.trim_pos d.step_pos d.e d.target d.P d.mesh d.annulus d.embedded.injective d.outer
      d.positive hPZero d.signed d.chord hEdge (dart f) (hDart f) i j
  · intro f i j t
    dsimp only
    rw [(C f).track.outer]
    exact hDart f i (refinedUnitEdgeParameter j t)

/-- Forgetting the retained labels yields the previous common chord
node interface on the same selected regular cut. -/
public theorem exists_common_chord_nodes_of_regular_ball
    {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) :
    HasRegularBallCommonChordNodes S y r := by
  unfold HasRegularBallCommonChordNodes
  intro L K
  have h := S.exists_common_chord_nodes_with_shore_labels_of_regular_ball y hr hReg
  unfold HasRegularBallCommonChordNodesWithShoreLabels at h
  obtain ⟨hK,β,N,hTrace,D,hC2,hF,F,idx,hCharts,hMin,n,p,hGraph,m,q,hEdge,hCarrier,k,hk,d,_⟩ := h
  exact ⟨hK,β,N,hTrace,D,hC2,hF,F,idx,hCharts,hMin,n,p,hGraph,m,q,hEdge,hCarrier,k,hk,⟨d⟩⟩

end ProperImmersedSurfaceSlice
end LeanGeometry.Ilmanen1995

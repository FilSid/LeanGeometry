module

public import LeanGeometry.Ilmanen1995.ActualPolygonChordTracks
public import LeanGeometry.Ilmanen1995.RegularBallPhaseMarkedSphereEdges
public import LeanGeometry.Ilmanen1995.CommonPolygonShoreSubdivision

/-! # Synchronized polygon meshes on actual regular material sections -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function Set Topology
open scoped ContDiff unitInterval

local notation "Plane" => ℝ × ℝ
local notation "S¹" => AddCircle (1 : ℝ)

set_option maxHeartbeats 1800000 in
/-- Every actual cut-open face uses one common multiplier of its
original visit count. The polygon retains the signed collar and the
forward material rectangles, and the outer parameter literally reads
the common physical subedge, including its endpoints. -/
@[expose] public def HasSynchronizedRegularBallPhasePolygons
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
              ∃ (multiplier : ℕ), 0 < multiplier ∧ ∀ f : ConnectedComponents ↥U,
                ∃ (k : ℕ) (index : Fin k ≃ F.RefinedBoundaryOpenShore α q f)
                  (start : Fin k → Bool) (next : Equiv.Perm (Fin k))
                  (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))),
                  (∀ i t, (H (slitBoundaryPoint next i t)).val.project.val =
                    slitDirectedEdgePath (materialSlitEdgePath Γ q) ((index i).1,start i) t) ∧
                  Nat.card (EdgeSideOrbit next) = 1 ∧
                  ∃ n : ℕ, 0 < n ∧ ∃ (order : Fin n ≃ Fin k)
                    (phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))),
                    (∀ i, order (finRotate n i) = next (order i)) ∧
                    (∀ i (t : I), phase ((((i.val : ℝ)+t.val)/(n : ℝ) : ℝ) : S¹) =
                      H (slitBoundaryPoint next (order i) t)) ∧
                    ∃ (track : Fin n → ℝ → ℂ) (m₀ m : ℕ), m₀+3 ≤ multiplier ∧ m+3 = n*multiplier ∧
                      (∀ i (t : I), track i t.val =
                        F.chart f (H (slitBoundaryPoint next (order i) t)).val.project.val) ∧
                      (∀ (i : Fin n) (j : Fin multiplier) (t : I),
                        (phase (((((finProdFinEquiv (i,j)).val : ℝ)+t.val) /
                          ((n*multiplier : ℕ) : ℝ) : ℝ) : S¹)).val.project.val =
                          slitDirectedEdgePath (materialSlitEdgePath Γ q)
                            ((index (order i)).1,start (order i)) (refinedUnitEdgeParameter j t)) ∧
                      RegularBallCoordinateArrangement.HasParametrizedPhasePolygonsFrom
                        F f phase track m₀ ∧
                      RegularBallCoordinateArrangement.HasNativeRefinedChordTracks phase track multiplier m


set_option maxHeartbeats 1800000 in
/-- From a regular radial material cut, choose one fineness for every
face, keeping the actual forward rectangles and the exact outer
parameters. No additional chart, boundary or collar is assumed. -/
public theorem exists_synchronized_phase_polygons_of_regular_ball
    {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) : HasSynchronizedRegularBallPhasePolygons S y r := by
  unfold HasSynchronizedRegularBallPhasePolygons
  intro L K
  obtain ⟨hK,β,N,hTrace,hPieces⟩ := S.exists_piecewiseC2_periodicSphereComponentTraces y hr hReg
  obtain ⟨D,hC2⟩ := S.exists_coordinateArrangement_of_regular_ball_with_C2_scores y r hReg
  obtain ⟨hF,F,idx,hCharts,hMin⟩ := D.exists_material_slit_family_with_chart_index hr
  let : Finite K := hK
  let : Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) := hF
  refine ⟨hK,β,N,hTrace,D,hC2,hF,F,idx,hCharts,hMin,?_⟩
  obtain ⟨n,p,graph,m,q,data,hCarrier,hFaces⟩ :=
    D.exists_commonBoundaryOccurrences_with_phaseMarked_sphereTraces F β N
      (D.chartIndex ∘ idx) hCharts hMin hr hC2 hTrace hPieces
  refine ⟨n,p,graph,m,q,data,hCarrier,?_⟩
  choose count index start next H hRead hOne hEdges using hFaces
  choose visits hVisits order phase hNext hPhase track cutoff hTrack hPoly using
    fun f ↦ D.exists_eventually_parametrizedPhasePolygons_of_regular_occurrences
      hr hC2 F (D.chartIndex ∘ idx) hCharts hMin f (J := Fin (count f)) (next f)
      (H f) (hOne f) (hEdges f)
  have hU : IsOpen (S.position ⁻¹' Metric.ball y r \ D.graph) :=
    (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hFaceOpen (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) :
      IsOpen (F.finalFace f) := by
    rw [← F.prefixFace_length f]
    exact F.isOpen_prefixFace f hU _
  have hReadout (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) :=
    (hPoly f).exists_native_refinedChordTracks (hVisits f) (hFaceOpen f) fun i t ↦
      (hTrack f i t).trans (congrArg
        (fun b : ↥(MaterialCutOpen.boundary (F.finalFace f)) ↦ F.chart f b.val.project.val)
        (hPhase f i t).symm)
  choose chordCutoff hChords using hReadout
  classical
  let _ : Fintype (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) := Fintype.ofFinite _
  let k := Finset.univ.sup (fun f ↦ max (cutoff f + 3) (chordCutoff f)) + 1
  have hk (f) : max (cutoff f + 3) (chordCutoff f) ≤ k :=
    (Finset.le_sup (f := fun f ↦ max (cutoff f+3) (chordCutoff f)) (Finset.mem_univ f)).trans
      (Nat.le_succ _)
  refine ⟨k,Nat.succ_pos _,fun f ↦ ?_⟩
  obtain ⟨m,hNative⟩ := hChords f k ((le_max_right _ _).trans (hk f)) (Nat.succ_pos _)
  have hSize : m+3 = visits f*k := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hm,_⟩ := hNative
    exact hm
  refine ⟨count f,index f,start f,next f,H f,hRead f,hOne f,visits f,hVisits f,
    order f,phase f,hNext f,hPhase f,track f,cutoff f,m,(le_max_left _ _).trans (hk f),
    hSize,hTrack f,?_,hPoly f,hNative⟩
  intro i j t
  have hPhaseEq := congrArg (fun a : ℝ ↦ (a : S¹)) (refinedUnitEdgeParameter_normalizedPhase i j t)
  rw [← hPhaseEq,hPhase f i (refinedUnitEdgeParameter j t)]
  exact hRead f (order f i) (refinedUnitEdgeParameter j t)

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

module

public import LeanGeometry.Ilmanen1995.RegularBallFinalPhysicalCollar
public import LeanGeometry.Ilmanen1995.SmoothPhysicalMaterialCollar
public import LeanGeometry.Ilmanen1995.PositiveCollarPlanarTrim
public import LeanGeometry.Ilmanen1995.SlitBoundaryNormalizedPhase
public import LeanGeometry.Ilmanen1995.CornerAffineCollarPhaseTransport

/-! # A smooth material direction on the positive band of an actual slit face -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Set Function Filter Topology Schoenflies
open scoped ContDiff unitInterval NNReal

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Plane" => ℝ × ℝ

/-- Data of a smooth material direction and its positive separating
band, including the affine longitudinal charts at all marked visits. -/
@[expose] public def HasSmoothPositiveBand
    {M : Type*} [TopologicalSpace M] {U : Set M} (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U)
    (phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))) (marks : Set S¹) : Prop :=
    let X := MaterialCutOpen (F.finalFace f)
    let V : Set X := {x | x.project.val ∈ F.finalFace f}
    let p (x : X) := F.chart f x.project.val
    let E := complexToSchoenfliesPlane
    ∃ v : S¹ → ℂ, Continuous v ∧
      (∀ b, IsStrictMaterialInward p V (phase b).val (v b)) ∧
      (∀ b, ∃ (K : ℝ≥0) (g : ℂ → ℂ), ContDiff ℝ ∞ g ∧ LipschitzWith K g ∧
        v =ᶠ[𝓝 b] fun x ↦ g (p (phase x).val)) ∧
      (∀ b ∈ marks, v =ᶠ[𝓝 b] fun _ ↦ v b) ∧
      ∃ η : I, 0 < η ∧ η < 1 ∧
        ∃ c : S¹ × I → X,
          IsClosedEmbedding c ∧ IsOpen (c '' ((univ : Set S¹) ×ˢ Iio (1 : I))) ∧
          (∀ b, c (b,0) = (phase b).val) ∧
          (∀ b t, p (c (b,t)) = p (phase b).val + (inwardDepth η t).val • v b) ∧
          (∀ b t, 0 < t → c (b,t) ∈ V) ∧
          ∀ (a : I), 0 < a → a < 1 →
          let K := (E ∘ p) '' (V \ c '' ((univ : Set S¹) ×ˢ Iio a))
          ∃ e : OpenPartialHomeomorph Schoenflies.Plane (S¹ × ℝ),
            e.target = (univ : Set S¹) ×ˢ Ioo (a.val-1) a.val ∧
            (∀ z ∈ e.target,
              e.symm z = E (p (phase z.1).val + (η.val*(a.val-z.2)) • v z.1)) ∧
            let Γ := range (fun b : S¹ ↦ e.symm (b,0))
            IsSeparating Γ ∧ K = closure (inside Γ) ∧ Γ = frontier K ∧
            e.symm '' ((univ : Set S¹) ×ˢ Ioo (a.val-1) 0) ⊆ inside Γ ∧
            (∃ q : X ≃ₜ K, ∀ b, (q (phase b).val).val = e.symm (b,0)) ∧
            ∀ (x h : ℝ), (x : S¹) ∈ marks → ((x : S¹),h) ∈ e.target →
              ∀ T : Set Schoenflies.Plane, IsOpen T → e.symm ((x : S¹),h) ∈ T →
                ∃ (W : Set Schoenflies.Plane) (q : Schoenflies.Plane → ℝ)
                  (L : Schoenflies.Plane →ᵃ[ℝ] ℝ) (k : ℝ → ℝ),
                  IsOpen W ∧ e.symm ((x : S¹),h) ∈ W ∧ W ⊆ T ∩ e.source ∧
                  EqOn (fun y ↦ (q y : S¹)) (fun y ↦ (e y).1) W ∧
                  q ∘ (fun t : ℝ ↦ e.symm ((t : S¹),h)) =ᶠ[𝓝 x] id ∧
                  EqOn q (k ∘ L) W ∧ ContinuousOn k (L '' W) ∧ StrictMonoOn k (L '' W) ∧
                  L.linear (E (v (x : S¹))) = 0

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

variable (hr : 0 ≤ r)
  (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
  (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
  (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
  (hMin : ∀ f, PlanarCrosscutChainMinimizing
    (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
      (F.representative f).val) (F.cuts f))
  (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))

include hr hC2 j hCharts hMin

set_option maxHeartbeats 900000 in
/-- An actual regular cut face has a band on both sides of any one of
its positive-depth sections. The section separates and bounds the
compact trim, and the collar starts at the original visits. At any
finite list of phase marks the direction can be kept literally
constant nearby, while elsewhere it still has a smooth material readout. -/
public theorem exists_finalFace_smooth_positive_band
    (phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    (marks : Set S¹) (hFinite : marks.Finite) :
    HasSmoothPositiveBand F f phase marks := by
  unfold HasSmoothPositiveBand
  intro X V p E
  let U := S.position ⁻¹' Metric.ball y r \ D.graph
  let A := F.finalFace f
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let : T2Space (MaterialCutOpen A) := MaterialCutOpen.t2Space
  have hLocal (x : ↥(closure A)) : ∃ ι : Type, Finite ι ∧
      Nonempty (MaterialCenteredBankFamily A x.val ι) :=
    D.exists_centered_finalFace_banks hr hC2 F j hCharts hMin f x.property
  let : CompactSpace (MaterialCutOpen A) :=
    MaterialCutOpen.compactSpace (D.isCompact_closure_finalFace F f) hLocal
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hA : IsOpen A := by
    change IsOpen (F.finalFace f)
    rw [← F.prefixFace_length f]
    exact F.isOpen_prefixFace f hU _
  have hV : IsOpen V := hA.preimage
    (continuous_subtype_val.comp MaterialCutOpen.continuous_project)
  have hSource : closure A ⊆ (F.chart f).source :=
    (closure_mono (sdiff_subset : A ⊆ connectedComponentIn U (F.representative f).val)).trans
      (F.closure_source f)
  have hp : Continuous p := (F.chart f).continuousOn.comp_continuous
    (continuous_subtype_val.comp MaterialCutOpen.continuous_project)
    (fun x ↦ hSource x.project.property)
  have hP : IsOpenEmbedding (fun x : V ↦ p x.val) := F.isOpenEmbedding_planarProject_interior f hA
  have hpI : InjOn p V := fun x hx z hz he ↦
    congrArg Subtype.val (hP.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨z,hz⟩) he)
  have hB : MaterialCutOpen.boundary A = Vᶜ := by
    rw [MaterialCutOpen.boundary_eq_compl_range_ofInterior hA,MaterialCutOpen.range_ofInterior hA]
  let P := phase.trans (Homeomorph.setCongr hB)
  have hNative (x : X) (hx : x ∉ V) : Nonempty (PhysicalBoundaryGraph p V x) :=
    D.exists_finalFace_physicalBoundaryGraph hr hC2 F j hCharts hMin f x (hB.symm ▸ hx)
  obtain ⟨w,hw,hStrict,hSmooth,hConstant,η,hη,hη₁,c,hC,hOpen,h0,hMove,hPos⟩ :=
    exists_smooth_physical_material_collar hp hV hpI hNative (P '' marks) (hFinite.image P)
  let v := w ∘ P
  have hv (b : S¹) : IsStrictMaterialInward p V (phase b).val (v b) := hStrict (P b)
  have hVS (b : S¹) : ∃ (K : ℝ≥0) (g : ℂ → ℂ), ContDiff ℝ ∞ g ∧ LipschitzWith K g ∧
      v =ᶠ[𝓝 b] fun x ↦ g (p (phase x).val) := by
    obtain ⟨K,g,hg,hL,hEq⟩ := hSmooth (P b)
    exact ⟨K,g,hg,hL,hEq.comp_tendsto (P.continuous.continuousAt (x := b))⟩
  have hVC (b : S¹) (hb : b ∈ marks) : v =ᶠ[𝓝 b] fun _ ↦ v b :=
    (hConstant (P b) (mem_image_of_mem _ hb)).comp_tendsto (P.continuous.continuousAt (x := b))
  let J : S¹ × I ≃ₜ ↥Vᶜ × I := P.prodCongr (Homeomorph.refl I)
  let C := c ∘ J
  have hCC : IsClosedEmbedding C := hC.comp J.isClosedEmbedding
  have hC0 (b : S¹) : C (b,0) = (phase b).val := h0 (P b)
  have hCMove (b : S¹) (t : I) :
      p (C (b,t)) = p (phase b).val + (inwardDepth η t).val • v b := hMove (P b) t
  have hCP (b : S¹) (t : I) (ht : 0 < t) : C (b,t) ∈ V := hPos (P b) t ht
  have hCO : IsOpen (C '' ((univ : Set S¹) ×ˢ Iio (1 : I))) := by
    change IsOpen ((c ∘ J) '' ((univ : Set S¹) ×ˢ Iio (1 : I)))
    have he : J '' ((univ : Set S¹) ×ˢ Iio (1 : I)) =
        (univ : Set ↥Vᶜ) ×ˢ Iio (1 : I) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨mem_univ _,hz.2⟩
      · intro hx
        exact ⟨(P.symm x.1,x.2),⟨mem_univ _,hx.2⟩,Prod.ext (P.apply_symm_apply x.1) rfl⟩
    rw [image_comp,he]
    exact hOpen
  have hCZ : range (fun b ↦ C (b,0)) = Vᶜ := by
    simp only [hC0,show (fun b ↦ (phase b).val) = Subtype.val ∘ phase from rfl,
      range_comp,phase.surjective.range_eq,image_univ,Subtype.range_coe]
    exact hB
  have hpA : p '' V = (F.chart f) '' A := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.project.val,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨MaterialCutOpen.ofInterior hA ⟨z,hz⟩,hz,rfl⟩
  have hbdy : MapsTo p Vᶜ (p '' V)ᶜ := by
    rw [hpA]
    rintro z hz ⟨x,hx,he⟩
    have he' : x = z.project.val := (F.chart f).injOn (hSource (subset_closure hx))
      (hSource z.project.property) he
    apply hz
    change z.project.val ∈ A
    rwa [← he']
  have hExt : IsConnected (p '' V)ᶜ := hpA.symm ▸
    (F.chart_image_finalFace f ▸ F.final_complement f)
  let : ConnectedSpace A := isConnected_iff_connectedSpace.mp (F.isConnected_finalFace f)
  have hInt : IsConnected V := by
    change IsConnected {x : MaterialCutOpen A | x.project.val ∈ A}
    rw [← MaterialCutOpen.range_ofInterior hA]
    exact isConnected_range (MaterialCutOpen.isOpenEmbedding_ofInterior hA).continuous
  refine ⟨v,hw.comp P.continuous,hv,hVS,hVC,η,hη,hη₁,C,hCC,hCO,hC0,hCMove,hCP,?_⟩
  intro a ha ha₁
  obtain ⟨e,hT,hRead,hSep,hK,hRim,hSide,q,hq⟩ :=
    exists_separating_positive_collar_band hV p hp hP hbdy hInt hExt C hCC hCZ hCO hCP ha ha₁
  have hPhaseTrack (z : S¹ × ℝ) (hz : z ∈ e.target) :
      e.symm z = E (p (phase z.1).val + (η.val*(a.val-z.2)) • v z.1) := by
    rw [hRead _ hz,hCMove]
    rw [hT] at hz
    change E (p (phase z.1).val + (η.val*(collarBandDepth a z.2).val) • v z.1) = _
    rw [collarBandDepth_val hz.2]
  refine ⟨e,hT,hPhaseTrack,hSep,hK,hRim,hSide,⟨q,?_⟩,?_⟩
  · intro b
    rw [← hC0 b]
    exact hq b
  · intro x h hx hs T hTO hXT
    obtain ⟨G⟩ := hNative (P (x : S¹)).val (P (x : S¹)).property
    exact G.exists_transport_affine_phase_readout_of_const_inward hp P w
      (hConstant _ (mem_image_of_mem P hx)) (hStrict _) E e
      (fun t ↦ η.val * (a.val-t)) hPhaseTrack hs hTO hXT

set_option maxHeartbeats 600000 in
/-- The actual occurrence circle produces the positive band with no
separately chosen phase. Each original directed edge retains its
unit parameter, and all genuine seams are included in the marks. -/
public theorem exists_finalFace_positive_band_of_single_occurrence
    {J : Type*} [Finite J] [TopologicalSpace J] [DiscreteTopology J]
    (next : Equiv.Perm J) (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    (hOne : Nat.card (EdgeSideOrbit next) = 1) :
    ∃ (n : ℕ), 0 < n ∧ ∃ index : Fin n ≃ J,
      ∃ phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)),
        (∀ i, index (finRotate n i) = next (index i)) ∧
        (∀ i (t : I), phase ((((i.val : ℝ) + t.val) / (n : ℝ) : ℝ) : S¹) =
          H (slitBoundaryPoint next (index i) t)) ∧
        HasSmoothPositiveBand F f phase (range (fun i : Fin n ↦ (((i.val : ℝ) / (n : ℝ) : ℝ) : S¹))) := by
  obtain ⟨n,hn,index,P,hNext,hRead⟩ := exists_normalized_singleBoundary_phase next hOne
  let phase := P.trans H
  refine ⟨n,hn,index,phase,hNext,?_,?_⟩
  · intro i t
    exact congrArg H (hRead i t)
  · exact D.exists_finalFace_smooth_positive_band hr hC2 F j hCharts hMin f phase _
      (finite_range _)

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

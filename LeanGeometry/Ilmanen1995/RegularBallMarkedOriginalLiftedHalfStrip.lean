module

public import LeanGeometry.Ilmanen1995.RegularBallCutOpenFace
public import LeanGeometry.Ilmanen1995.RegularBallCrossingLiftedHalfStrip
public import LeanGeometry.Ilmanen1995.ClosedBoundaryPushBoxes
import all LeanGeometry.Ilmanen1995.RegularBallOriginalBankBasis
import all LeanGeometry.Ilmanen1995.RegularBallCrossingLiftedHalfStrip

/-! # A lifted half-plane at a selected original-edge slit attachment -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Filter Function Set Topology
open scoped ContDiff unitInterval

local notation "Plane" => ℝ × ℝ
set_option quotPrecheck false in
local notation "Half" => ℝ × ↥(Ici (0 : ℝ))

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- The chosen lifted visit at an actual original-edge attachment has
half-plane coordinates. The negative boundary ray lies on the original
graph, and the positive boundary ray lies on the selected material slit.
The same physical quadrant chart gives the exact projection on the
entire open lifted window. -/
public theorem exists_cutOpen_final_originalAttachment_halfStrip
    (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) (j : ConnectedComponents ↥U → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (f : ConnectedComponents ↥U) (v : MaterialCutOpen (F.finalFace f))
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : v.project.val ∈ D.graph) (hProj : (F.chart f).symm z = v.project.val) :
    ∃ (e : OpenPartialHomeomorph Half (MaterialCutOpen (F.finalFace f)))
      (d : OpenPartialHomeomorph Plane Plane) (s : Bool),
      boundaryHalfPlaneOrigin ∈ e.source ∧ e boundaryHalfPlaneOrigin = v ∧
      (∀ q ∈ e.source, e q ∈ MaterialCutOpen.boundary (F.finalFace f) ↔ q.2.val = 0) ∧
      ∀ q ∈ e.source,
        (e q).project.val = (S.charts (j f)).symm (slitHalfEdgePatch d s
          (q.2.val + max q.1 0, q.2.val + max (-q.1) 0)) ∧
        (q.2.val = 0 → ((q.1 ≤ 0 → (e q).project.val ∈ D.graph) ∧
          (0 ≤ q.1 → (e q).project.val ∈ F.path ⟨f,k⟩ '' I))) := by
  classical
  let A := F.finalFace f
  let x := v.project.val
  let a := S.charts (j f)
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hA : IsOpen A := hU.connectedComponentIn.sdiff
    (isClosed_iUnion_of_finite fun k ↦ F.isClosed_closed_path ⟨f,k⟩)
  have hCS : closure (connectedComponentIn U (F.representative f).val) ⊆ a.source := by
    have h := F.closure_source f
    rwa [hCharts f, materialComplexChart_source] at h
  have hAS : A ⊆ a.source := sdiff_subset.trans (subset_closure.trans hCS)
  have hxS : x ∈ a.source := hCS (closure_mono (show A ⊆ _ from sdiff_subset) v.project.property)
  have hZ : z ∈ (F.chart f).target := by
    apply F.segment_target f k
    rcases hDir with h | h
    · rw [← h]; exact left_mem_segment ℝ _ _
    · rw [← h]; exact right_mem_segment ℝ _ _
  have hAx : a x = Complex.equivRealProdCLM z := by
    have h := (F.chart f).right_inv hZ
    rw [hProj,hCharts f] at h
    exact congrArg Complex.equivRealProdCLM h
  obtain ⟨d,δ,hδ,hp,hW,hWT,hBank,hDis,_,_,hCover,_,_,hSlit,_,hGraphRay,_,hCenter,hBox⟩ :=
    D.exists_C2_final_original_edge_slit_patches_with_box hr hC2 F f (j f) (hCharts f)
      (hMin f) k hDir (hProj.symm ▸ hGraph)
  let O (s : Bool) := slitHalfEdgePatch d s '' (Ioo 0 δ ×ˢ Ioo 0 δ)
  let W := d.symm '' centeredBox δ
  let c := d.symm.trans a.symm
  have hCoverA : W ∩ (a '' A) = O true ∪ O false := hCover
  let Bc : MaterialFaceLocalBanks (a '' A) (a x) Bool :=
    ⟨W,hW,hAx.symm ▸ hp,O,fun s ↦ (hBank s).1,fun s ↦ (hBank s).2.1,by
      intro s t hst
      cases s <;> cases t <;> first | exact (hst rfl).elim | exact hDis | exact hDis.symm,by
      rw [hCoverA]
      ext z
      simp only [mem_iUnion,mem_union]
      exact ⟨fun ⟨b,hb⟩ ↦ by cases b; exact Or.inr hb; exact Or.inl hb,
        fun h ↦ h.elim (fun hv ↦ ⟨true,hv⟩) (fun hv ↦ ⟨false,hv⟩)⟩⟩
  let B₀ := Bc.ofChart a hAS hxS hWT
  have hSource : centeredBox δ ⊆ c.source := by
    intro q hq
    exact ⟨hBox ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩,hWT (mem_image_of_mem _ hq)⟩
  have hWin : B₀.window = c '' centeredBox δ := by
    change a.symm '' (d.symm '' centeredBox δ) = _
    rw [image_image]
    rfl
  have hBanks (s : Bool) : B₀.bank s = c '' bankRect δ (some s) := by
    change a.symm '' O s = _
    rw [show O s = _ from slit_bank_rect d δ s,image_image]
    rfl
  have hZero : (0 : Plane) ∈ centeredBox δ := ⟨⟨neg_neg_of_pos hδ,hδ⟩,⟨neg_neg_of_pos hδ,hδ⟩⟩
  have hCx : c 0 = x := by
    change a.symm (d.symm 0) = x
    rw [hCenter,← hAx,a.left_inv hxS]
  obtain ⟨hApproach,hShrink⟩ := exists_stable_rectangular_window c.symm B₀ hδ hCx
    (hSource hZero) hWin some hBanks (fun s ↦ (bankRect_subset hδ _).trans hSource)
  let B : MaterialCenteredBankFamily A x Bool := ⟨B₀,hApproach,hShrink⟩
  let s := (MaterialBankGerm.equivBank B).symm v.side
  have hSide : v.side = MaterialBankGerm.ofBank B s := by
    simpa only [MaterialBankGerm.equivBank_apply] using ((MaterialBankGerm.equivBank B).apply_symm_apply v.side).symm
  have hBank' : B.banks.bank s = c '' (crossingOpenHalf δ true ×ˢ crossingOpenHalf δ s) := by
    rw [hBanks s]
    congr 1
    cases s <;> rfl
  have hLocal (v : ↥(closure A)) := D.exists_centered_finalFace_banks hr hC2 F j hCharts hMin f v.property
  obtain ⟨e,hTarget,hOrigin,hRead⟩ :=
    MaterialCutOpen.exists_openHalfStrip_of_quadrant_bank B s c δ hδ true s hSource hWin hBank' hLocal
  have hLift (q : Half) (hq : q ∈ e.source) : e q ∈ MaterialCutOpen.lift B.banks.window (B.banks.bank s) :=
    hTarget ▸ e.map_source hq
  have hCenter' : e boundaryHalfPlaneOrigin = v := by
    obtain ⟨hY,_,h1,h2,_⟩ := hRead boundaryHalfPlaneOrigin hOrigin
    have hSign (t : Bool) (u : ℝ) : (if t then u else -u) = 0 ↔ u = 0 := by cases t <;> simp
    have h0 : c.symm (e boundaryHalfPlaneOrigin).project.val = 0 := by
      simp only [ite_true,boundaryHalfPlaneOrigin,max_self,zero_add] at h1
      simp only [boundaryHalfPlaneOrigin,neg_zero,max_self,zero_add] at h2
      exact Prod.ext h1 ((hSign _ _).mp h2)
    have hpj : (e boundaryHalfPlaneOrigin).project = v.project := Subtype.ext (hY.trans (h0 ▸ hCx))
    have hOn := (hLift boundaryHalfPlaneOrigin hOrigin).2
    generalize he : e boundaryHalfPlaneOrigin = g at hpj hOn ⊢
    rcases g with ⟨w,g⟩
    change w = v.project at hpj
    subst w
    exact congrArg (MaterialCutOpen.mk v.project)
      ((g.eq_of_isOn_centered_bank B s hOn).trans hSide.symm)
  refine ⟨e,d,s,hOrigin,hCenter',?_,?_⟩
  · intro q hq
    obtain ⟨hY,hW',h1,h2,hAxes⟩ := hRead q hq
    let w := c.symm (e q).project.val
    have hMembership : (e q).project.val ∈ A ↔ w ∈ crossingOpenHalf δ true ×ˢ crossingOpenHalf δ s := by
      constructor
      · intro hz
        have hbank : (e q).project.val ∈ B.banks.bank s :=
          B.banks.closure_bank_inter_window_face s ▸
            ⟨MaterialBankGerm.mem_closure_of_isOn (hLift q hq).2,(hLift q hq).1,hz⟩
        rw [hBank'] at hbank
        obtain ⟨u,hu,huq⟩ := hbank
        have hUS := hSource ((Set.prod_mono (crossingOpenHalf_subset hδ _) (crossingOpenHalf_subset hδ _)) hu)
        exact (c.injOn hUS (hSource hW') (huq.trans hY)).subst hu
      · intro hz
        have hbank : (e q).project.val ∈ B.banks.bank s := by
          rw [hBank',hY]
          exact mem_image_of_mem _ hz
        exact (B.banks.union_bank ▸ mem_iUnion.mpr ⟨s,hbank⟩ : (e q).project.val ∈ B.banks.window ∩ A).2
    change (e q).project.val ∈ frontier A ↔ _
    rw [hA.frontier_eq]
    change (e q).project.val ∈ closure A ∧ (e q).project.val ∉ A ↔ _
    rw [and_iff_right (e q).project.property,hMembership]
    constructor
    · intro h
      by_contra hne
      have hPos : 0 < q.2.val := lt_of_le_of_ne q.2.property (Ne.symm hne)
      apply h
      refine ⟨(mem_crossingOpenHalf_signed true).mpr ⟨?_,hW'.1.2⟩,
        (mem_crossingOpenHalf_signed s).mpr ⟨?_,?_⟩⟩
      · change 0 < w.1
        rw [show w.1 = q.2.val + max q.1 0 from h1]
        exact add_pos_of_pos_of_nonneg hPos (le_max_right _ _)
      · change 0 < (if s then w.2 else -w.2)
        rw [show (if s then w.2 else -w.2) = q.2.val + max (-q.1) 0 from h2]
        exact add_pos_of_pos_of_nonneg hPos (le_max_right _ _)
      · cases s
        · exact neg_lt.mp hW'.2.1
        · exact hW'.2.2
    · intro hz hIn
      rcases hAxes.mpr hz with h0 | h0
      · exact ((mem_crossingOpenHalf_signed true).mp hIn.1).1.ne' h0
      · exact ((mem_crossingOpenHalf_signed s).mp hIn.2).1.ne'
          (by change (if s then w.2 else -w.2) = 0; rw [show w.2 = 0 from h0]; simp)
  · intro q hq
    obtain ⟨hY,hW',h1,h2,_⟩ := hRead q hq
    let w := c.symm (e q).project.val
    have h1' : w.1 = q.2.val + max q.1 0 := h1
    have h2' : w.2 = if s then q.2.val + max (-q.1) 0 else -(q.2.val + max (-q.1) 0) := by
      change (if s then w.2 else -w.2) = _ at h2
      cases hs : s
      · simpa only [hs,Bool.false_eq_true,ite_false,neg_eq_iff_eq_neg] using h2
      · simpa only [hs,ite_true] using h2
    have hReadPair : w = (q.2.val + max q.1 0,
        if s then q.2.val + max (-q.1) 0 else -(q.2.val + max (-q.1) 0)) :=
      Prod.ext h1' h2'
    refine ⟨hY.trans (congrArg c hReadPair),fun hq0 ↦ ⟨?_,?_⟩⟩
    · intro hu
      have hw₁ : w.1 = 0 := by rw [h1',hq0,max_eq_right hu,zero_add]
      have hs₂ : (if s then w.2 else -w.2) ∈ Icc 0 δ := by
        refine ⟨?_,?_⟩
        · rw [h2,hq0,zero_add]; exact le_max_right _ _
        · cases s
          · exact (neg_lt.mp hW'.2.1).le
          · exact hW'.2.2.le
      have he : (e q).project.val = a.symm
          (slitHalfEdgePatch d s (0,if s then w.2 else -w.2)) := by
        rw [hY]
        change a.symm (d.symm w) = _
        cases s <;> simp [slitHalfEdgePatch,← hw₁]
      exact he.symm ▸ hGraphRay s _ hs₂
    · intro hu
      have hw₂ : w.2 = 0 := by
        rw [h2',hq0,max_eq_right (neg_nonpos.mpr hu)]
        simp
      have hs₁ : w.1 ∈ Icc 0 δ := by
        have h0 : 0 ≤ w.1 := by rw [h1']; exact add_nonneg q.2.property (le_max_right _ _)
        exact ⟨h0,hW'.1.2.le⟩
      have he : (e q).project.val = a.symm (d.symm (w.1,0)) := by
        rw [hY]
        change a.symm (d.symm w) = _
        exact congrArg (a.symm ∘ d.symm) (Prod.ext rfl hw₂)
      exact he.symm ▸ hSlit ⟨d.symm (w.1,0),⟨(w.1,0),⟨hs₁,rfl⟩,rfl⟩,rfl⟩

/-- Every chosen lifted visit over a smooth original graph point hit by
one of this face's actual slits admits the native half-plane chart.
The slit-cut construction itself supplies the endpoint parameters. -/
public theorem exists_cutOpen_final_markedOriginal_halfStrip
    (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) (j : ConnectedComponents ↥U → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (f : ConnectedComponents ↥U) (v : MaterialCutOpen (F.finalFace f))
    (hGraph : v.project.val ∈ D.graph) (hHit : v.project.val ∈ F.closedFaceSlits f) :
    ∃ e : OpenPartialHomeomorph Half (MaterialCutOpen (F.finalFace f)),
      boundaryHalfPlaneOrigin ∈ e.source ∧ e boundaryHalfPlaneOrigin = v ∧
      ∀ q ∈ e.source, e q ∈ MaterialCutOpen.boundary (F.finalFace f) ↔ q.2.val = 0 := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp hHit
  obtain ⟨z,w,hDir,hProj⟩ := D.slit_hit_parameters F f k hk hGraph
  obtain ⟨e,_,_,hOrigin,hCenter,hBoundary,_⟩ :=
    D.exists_cutOpen_final_originalAttachment_halfStrip hr hC2 F j hCharts hMin f v k hDir hGraph hProj
  exact ⟨e,hOrigin,hCenter,hBoundary⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

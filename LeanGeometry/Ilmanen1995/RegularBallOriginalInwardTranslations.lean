module

public import LeanGeometry.Ilmanen1995.MaterialInwardScoreTranslations
public import LeanGeometry.Ilmanen1995.RegularBallUnmarkedEdgePatches
import all LeanGeometry.Ilmanen1995.RegularBallSlitEndpoints
import all LeanGeometry.Ilmanen1995.TransverseCornerCharts
public import LeanGeometry.Ilmanen1995.RegularBallFinalOriginalEdgePatches

/-! # Native affine inward directions at regular original material curves -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open AffineMap Filter Function Metric Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : ProperImmersedSurfaceSlice M E}
  {y : E} {r : ℝ} (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- At an actual smooth original point with no slit on the selected face,
a fixed affine direction in the original material chart moves all nearby
closed-side points strictly into that final face. The signed native score
increases by at least half the translation parameter. -/
public theorem exists_final_unmarked_original_inwardTranslation (hr : 0 ≤ r)
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (j : ℕ)
    (hChart : F.chart f = materialComplexChart (S.charts j))
    (i : Option (Fin D.n))
    (hC2 : ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    {x : M} (hx : x ∈ closure (connectedComponentIn U (F.representative f).val))
    (hi : D.score i x = 0) (hOnly : ∀ k, k ≠ i → D.score k x ≠ 0)
    (hNo : x ∉ F.closedFaceSlits f) :
    let c := F.chart f
    let g := D.signedComplexScore j (F.representative f).val i
    ∃ (v : ℂ) (b ε : ℝ), 0 < b ∧ 0 < ε ∧ fderiv ℝ g (c x) v = 1 ∧
      ball (c x) b ⊆ c.target ∧
      (∀ z ∈ ball (c x) b, c.symm z ∈ F.finalFace f ↔ 0 < g z) ∧
      ∀ z ∈ ball (c x) (b/2), ∀ t ∈ Ioc (0 : ℝ) ε,
        z+t • v ∈ ball (c x) b ∧ g z+t/2 ≤ g (z+t • v) ∧
        (0 ≤ g z → c.symm (z+t • v) ∈ F.finalFace f) := by
  intro c g
  let seed := (F.representative f).val
  have hxS : x ∈ c.source := F.closure_source f hx
  have hxj : x ∈ (S.charts j).source := by simpa only [c,hChart,materialComplexChart_source] using hxS
  obtain ⟨W,hWo,hxW,hWS,hFace⟩ := D.exists_local_face_iff_one_active_score
    hr (F.representative f).property hx j hxj i hi hOnly
  let Ω := c '' (W \ F.closedFaceSlits f)
  have hSub : W \ F.closedFaceSlits f ⊆ c.source := by
    simpa only [c,hChart,materialComplexChart_source] using sdiff_subset.trans hWS
  have hΩo : IsOpen Ω := c.isOpen_image_of_subset_source (hWo.sdiff (F.isClosed_closedFaceSlits f)) hSub
  have hxΩ : c x ∈ Ω := ⟨x,⟨hxW,hNo⟩,rfl⟩
  have hΩt : Ω ⊆ c.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact c.map_source (hSub hz)
  have hRead (z : ℂ) (hz : z ∈ Ω) : c.symm z ∈ F.finalFace f ↔ 0 < g z := by
    obtain ⟨q,hq,rfl⟩ := hz
    have hQS := hSub hq
    rw [c.left_inv hQS]
    have hG : g (c q) = D.faceScoreSide seed i * D.score i q := by
      change D.faceScoreSide seed i * D.score i ((materialComplexChart (S.charts j)).symm (c q)) = _
      rw [← hChart,c.left_inv hQS]
    rw [hG,← hFace q hq.1]
    exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hq.2⟩⟩
  have hcx : c x ∈ (materialComplexChart (S.charts j)).target := by
    simpa only [← hChart] using c.map_source hxS
  have hZero : D.complexScore j i (c x) = 0 := by
    change D.score i ((materialComplexChart (S.charts j)).symm (c x)) = 0
    rw [← hChart,c.left_inv hxS]
    exact hi
  have hReg : fderiv ℝ g (c x) ≠ 0 := D.fderiv_signedComplexScore_ne_zero j seed i hcx hZero
  obtain ⟨w,hw⟩ : ∃ w, fderiv ℝ g (c x) w ≠ 0 := by
    by_contra! h
    exact hReg (ContinuousLinearMap.ext h)
  let v : ℂ := (fderiv ℝ g (c x) w)⁻¹ • w
  have hv : fderiv ℝ g (c x) v = 1 := by
    dsimp only [v]
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hw]
  have hg : ContDiffOn ℝ 1 g Ω := (D.contDiffOn_signedComplexScore_of_atlas j seed i
    ((hC2.of_le (by decide)) : ContDiffOn ℝ 1 _ _)).mono (by simpa only [← hChart] using hΩt)
  obtain ⟨b,hb,ε,hε,hBall,hPush⟩ := exists_quantitative_score_translation hΩo hxΩ
    (fun _ : Unit ↦ g) (v := v) (fun _ ↦ hg) (fun _ ↦ by rw [hv]; exact zero_lt_one)
  refine ⟨v,b,ε,hb,hε,hv,hBall.trans hΩt,fun z hz ↦ hRead z (hBall hz),?_⟩
  intro z hz t ht
  obtain ⟨hz',hUp⟩ := hPush z hz t ⟨ht.1.le,ht.2⟩
  have hGe := hUp ()
  change g z + (fderiv ℝ g (c x) v / 2) * t ≤ g (z + t • v) at hGe
  have hGe' : g z+t/2 ≤ g (z+t • v) := by rw [hv] at hGe; linarith
  exact ⟨hz',hGe',fun h ↦ (hRead _ (hBall hz')).mpr (by linarith [ht.1])⟩

/-- At an actual minimizing slit attachment, the two open banks are the
positive native score with the two signs of a transverse linear scalar.
Each signed bank admits a fixed affine translation which increases both
its defining scores uniformly from nearby weak inequalities. -/
public theorem exists_final_originalAttachment_inwardTranslations (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (j : ℕ)
    (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph) :
    let a := S.charts j
    let p := Complex.equivRealProdCLM z
    ∃ (i : Option (Fin D.n)) (ℓ : Plane →L[ℝ] ℝ) (W : Set Plane),
      let g (u : Plane) := D.faceScoreSide (F.representative f).val i * D.score i (S.inverse j u)
      IsOpen W ∧ p ∈ W ∧ W ⊆ a.target ∧ g p = 0 ∧
      (∀ u ∈ W, a.symm u ∈ F.finalFace f ↔ 0 < g u ∧ ℓ u ≠ ℓ p) ∧
      (∀ shore : MaterialBankGerm (F.finalFace f) ((F.chart f).symm z),
        ∃! s : Bool, shore.IsOn {u | if s then ℓ p < ℓ (a u) else ℓ (a u) < ℓ p}) ∧
      ∀ s : Bool, ∃ (v : Plane) (b ε : ℝ),
        0 < b ∧ 0 < ε ∧ ball p b ⊆ W ∧ fderiv ℝ g p v = 1 ∧ ℓ v = (if s then 1 else -1) ∧
        ∀ u ∈ ball p (b/2), ∀ t ∈ Ioc (0 : ℝ) ε,
          u+t • v ∈ ball p b ∧ g u+t/2 ≤ g (u+t • v) ∧
          ((0 ≤ g u ∧ (if s then ℓ p ≤ ℓ u else ℓ u ≤ ℓ p)) →
            a.symm (u+t • v) ∈ F.finalFace f ∧
              (if s then ℓ p < ℓ (u+t • v) else ℓ (u+t • v) < ℓ p)) := by
  intro a p
  let L := Complex.equivRealProdCLM
  let x := (F.chart f).symm z
  let q := L w
  let C := connectedComponentIn U (F.representative f).val
  obtain ⟨i,V,hi,_,hVo,hxV,hVS,hFace,hInto⟩ :=
    D.exists_local_face_at_material_slit_endpoint hr F f j hChart hMin k hDir hGraph
  let K := ⋃ d : {d : Fin (F.cuts f).length // d ≠ k}, F.path ⟨f,d.val⟩ '' Icc (0 : ℝ) 1
  have hK : IsClosed K := isClosed_iUnion_of_finite fun d ↦ F.isClosed_closed_path ⟨f,d.val⟩
  have hxK : x ∉ K := by
    intro hm
    obtain ⟨d,hd⟩ := mem_iUnion.mp hm
    exact (D.material_original_endpoint_not_mem_other_closed_slit F f j hChart hMin k
      hDir hGraph d.val d.property) hd
  have hzT : z ∈ (materialComplexChart a).target := by
    change z ∈ (materialComplexChart (S.charts j)).target
    rw [← hChart]
    apply F.segment_target f k
    rcases hDir with h | h
    · rw [← h]; exact left_mem_segment ℝ _ _
    · rw [← h]; exact right_mem_segment ℝ _ _
  have hpT : p ∈ a.target := (mem_materialComplexChart_target_iff a z).1 hzT
  have hpX : a.symm p = x := by
    change (materialComplexChart (S.charts j)).symm z = (F.chart f).symm z
    rw [hChart]
  let g (u : Plane) := D.faceScoreSide (F.representative f).val i * D.score i (S.inverse j u)
  have hg : ContDiffOn ℝ 2 g a.target := contDiffOn_const.mul (hC2 i j)
  have hEq : D.signedComplexScore j (F.representative f).val i =ᶠ[𝓝 z] g ∘ L := by
    filter_upwards [(materialComplexChart a).open_target.mem_nhds hzT] with t ht
    have ht' := (mem_materialComplexChart_target_iff a t).1 ht
    change D.faceScoreSide (F.representative f).val i * D.score i (a.symm (L t)) =
      D.faceScoreSide (F.representative f).val i * D.score i (S.inverse j (L t))
    rw [S.inverse_eq j ht']
  have hgD := ((hg.contDiffAt (a.open_target.mem_nhds hpT)).differentiableAt (by decide)).hasFDerivAt
  have hDer := hEq.fderiv_eq.trans ((hgD.comp z L.toContinuousLinearMap.hasFDerivAt).fderiv)
  rw [hDer,ContinuousLinearMap.comp_apply,map_sub] at hInto
  have hpq : p ≠ q := by
    intro he
    have hn : 0 < fderiv ℝ g p (q-p) := hInto
    rw [he,sub_self,map_zero] at hn
    exact (lt_irrefl 0) hn
  let Ω := (a '' (V \ K)) \ {q}
  have hVS' : V \ K ⊆ a.source := sdiff_subset.trans hVS
  have hΩo : IsOpen Ω := (a.isOpen_image_of_subset_source (hVo.sdiff hK) hVS').sdiff isClosed_singleton
  have hpΩ : p ∈ Ω := ⟨⟨x,⟨hxV,hxK⟩,hpX ▸ a.right_inv hpT⟩,hpq⟩
  have hΩT : Ω ⊆ a.target := by
    rintro _ ⟨⟨u,hu,rfl⟩,_⟩
    exact a.map_source (hVS' hu)
  have hg0 : g p = 0 := by
    change D.faceScoreSide (F.representative f).val i * D.score i (S.inverse j p) = 0
    rw [S.inverse_eq j hpT,hpX,hi,mul_zero]
  obtain ⟨W,ℓ,hWO,hpW,hWΩ,hReg,hTrace⟩ := exists_scalar_level_of_transverse_straight_slit
    hΩo (hg.mono hΩT) hpΩ hInto
  have hWTarget := hWΩ.trans hΩT
  have hSlit (u : Plane) (hu : u ∈ W) : a.symm u ∈ F.path ⟨f,k⟩ '' Icc (0 : ℝ) 1 ↔
      u ∈ segment ℝ p q := by
    have hSeg : segment ℝ z w = segment ℝ ((F.cuts f)[k.val]).1 ((F.cuts f)[k.val]).2 := by
      rcases hDir with h | h
      · rw [← h]
      · rw [← h]; exact segment_symm ℝ _ _
    have hA : a '' (F.path ⟨f,k⟩ '' Icc (0 : ℝ) 1) = segment ℝ p q := by
      have hImage : L '' (segment ℝ z w) = segment ℝ p q :=
        image_segment ℝ L.toLinearEquiv.toLinearMap.toAffineMap z w
      rw [F.image_closed_path,← hSeg,image_image,← hImage]
      apply EqOn.image_eq
      intro v hv
      have hvT : v ∈ (materialComplexChart a).target := by
        change v ∈ (materialComplexChart (S.charts j)).target
        rw [← hChart]
        exact F.segment_target f k (hSeg ▸ hv)
      change a ((F.chart f).symm v) = L v
      rw [hChart]
      exact a.right_inv ((mem_materialComplexChart_target_iff a v).1 hvT)
    rw [← hA]
    refine ⟨fun h ↦ ⟨_,h,a.right_inv (hWTarget hu)⟩,?_⟩
    rintro ⟨v,hv,he⟩
    have hvS : v ∈ a.source := by
      have h := F.closure_source f (F.closed_path_subset_face_closure ⟨f,k⟩ hv)
      rwa [hChart,materialComplexChart_source] at h
    rwa [← he,a.left_inv hvS]
  have hRead (u : Plane) (hu : u ∈ W) : a.symm u ∈ F.finalFace f ↔ 0 < g u ∧ ℓ u ≠ ℓ p := by
    have hPhys : a.symm u ∈ V \ K := by
      obtain ⟨v,hv,he⟩ := (hWΩ hu).1
      rw [← he,a.left_inv (hVS' hv)]
      exact hv
    have hG : g u = D.faceScoreSide (F.representative f).val i * D.score i (a.symm u) := by
      change D.faceScoreSide (F.representative f).val i * D.score i (S.inverse j u) = _
      rw [S.inverse_eq j (hWTarget hu)]
    have hC : a.symm u ∈ C ↔ 0 < g u := hG ▸ hFace _ hPhys.1
    have hTraceU : u ∈ openSegment ℝ p q ↔ g p < g u ∧ ℓ u = ℓ p := hTrace u hu
    have hSegment : 0 < g u → (u ∈ segment ℝ p q ↔ u ∈ openSegment ℝ p q) := by
      intro hgPos
      refine ⟨?_,fun h ↦ openSegment_subset_segment ℝ p q h⟩
      rw [segment_eq_image_lineMap,openSegment_eq_image_lineMap]
      rintro ⟨t,ht,rfl⟩
      refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,rfl⟩
      · intro he
        rw [← he,lineMap_apply_zero,hg0] at hgPos
        exact (lt_irrefl 0) hgPos
      · intro he
        exact (hWΩ hu).2 (he ▸ lineMap_apply_one p q)
    have hSlitRead (h : 0 < g u) : a.symm u ∈ F.path ⟨f,k⟩ '' Icc (0 : ℝ) 1 ↔ ℓ u = ℓ p := by
      rw [hSlit _ hu,hSegment h,hTraceU,hg0,and_iff_right h]
    constructor
    · intro h
      have hPos := hC.mp h.1
      exact ⟨hPos,fun he ↦ h.2 (mem_iUnion.mpr ⟨k,(hSlitRead hPos).mpr he⟩)⟩
    · rintro ⟨hPos,hℓ⟩
      refine ⟨hC.mpr hPos,?_⟩
      intro h
      obtain ⟨l,hl⟩ := mem_iUnion.mp h
      by_cases he : l = k
      · exact hℓ ((hSlitRead hPos).mp (he ▸ hl))
      · exact hPhys.2 (mem_iUnion.mpr ⟨⟨l,he⟩,hl⟩)
  refine ⟨i,ℓ,W,hWO,hpW,hWTarget,hg0,hRead,?_,?_⟩
  · intro shore
    let Y := a.symm '' W
    have hYO : IsOpen Y := a.symm.isOpen_image_of_subset_source hWO hWTarget
    have hxY : x ∈ Y := ⟨p,hpW,hpX⟩
    have hYS : Y ⊆ a.source := by
      rintro _ ⟨u,hu,rfl⟩
      exact a.map_target (hWTarget hu)
    let h (u : M) := ℓ (a u) - ℓ p
    have hCont : ContinuousOn h Y :=
      (ℓ.continuous.comp_continuousOn (a.continuousOn.mono hYS)).sub continuousOn_const
    have hAvoid : shore.IsOn {u | h u ≠ 0} := by
      apply MaterialBankGerm.isOn_mono
        ((MaterialBankGerm.isOn_inter_nhds_iff (hYO.mem_nhds hxY)).mpr shore.isOn_face)
      rintro u ⟨huA,v,hv,rfl⟩
      change ℓ (a (a.symm v)) - ℓ p ≠ 0
      rw [a.right_inv (hWTarget hv)]
      exact sub_ne_zero.mpr ((hRead v hv).mp huA).2
    simpa only [h,sub_pos,sub_neg] using shore.existsUnique_isOn_scalarSign hYO hxY hCont hAvoid
  intro s
  obtain ⟨D₀,hD₀⟩ := invertible_prod_of_linearIndependent (by simp [Module.finrank_prod]) hReg
  let v := D₀.symm (1,if s then 1 else -1)
  have hVEq : (fderiv ℝ g p v,ℓ v) = (1,if s then 1 else -1) := by
    change ((fderiv ℝ g p).prod ℓ) v = _
    rw [← hD₀]
    exact D₀.apply_symm_apply _
  have hv : fderiv ℝ g p v = 1 := congrArg Prod.fst hVEq
  have hℓ : ℓ v = (if s then 1 else -1) := congrArg Prod.snd hVEq
  obtain ⟨b,hb,ε,hε,hBall,hPush⟩ := exists_quantitative_score_translation hWO hpW
    (fun _ : Unit ↦ g) (v := v) (fun _ ↦ (hg.mono hWTarget).of_le (by decide)) (fun _ ↦ by rw [hv]; norm_num)
  refine ⟨v,b,ε,hb,hε,hBall,hv,hℓ,?_⟩
  intro u hu t ht
  obtain ⟨hu',hU⟩ := hPush u hu t ⟨ht.1.le,ht.2⟩
  have hGe := hU ()
  change g u + (fderiv ℝ g p v / 2) * t ≤ g (u+t • v) at hGe
  rw [hv] at hGe
  have hShift : ℓ (u+t • v) = ℓ u+t*(if s then 1 else -1) := by
    rw [map_add,map_smul,smul_eq_mul,hℓ]
  refine ⟨hu',by linarith,?_⟩
  rintro ⟨hgU,hℓU⟩
  have hgPos : 0 < g (u+t • v) := by linarith [ht.1]
  have hSL : if s then ℓ p < ℓ (u+t • v) else ℓ (u+t • v) < ℓ p := by
    rw [hShift]
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,mul_one,mul_neg] at * <;> linarith [ht.1]
  have hNe : ℓ (u+t • v) ≠ ℓ p := by
    cases s
    · exact hSL.ne
    · exact hSL.ne'
  exact ⟨(hRead _ (hBall hu')).mpr ⟨hgPos,hNe⟩,hSL⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

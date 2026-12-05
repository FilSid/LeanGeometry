module

public import LeanGeometry.Ilmanen1995.RegularBallOriginalEdgePatches
import Mathlib.Order.Filter.Finite

/-! # Final same-face banks at an actual original graph attachment -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1

private theorem one_sided_closed_patches
    {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {p q : Plane} (hp : p ∈ U) (hIn : 0 < fderiv ℝ f p (q-p)) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (δ : ℝ), 0 < δ ∧
      let Q := Icc 0 δ ×ˢ Icc 0 δ
      let O := fun s ↦ slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ)
      let B := fun s ↦ slitHalfEdgePatch e s '' Q
      let W := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
      let T := e.symm '' (Icc 0 δ ×ˢ ({0} : Set ℝ))
      p ∈ W ∧ IsOpen W ∧ W ⊆ U ∧ (∀ s, B s ⊆ U) ∧
      (∀ s, IsOpen (O s) ∧ IsConnected (O s) ∧
        IsClosedEmbedding (fun t : Q ↦ slitHalfEdgePatch e s t.val) ∧
        ContDiffOn ℝ 2 (slitHalfEdgePatch e s) Q ∧
        (∀ t ∈ Q, Bijective (fderiv ℝ (slitHalfEdgePatch e s) t)) ∧
        closure (O s) = B s) ∧
      Disjoint (O true) (O false) ∧ B true ∩ B false = T ∧
      ({z ∈ W | f p < f z} \ openSegment ℝ p q) = O true ∪ O false ∧
      T ⊆ segment ℝ p q ∧
      (∀ t ∈ Icc 0 δ, slitHalfEdgePatch e true (t,0) = slitHalfEdgePatch e false (t,0)) ∧
      (∀ s t, t ∈ Icc 0 δ → f (slitHalfEdgePatch e s (0,t)) = f p) ∧
      (∀ s, slitHalfEdgePatch e s (0,0) = p) ∧
      e.symm 0 = p ∧ Icc (-δ) δ ×ˢ Icc (-δ) δ ⊆ e.target := by
  obtain ⟨V,g,hV,hpV,hVU,hI,hTrace⟩ := exists_scalar_level_of_transverse_straight_slit hU hf hp hIn
  have hIndep : LinearIndependent ℝ ![fderiv ℝ f p, fderiv ℝ g p] := by
    rw [g.hasFDerivAt.fderiv]
    exact hI
  have hDim : Module.finrank ℝ Plane = 2 := by simp [Module.finrank_prod]
  obtain ⟨e,r,hr,hpS,hSV,hT,hp0,hEq,he,heInv⟩ :=
    exists_rectangular_chart_of_independent_scalar_differentials hDim (by simp) hV hpV
      (hf.mono hVU) g.contDiff.contDiffOn hIndep
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := half_lt_self hr
  let Q := Icc 0 δ ×ˢ Icc 0 δ
  let W0 := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  let W := e.symm '' W0
  let O := fun s ↦ slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ)
  let B := fun s ↦ slitHalfEdgePatch e s '' Q
  let T := e.symm '' (Icc 0 δ ×ˢ ({0} : Set ℝ))
  have hIT : Icc (-δ) δ ⊆ Ioo (-r) r :=
    fun _ h ↦ ⟨(neg_lt_neg hδr).trans_le h.1,h.2.trans_lt hδr⟩
  have hCT : Icc (-δ) δ ×ˢ Icc (-δ) δ ⊆ e.target := hT.symm ▸ Set.prod_mono hIT hIT
  have hWT : W0 ⊆ e.target := (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hCT
  have hPos : Icc 0 δ ⊆ Icc (-δ) δ :=
    fun _ h ↦ ⟨(neg_nonpos.mpr hδ.le).trans h.1,h.2⟩
  have hBox : Icc 0 δ ×ˢ Icc (-δ) δ ⊆ e.target := (Set.prod_mono hPos (Subset.refl _)).trans hCT
  have hOpenBox : Ioo 0 δ ×ˢ Ioo (-δ) δ ⊆ e.target :=
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hBox
  have hReflect (s : Bool) (t : Plane) (ht : t ∈ Q) :
      (t.1, if s then t.2 else -t.2) ∈ e.target := by
    apply hBox
    refine ⟨ht.1,?_⟩
    cases s
    · exact ⟨neg_le_neg ht.2.2,(neg_nonpos.mpr ht.2.1).trans hδ.le⟩
    · exact hPos ht.2
  have hCenter : e.symm 0 = p := by rw [← hp0,e.left_inv hpS]
  have hP0 : (0 : Plane) ∈ W0 :=
    ⟨⟨neg_neg_of_pos hδ,hδ⟩,⟨neg_neg_of_pos hδ,hδ⟩⟩
  have hCoord (t : Plane) (ht : t ∈ e.target) :
      t = (f (e.symm t) - f p, g (e.symm t) - g p) :=
    (e.right_inv ht).symm.trans (hEq (e.map_target ht))
  have hOnV (a : Plane) (ha : a ∈ W) : a ∈ V := by
    obtain ⟨t,ht,rfl⟩ := ha
    exact hSV (e.map_target (hWT ht))
  obtain ⟨hOpen,hDis,hUnion⟩ := slitHalfEdgePatches_open_complement e hδ hδ hOpenBox
  obtain ⟨hInter,hSeam⟩ := slitHalfEdgePatches_closed_intersection e hδ.le hBox
  refine ⟨e,δ,hδ,⟨0,hP0,hCenter⟩,e.isOpen_image_symm_of_subset_target
    (isOpen_Ioo.prod isOpen_Ioo) hWT,fun a ha ↦ hVU (hOnV a ha),?_,?_,
    hDis,hInter,?_,?_,fun t _ ↦ hSeam t,?_,?_,hCenter,hCT⟩
  · intro s
    rintro _ ⟨t,ht,rfl⟩
    exact hVU (hSV (e.map_target (hReflect s t ht)))
  · intro s
    obtain ⟨hDiff,_,hRank⟩ := contDiffOn_slitHalfEdgePatch e he heInv hδ.le hBox s
    exact ⟨(hOpen s).1,(hOpen s).2,isClosedEmbedding_slitHalfEdgePatch e hδ.le hBox s,
      hDiff,hRank,closure_slitHalfEdgePatch_image e hδ hδ hBox s⟩
  · rw [← hUnion]
    ext z
    constructor
    · rintro ⟨⟨⟨t,ht,rfl⟩,hF⟩,hNo⟩
      have hh := hCoord t (hWT ht)
      have h1 : 0 < t.1 := (congrArg Prod.fst hh).symm ▸ sub_pos.mpr hF
      refine ⟨t,⟨⟨⟨h1,ht.1.2⟩,ht.2⟩,?_⟩,rfl⟩
      intro hg0
      exact hNo ((hTrace _ (hSV (e.map_target (hWT ht)))).mpr
        ⟨hF,sub_eq_zero.mp ((congrArg Prod.snd hh).symm.trans hg0.2)⟩)
    · rintro ⟨t,⟨ht,hNo⟩,rfl⟩
      have htW : t ∈ W0 := ⟨⟨(neg_neg_of_pos hδ).trans ht.1.1,ht.1.2⟩,ht.2⟩
      have hh := hCoord t (hOpenBox ht)
      have hF : t.1 = f (e.symm t) - f p := congrArg Prod.fst hh
      refine ⟨⟨mem_image_of_mem e.symm htW,sub_pos.mp (hF ▸ ht.1.1)⟩,?_⟩
      intro h
      exact hNo ⟨ht.1,(congrArg Prod.snd hh).trans
        (sub_eq_zero.mpr ((hTrace _ (hSV (e.map_target (hOpenBox ht)))).mp h).2)⟩
  · rintro _ ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
    change u = 0 at hu
    subst u
    by_cases ht0 : t = 0
    · subst t
      exact hCenter.symm ▸ left_mem_segment ℝ p q
    have htT : (t,0) ∈ e.target := hBox ⟨ht,neg_nonpos.mpr hδ.le,hδ.le⟩
    have hh := hCoord (t,0) htT
    have hF : t = f (e.symm (t,0)) - f p := congrArg Prod.fst hh
    exact openSegment_subset_segment ℝ p q
      ((hTrace _ (hSV (e.map_target htT))).mpr
        ⟨sub_pos.mp (hF ▸ lt_of_le_of_ne ht.1 (Ne.symm ht0)),
         sub_eq_zero.mp (congrArg Prod.snd hh).symm⟩)
  · intro s t ht
    exact sub_eq_zero.mp ((congrArg Prod.fst (hCoord _ (hReflect s (0,t)
      ⟨⟨le_rfl,hδ.le⟩,ht⟩))).symm)
  · intro s
    change e.symm (0,0) = p at hCenter
    simpa only [slitHalfEdgePatch,neg_zero,ite_self] using hCenter

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

/-- A chosen original graph attachment misses the entire closed carriers
of the other cuts in the same original face. Their interiors lie in the
open face and their endpoints cannot reuse this attachment. -/
public theorem material_original_endpoint_not_mem_other_closed_slit
    (D : RegularBallCoordinateArrangement S y r)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
    (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val) (F.cuts f))
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph)
    (d : Fin (F.cuts f).length) (hd : d ≠ k) :
    (F.chart f).symm z ∉ F.path ⟨f,d⟩ '' I := by
  rintro ⟨t,ht,he⟩
  let v := (F.cuts f)[d.val]
  have hAtEndpoint (a b : ℂ) (hAB : (a,b) = v ∨ (b,a) = v)
      (hHere : (F.chart f).symm a = (F.chart f).symm z) : False := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact (D.material_slits_do_not_share_original_endpoint F f j hChart hMin h hAB hDir
        (hHere.symm ▸ hGraph)) hHere
    · exact (D.material_slits_do_not_share_original_endpoint F f j hChart hMin h hDir hAB hGraph)
        hHere.symm
  by_cases ht0 : t = 0
  · subst t
    apply hAtEndpoint v.1 v.2 (Or.inl (Prod.eta _))
    simpa only [MaterialFaceSlitFamily.path,lineMap_apply_zero] using he
  by_cases ht1 : t = 1
  · subst t
    apply hAtEndpoint v.2 v.1 (Or.inr (Prod.eta _))
    simpa only [MaterialFaceSlitFamily.path,lineMap_apply_one] using he
  exact (connectedComponentIn_subset _ _ (F.open_path_subset_face ⟨f,d⟩
    ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht1⟩,he⟩)).2 hGraph

/-- Two actual embedded C² squares at an original graph attachment.
After removing every same-face slit, their open images are exactly the
two local connected components. Both closed images avoid all other
same-face slits and meet exactly on a shared part of the chosen slit. -/
public theorem exists_C2_final_original_edge_slit_patches_with_box
    (D : RegularBallCoordinateArrangement S y r) (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
    (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val) (F.cuts f))
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (δ : ℝ), 0 < δ ∧
      let a := S.charts j
      let Q := Icc 0 δ ×ˢ Icc 0 δ
      let O := fun s ↦ slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ)
      let B := fun s ↦ slitHalfEdgePatch e s '' Q
      let W := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
      let T := e.symm '' (Icc 0 δ ×ˢ ({0} : Set ℝ))
      let C := connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val
      let C' := C \ ⋃ d : Fin (F.cuts f).length, F.path ⟨f,d⟩ '' I
      Complex.equivRealProdCLM z ∈ W ∧ IsOpen W ∧ W ⊆ a.target ∧
      (∀ s, IsOpen (O s) ∧ IsConnected (O s) ∧
        IsClosedEmbedding (fun t : Q ↦ slitHalfEdgePatch e s t.val) ∧
        ContDiffOn ℝ 2 (slitHalfEdgePatch e s) Q ∧
        (∀ t ∈ Q, Bijective (fderiv ℝ (slitHalfEdgePatch e s) t)) ∧
        closure (O s) = B s ∧ B s ⊆ a.target ∧
        Disjoint (B s) (a '' (⋃ d : {d : Fin (F.cuts f).length // d ≠ k},
          F.path ⟨f,d.val⟩ '' I))) ∧
      Disjoint (O true) (O false) ∧ B true ∩ B false = T ∧
      (a.symm '' B true) ∩ (a.symm '' B false) = a.symm '' T ∧
      W ∩ (a '' C') = O true ∪ O false ∧
      (∀ s x, x ∈ O s → connectedComponentIn (W ∩ (a '' C')) x = O s) ∧
      T ⊆ a '' (F.path ⟨f,k⟩ '' I) ∧ a.symm '' T ⊆ F.path ⟨f,k⟩ '' I ∧
      (∀ t ∈ Icc 0 δ, slitHalfEdgePatch e true (t,0) = slitHalfEdgePatch e false (t,0)) ∧
      (∀ s t, t ∈ Icc 0 δ → a.symm (slitHalfEdgePatch e s (0,t)) ∈ D.graph) ∧
      (∀ s, slitHalfEdgePatch e s (0,0) = Complex.equivRealProdCLM z) ∧
      e.symm 0 = Complex.equivRealProdCLM z ∧ Icc (-δ) δ ×ˢ Icc (-δ) δ ⊆ e.target := by
  let a := S.charts j
  let L := Complex.equivRealProdCLM
  let x := (F.chart f).symm z
  let seed := (F.representative f).val
  let C := connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed
  let excl := ⋃ d : {d : Fin (F.cuts f).length // d ≠ k}, F.path ⟨f,d.val⟩ '' I
  have hExclClosed : IsClosed excl := by
    apply isClosed_iUnion_of_finite
    intro d
    rw [image_eq_range]
    exact (F.embedding f d.val).isClosed_range
  have hExcl : x ∉ excl := by
    intro h
    obtain ⟨d,hd⟩ := mem_iUnion.mp h
    exact D.material_original_endpoint_not_mem_other_closed_slit F f j hChart hMin k
      hDir hGraph d.val d.property hd
  obtain ⟨i,V,hZero,_,hVo,hxV,hVS,hFace,hIn⟩ :=
    D.exists_local_face_at_material_slit_endpoint hr F f j hChart hMin k hDir hGraph
  let g (p : Plane) := D.faceScoreSide seed i * D.score i (S.inverse j p)
  let U := (a '' (V \ excl)) \ {L w}
  have hSubSource : V \ excl ⊆ a.source := sdiff_subset.trans hVS
  have hUT : U ⊆ a.target := by
    rintro _ ⟨⟨u,hu,rfl⟩,_⟩
    exact a.map_source (hSubSource hu)
  have hCSource : C ⊆ a.source := by
    have hh := F.closure_source f
    rw [hChart,materialComplexChart_source] at hh
    exact subset_closure.trans hh
  have hzC : z ∈ (materialComplexChart a).target := by
    rw [← hChart]
    apply F.segment_target f k
    rcases hDir with h | h
    · rw [← h]
      exact left_mem_segment ℝ _ _
    · rw [← h]
      exact right_mem_segment ℝ _ _
  have hzT := (mem_materialComplexChart_target_iff a z).1 hzC
  have hX : x = a.symm (L z) := by
    change (F.chart f).symm z = _
    rw [hChart]
    rfl
  have haX : a x = L z := by rw [hX,a.right_inv hzT]
  have hNE : L z ≠ L w := by
    intro h
    have hZW := L.injective h
    rw [hZW,sub_self,map_zero] at hIn
    exact (lt_irrefl 0) hIn
  have hzU : L z ∈ U := ⟨⟨x,⟨hxV,hExcl⟩,haX⟩,hNE⟩
  have hU : IsOpen U :=
    (a.isOpen_image_of_subset_source (hVo.sdiff hExclClosed) hSubSource).sdiff isClosed_singleton
  have hg : ContDiffOn ℝ 2 g a.target := contDiffOn_const.mul (hC2 i j)
  have hgDiff := (hg.contDiffAt (a.open_target.mem_nhds hzT)).differentiableAt (by decide)
  have hRep (t : ℂ) (ht : t ∈ (materialComplexChart a).target) :
      D.signedComplexScore j seed i t = g (L t) := by
    have ht' : L t ∈ (S.charts j).target := (mem_materialComplexChart_target_iff a t).1 ht
    have he : S.inverse j (L t) = a.symm (L t) := S.inverse_eq j ht'
    change D.faceScoreSide seed i * D.score i (a.symm (L t)) =
      D.faceScoreSide seed i * D.score i (S.inverse j (L t))
    rw [he]
  have hNear : D.signedComplexScore j seed i =ᶠ[𝓝 z] g ∘ L :=
    ((materialComplexChart a).open_target.eventually_mem hzC).mono hRep
  have hD := hNear.fderiv_eq.trans ((hgDiff.hasFDerivAt.comp z L.toContinuousLinearMap.hasFDerivAt).fderiv)
  have hNative : 0 < fderiv ℝ g (L z) (L w-L z) := by
    rw [hD,ContinuousLinearMap.comp_apply,map_sub] at hIn
    exact hIn
  have hg0 : g (L z) = 0 := by
    change D.faceScoreSide seed i * D.score i (S.inverse j (L z)) = 0
    rw [S.inverse_eq j hzT,← hX]
    exact mul_eq_zero_of_right _ hZero
  have hRead (t : Plane) (ht : t ∈ U) : t ∈ a '' C ↔ 0 < g t := by
    obtain ⟨u,hu,rfl⟩ := ht.1
    have huS := hSubSource hu
    have hEq : S.inverse j (a u) = u :=
      (S.inverse_eq j (a.map_source huS)).trans (a.left_inv huS)
    change a u ∈ a '' C ↔ 0 < D.faceScoreSide seed i * D.score i (S.inverse j (a u))
    rw [hEq]
    refine ⟨?_,fun h ↦ mem_image_of_mem _ ((hFace u hu.1).2 h)⟩
    rintro ⟨v,hv,he⟩
    exact (hFace u hu.1).1 (a.injOn (hCSource hv) huS he ▸ hv)
  have hDirClosed : segment ℝ z w =
      segment ℝ ((F.cuts f)[k.val]).1 ((F.cuts f)[k.val]).2 := by
    rcases hDir with h | h
    · rw [← h]
    · rw [← h]
      exact segment_symm ℝ _ _
  have hSel (v : ℂ) (hv : v ∈ segment ℝ z w) :
      L v = a ((F.chart f).symm v) := by
    have hvT : v ∈ (materialComplexChart a).target := by
      rw [← hChart]
      exact F.segment_target f k (hDirClosed ▸ hv)
    rw [hChart]
    exact (a.right_inv ((mem_materialComplexChart_target_iff a v).1 hvT)).symm
  have hChartClosed : a '' (F.path ⟨f,k⟩ '' I) = segment ℝ (L z) (L w) := by
    have haff : L '' segment ℝ z w = segment ℝ (L z) (L w) :=
      image_segment ℝ L.toLinearEquiv.toLinearMap.toAffineMap z w
    rw [F.image_closed_path,← hDirClosed, image_image, ← haff]
    exact (show EqOn (a ∘ (F.chart f).symm) L (segment ℝ z w) from
      fun v hv ↦ (hSel v hv).symm).image_eq
  have hGraphEx (t : Plane) (ht : t ∈ U) : t ∉ a '' excl := by
    obtain ⟨u,hu,huEq⟩ := ht.1
    rintro ⟨v,hv,hvEq⟩
    have hvSource : v ∈ a.source := by
      obtain ⟨d,hd⟩ := mem_iUnion.mp hv
      have h := F.closure_source f (F.closed_path_subset_face_closure ⟨f,d.val⟩ hd)
      rwa [hChart,materialComplexChart_source] at h
    exact hu.2 (a.injOn hvSource (hSubSource hu) (hvEq.trans huEq.symm) ▸ hv)
  let K := ⋃ d : Fin (F.cuts f).length, F.path ⟨f,d⟩ '' I
  have hOld : K = (F.path ⟨f,k⟩ '' I) ∪ excl := by
    ext y
    constructor
    · intro hy
      obtain ⟨d,hd⟩ := mem_iUnion.mp hy
      by_cases h : d = k
      · subst d
        exact Or.inl hd
      · exact Or.inr (mem_iUnion.mpr ⟨⟨d,h⟩,hd⟩)
    · rintro (hy | hy)
      · exact mem_iUnion.mpr ⟨k,hy⟩
      · obtain ⟨d,hd⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨d.val,hd⟩
  have hChartFinal (t : Plane) (ht : t ∈ U) :
      t ∈ a '' (C \ K) ↔ 0 < g t ∧ t ∉ openSegment ℝ (L z) (L w) := by
    have hOrigin (h : t ∈ a '' C) : t ≠ L z := fun he ↦
      (ne_of_gt ((hRead t ht).mp h)) (he ▸ hg0)
    have hTail : t ≠ L w := ht.2
    have hEndpointFree : t ∈ a '' C →
        (t ∈ segment ℝ (L z) (L w) ↔ t ∈ openSegment ℝ (L z) (L w)) := by
      intro hC
      refine ⟨?_,fun hv ↦ openSegment_subset_segment ℝ _ _ hv⟩
      rw [segment_eq_image_lineMap,openSegment_eq_image_lineMap]
      rintro ⟨u,hu,rfl⟩
      refine ⟨u,⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩,rfl⟩
      · intro he
        exact hOrigin hC (he ▸ lineMap_apply_zero _ _)
      · intro he
        exact hTail (he ▸ lineMap_apply_one _ _)
    constructor
    · rintro ⟨x',⟨hxC,hxK⟩,rfl⟩
      have haC := mem_image_of_mem a hxC
      refine ⟨(hRead _ ht).mp haC,?_⟩
      intro hO
      have hT : a x' ∈ a '' (F.path ⟨f,k⟩ '' I) :=
        hChartClosed.symm ▸ (hEndpointFree haC).mpr hO
      obtain ⟨v,hv,hva⟩ := hT
      have hvSource : v ∈ a.source := by
        have hh := F.closure_source f (F.closed_path_subset_face_closure ⟨f,k⟩ hv)
        rwa [hChart,materialComplexChart_source] at hh
      exact hxK (mem_iUnion.mpr ⟨k,a.injOn hvSource (hCSource hxC) hva ▸ hv⟩)
    · rintro ⟨htPos,htNo⟩
      have htC := (hRead t ht).mpr htPos
      obtain ⟨v,hv,hva⟩ := htC
      refine ⟨v,⟨hv,?_⟩,hva⟩
      rw [hOld]
      rintro (hSelected | hOther)
      · exact htNo ((hEndpointFree ⟨v,hv,hva⟩).mp
          (hChartClosed ▸ ⟨v,hSelected,hva⟩))
      · exact hGraphEx t ht ⟨v,hOther,hva⟩
  obtain ⟨e,δ,hδ,hpW,hWo,hWU,hBU,hBank,hDis,hInter,hSplit,hT,hSeam,hRay,hTip,hCenter,hBox⟩ :=
    one_sided_closed_patches hU (hg.mono hUT) hzU hNative
  let O := fun s ↦ slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ)
  let W := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
  have hUnion : W ∩ (a '' (C \ K)) = O true ∪ O false := by
    rw [← hSplit,hg0]
    ext t
    exact ⟨fun h ↦ ⟨⟨h.1,((hChartFinal t (hWU h.1)).mp h.2).1⟩,
      ((hChartFinal t (hWU h.1)).mp h.2).2⟩,
      fun h ↦ ⟨h.1.1,(hChartFinal t (hWU h.1.1)).mpr ⟨h.1.2,h.2⟩⟩⟩
  have hTrueTrace := hT.trans hChartClosed.symm.subset
  refine ⟨e,δ,hδ,hpW,hWo,hWU.trans hUT,?_,hDis,hInter,?_,hUnion,?_,hTrueTrace,?_,hSeam,?_,hTip,hCenter,hBox⟩
  · intro s
    obtain ⟨hO,hConn,hEmb,hSmooth,hRank,hClosure⟩ := hBank s
    exact ⟨hO,hConn,hEmb,hSmooth,hRank,hClosure,(hBU s).trans hUT,
      disjoint_left.mpr fun a ha hb ↦ hGraphEx a (hBU s ha) hb⟩
  · rw [← hInter]
    exact (image_inter_on (fun _ xT _ yT h ↦
      a.symm.injOn (hUT (hBU false xT)) (hUT (hBU true yT)) h)).symm
  · intro s w hw
    rw [hUnion]
    have hOp (s : Bool) : IsOpen (O s) := (hBank s).1
    have hPre (s : Bool) : IsPreconnected (O s) := (hBank s).2.1.isPreconnected
    cases s
    · have hM : w ∈ O true ∪ O false := Or.inr hw
      exact subset_antisymm (isPreconnected_connectedComponentIn.subset_right_of_subset_union
        (hOp true) (hOp false) hDis (connectedComponentIn_subset _ _)
        ⟨w,mem_connectedComponentIn hM,hw⟩)
        ((hPre false).subset_connectedComponentIn hw subset_union_right)
    · have hM : w ∈ O true ∪ O false := Or.inl hw
      exact subset_antisymm (isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (hOp true) (hOp false) hDis (connectedComponentIn_subset _ _)
        ⟨w,mem_connectedComponentIn hM,hw⟩)
        ((hPre true).subset_connectedComponentIn hw subset_union_left)
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨v,hv,rfl⟩ := hTrueTrace ht
    have hvS : v ∈ a.source := by
      have hh := F.closure_source f (F.closed_path_subset_face_closure ⟨f,k⟩ hv)
      rwa [hChart,materialComplexChart_source] at hh
    exact (a.left_inv hvS).symm ▸ hv
  · intro s t ht
    have hMem := hUT (hBU s ⟨(0,t),⟨⟨le_rfl,hδ.le⟩,ht⟩,rfl⟩)
    have hZeroScore := hRay s t ht
    rw [hg0] at hZeroScore
    change D.faceScoreSide seed i * D.score i (S.inverse j (slitHalfEdgePatch e s (0,t))) = 0
      at hZeroScore
    rw [S.inverse_eq j hMem] at hZeroScore
    have hSide : D.faceScoreSide seed i ≠ 0 := by
      rcases D.faceScoreSide_eq seed i with h | h <;> rw [h] <;> norm_num
    exact mem_iUnion.mpr ⟨i,(mul_eq_zero.mp hZeroScore).resolve_left hSide⟩

/-- The two embedded C² banks of a selected slit at its original graph
attachment, together with their common material trace. -/
public theorem exists_C2_final_original_edge_slit_patches
    (D : RegularBallCoordinateArrangement S y r) (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
    (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val) (F.cuts f))
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (δ : ℝ), 0 < δ ∧
      let a := S.charts j
      let Q := Icc 0 δ ×ˢ Icc 0 δ
      let O := fun s ↦ slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ)
      let B := fun s ↦ slitHalfEdgePatch e s '' Q
      let W := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
      let T := e.symm '' (Icc 0 δ ×ˢ ({0} : Set ℝ))
      let C := connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val
      let C' := C \ ⋃ d : Fin (F.cuts f).length, F.path ⟨f,d⟩ '' I
      Complex.equivRealProdCLM z ∈ W ∧ IsOpen W ∧ W ⊆ a.target ∧
      (∀ s, IsOpen (O s) ∧ IsConnected (O s) ∧
        IsClosedEmbedding (fun t : Q ↦ slitHalfEdgePatch e s t.val) ∧
        ContDiffOn ℝ 2 (slitHalfEdgePatch e s) Q ∧
        (∀ t ∈ Q, Bijective (fderiv ℝ (slitHalfEdgePatch e s) t)) ∧
        closure (O s) = B s ∧ B s ⊆ a.target ∧
        Disjoint (B s) (a '' (⋃ d : {d : Fin (F.cuts f).length // d ≠ k},
          F.path ⟨f,d.val⟩ '' I))) ∧
      Disjoint (O true) (O false) ∧ B true ∩ B false = T ∧
      (a.symm '' B true) ∩ (a.symm '' B false) = a.symm '' T ∧
      W ∩ (a '' C') = O true ∪ O false ∧
      (∀ s x, x ∈ O s → connectedComponentIn (W ∩ (a '' C')) x = O s) ∧
      T ⊆ a '' (F.path ⟨f,k⟩ '' I) ∧ a.symm '' T ⊆ F.path ⟨f,k⟩ '' I ∧
      (∀ t ∈ Icc 0 δ, slitHalfEdgePatch e true (t,0) = slitHalfEdgePatch e false (t,0)) ∧
      (∀ s t, t ∈ Icc 0 δ → a.symm (slitHalfEdgePatch e s (0,t)) ∈ D.graph) ∧
      ∀ s, slitHalfEdgePatch e s (0,0) = Complex.equivRealProdCLM z := by
  obtain ⟨e,δ,hδ,hp,hWo,hWT,hBank,hDis,hInter,hPhys,hUnion,hComponent,hTrace,hTracePhys,
    hParam,hGraphRays,hTip,_,_⟩ :=
    D.exists_C2_final_original_edge_slit_patches_with_box hr hC2 F f j hChart hMin k hDir hGraph
  exact ⟨e,δ,hδ,hp,hWo,hWT,hBank,hDis,hInter,hPhys,hUnion,hComponent,hTrace,hTracePhys,
    hParam,hGraphRays,hTip⟩

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995

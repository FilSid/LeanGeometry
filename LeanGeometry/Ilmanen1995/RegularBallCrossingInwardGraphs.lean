module

public import LeanGeometry.Ilmanen1995.RegularBallOriginalInwardTranslations
public import LeanGeometry.Ilmanen1995.RegularBallFinalCrossingPatches
public import LeanGeometry.Ilmanen1995.VerticalScoreGraph
import all LeanGeometry.Ilmanen1995.RegularBallSlitEndpoints
import all LeanGeometry.Ilmanen1995.TransverseCornerCharts

/-! # Common affine inward coordinates at true original crossings -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open AffineMap Filter Function Metric Set Topology
open scoped ContDiff NNReal

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : ProperImmersedSurfaceSlice M E}
  {y : E} {r : ℝ} (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

private def crossingShear : Plane ≃L[ℝ] Plane where
  toFun q := (q.1+q.2,q.2)
  invFun q := (q.1-q.2,q.2)
  left_inv := by intro q; exact Prod.ext (add_sub_cancel_right q.1 q.2) rfl
  right_inv := by intro q; exact Prod.ext (sub_add_cancel q.1 q.2) rfl
  map_add' := by
    intro a b
    exact Prod.ext (by change a.1+b.1+(a.2+b.2) = (a.1+a.2)+(b.1+b.2); abel) rfl
  map_smul' := by
    intro t q
    exact Prod.ext (by change t*q.1+t*q.2 = t*(q.1+q.2); ring) rfl
  continuous_toFun := (continuous_fst.add continuous_snd).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd

/-- In the actual complex slit chart, a common affine inward coordinate at
an original two-score crossing increases both signed scores of the chosen
face. The readout is the selected quadrant of the actual final face and the
same strict derivative bounds hold throughout an open neighborhood. -/
public theorem exists_final_crossing_inwardStack [T2Space M] (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) (j : ConnectedComponents ↥U → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (f : ConnectedComponents ↥U)
    {x : M} (hx : x ∈ closure (connectedComponentIn U (F.representative f).val))
    {i k : Option (Fin D.n)} (hik : i ≠ k) (hi : D.score i x = 0) (hk : D.score k x = 0) :
    let c := F.chart f
    let seed := (F.representative f).val
    ∃ (L : Plane ≃L[ℝ] ℂ) (W : Set Plane),
      let Φ (q : Plane) := c x + L q
      let g := D.signedComplexScore (j f) seed i ∘ Φ
      let h := D.signedComplexScore (j f) seed k ∘ Φ
      IsOpen W ∧ (0 : Plane) ∈ W ∧ MapsTo Φ W c.target ∧
      ContDiffOn ℝ 2 g W ∧ ContDiffOn ℝ 2 h W ∧ g 0 = 0 ∧ h 0 = 0 ∧
      fderiv ℝ g 0 (0,1) = 1 ∧ fderiv ℝ h 0 (0,1) = 1 ∧
      (∀ q ∈ W, (1/2 : ℝ) < fderiv ℝ g q (0,1) ∧ (1/2 : ℝ) < fderiv ℝ h q (0,1)) ∧
      (∀ q ∈ W, c.symm (Φ q) ∈ F.finalFace f ↔ 0 < g q ∧ 0 < h q) := by
  intro c seed
  have hxS : x ∈ c.source := F.closure_source f hx
  have hxj : x ∈ (S.charts (j f)).source := by
    simpa only [c,hCharts,materialComplexChart_source] using hxS
  obtain ⟨V,hVo,hxV,hVS,hFace⟩ := D.exists_local_face_iff_two_active_scores
    hr (F.representative f).property hx (j f) hxj i k hik hi hk
  have hxNo : x ∉ F.closedFaceSlits f := by
    intro he
    obtain ⟨l,hl⟩ := mem_iUnion.mp he
    exact D.not_mem_closedSlitCarrier_of_two_active_scores F j hCharts hMin hik hi hk
      (mem_iUnion.mpr ⟨⟨f,l⟩,hl⟩)
  let Ω := c '' (V \ F.closedFaceSlits f)
  have hSub : V \ F.closedFaceSlits f ⊆ c.source := by
    simpa only [c,hCharts,materialComplexChart_source] using sdiff_subset.trans hVS
  have hΩo : IsOpen Ω := c.isOpen_image_of_subset_source (hVo.sdiff (F.isClosed_closedFaceSlits f)) hSub
  have hxΩ : c x ∈ Ω := ⟨x,⟨hxV,hxNo⟩,rfl⟩
  have hΩt : Ω ⊆ c.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact c.map_source (hSub hz)
  let G := D.signedComplexScore (j f) seed i
  let H := D.signedComplexScore (j f) seed k
  have hRead (z : ℂ) (hz : z ∈ Ω) : c.symm z ∈ F.finalFace f ↔ 0 < G z ∧ 0 < H z := by
    obtain ⟨q,hq,rfl⟩ := hz
    have hQS := hSub hq
    rw [c.left_inv hQS]
    have hG (l : Option (Fin D.n)) : D.signedComplexScore (j f) seed l (c q) =
        D.faceScoreSide seed l * D.score l q := by
      change D.faceScoreSide seed l * D.score l ((materialComplexChart (S.charts (j f))).symm (c q)) = _
      rw [← hCharts f,c.left_inv hQS]
    change (q ∈ _ \ _) ↔ 0 < D.signedComplexScore (j f) seed i (c q) ∧
      0 < D.signedComplexScore (j f) seed k (c q)
    rw [hG,hG,← hFace q hq.1]
    exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hq.2⟩⟩
  have hxT : c x ∈ (materialComplexChart (S.charts (j f))).target := by
    simpa only [← hCharts f] using c.map_source hxS
  have hZero (l : Option (Fin D.n)) (hl : D.score l x = 0) :
      D.complexScore (j f) l (c x) = 0 := by
    change D.score l ((materialComplexChart (S.charts (j f))).symm (c x)) = 0
    rw [← hCharts f,c.left_inv hxS]
    exact hl
  have hGZero : G (c x) = 0 := (D.signedComplexScore_eq_zero_iff _ _ _ _).2 (hZero i hi)
  have hHZero : H (c x) = 0 := (D.signedComplexScore_eq_zero_iff _ _ _ _).2 (hZero k hk)
  have hInd := D.independent_signedComplexScores (j f) seed hik hxT (hZero i hi) (hZero k hk)
  obtain ⟨L₀,hL₀⟩ := invertible_prod_of_linearIndependent (by rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]) hInd
  let L := crossingShear.trans L₀.symm
  have hVert : ((fderiv ℝ G (c x)).prod (fderiv ℝ H (c x))) (L (0,1)) = (1,1) := by
    rw [← hL₀]
    change L₀ (L₀.symm (crossingShear (0,1))) = _
    rw [L₀.apply_symm_apply]
    change ((0 : ℝ) + 1, (1 : ℝ)) = _
    rw [zero_add]
  let Φ (q : Plane) := c x + L q
  let g := G ∘ Φ
  let h := H ∘ Φ
  have hΦ0 : Φ 0 = c x := by simp only [Φ,map_zero,add_zero]
  have hΦC : ContDiff ℝ 2 Φ := contDiff_const.add L.toContinuousLinearMap.contDiff
  let V' := Φ ⁻¹' Ω
  have hV'o : IsOpen V' := hΩo.preimage hΦC.continuous
  have h0 : (0 : Plane) ∈ V' := by
    change Φ 0 ∈ Ω
    exact hΦ0.symm ▸ hxΩ
  have hUV : MapsTo Φ V' (materialComplexChart (S.charts (j f))).target := by
    intro u hu
    rw [← hCharts f]
    exact hΩt hu
  have hG2 := D.contDiffOn_signedComplexScore_of_atlas (j f) seed i (hC2 i (j f))
  have hH2 := D.contDiffOn_signedComplexScore_of_atlas (j f) seed k (hC2 k (j f))
  have hg : ContDiffOn ℝ 2 g V' := hG2.comp hΦC.contDiffOn hUV
  have hh : ContDiffOn ℝ 2 h V' := hH2.comp hΦC.contDiffOn hUV
  have hΦD : HasFDerivAt Φ L.toContinuousLinearMap 0 :=
    L.toContinuousLinearMap.hasFDerivAt.const_add _
  have hRow {K : ℂ → ℝ} (hK : ContDiffOn ℝ 2 K (materialComplexChart (S.charts (j f))).target) :
      fderiv ℝ (K ∘ Φ) 0 (0,1) = fderiv ℝ K (c x) (L (0,1)) := by
    have hDiff := ((hK.contDiffAt ((materialComplexChart (S.charts (j f))).open_target.mem_nhds
      (hΦ0.symm ▸ hxT))).differentiableAt (by decide)).hasFDerivAt
    rw [(hDiff.comp 0 hΦD).fderiv, ContinuousLinearMap.comp_apply, hΦ0]
    rfl
  have hgVert : fderiv ℝ g 0 (0,1) = 1 := (hRow hG2).trans (congrArg Prod.fst hVert)
  have hhVert : fderiv ℝ h 0 (0,1) = 1 := (hRow hH2).trans (congrArg Prod.snd hVert)
  have local_positive (G' : Plane → ℝ) (hG' : ContDiffOn ℝ 2 G' V')
      (hDer : fderiv ℝ G' 0 (0,1) = 1) :
      ∀ᶠ u in 𝓝 (0 : Plane), (1/2 : ℝ) < fderiv ℝ G' u (0,1) := by
    have hCont := ((hG'.contDiffAt (hV'o.mem_nhds h0)).continuousAt_fderiv (by decide))
      |>.clm_apply (continuousAt_const : ContinuousAt (fun _ : Plane ↦ ((0 : ℝ), (1 : ℝ))) 0)
    have hN : Ioi (1/2 : ℝ) ∈ 𝓝 (fderiv ℝ G' 0 (0,1)) := by
      rw [hDer]
      exact Ioi_mem_nhds (by norm_num)
    exact hCont.preimage_mem_nhds hN
  have hNear : ∀ᶠ q in 𝓝 (0 : Plane), q ∈ V' ∧
      (1/2 : ℝ) < fderiv ℝ g q (0,1) ∧ (1/2 : ℝ) < fderiv ℝ h q (0,1) :=
    (show ∀ᶠ q in 𝓝 (0 : Plane), q ∈ V' from hV'o.mem_nhds h0).and
      ((local_positive g hg hgVert).and (local_positive h hh hhVert))
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp hNear
  let W := ball (0 : Plane) ε
  have hWV : W ⊆ V' := fun q hq ↦ (hεB hq).1
  have hg0 : g 0 = 0 := (congrArg G hΦ0).trans hGZero
  have hh0 : h 0 = 0 := (congrArg H hΦ0).trans hHZero
  exact ⟨L,W,isOpen_ball,mem_ball_self hε,fun q hq ↦ hΩt (hWV hq),hg.mono hWV,hh.mono hWV,
    hg0,hh0,hgVert,hhVert,
    fun q hq ↦ (hεB hq).2,fun q hq ↦ hRead _ (hWV hq)⟩

/-- In the actual common affine coordinates, the two native crossing levels
are C² graphs with a common horizontal interval. The region of the
chosen cut-open face projects to the strict epigraph of their maximum. -/
public theorem exists_final_crossing_inwardGraphs [T2Space M] (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) (j : ConnectedComponents ↥U → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (f : ConnectedComponents ↥U)
    {x : M} (hx : x ∈ closure (connectedComponentIn U (F.representative f).val))
    {i k : Option (Fin D.n)} (hik : i ≠ k) (hi : D.score i x = 0) (hk : D.score k x = 0) :
    let c := F.chart f
    let seed := (F.representative f).val
    ∃ (L : Plane ≃L[ℝ] ℂ) (a b : ℝ) (φ ψ : ℝ → ℝ) (K : ℝ≥0),
      let Φ (q : Plane) := c x + L q
      let g := D.signedComplexScore (j f) seed i ∘ Φ
      let h := D.signedComplexScore (j f) seed k ∘ Φ
      let B := Ioo (-a) a ×ˢ Ioo (-b) b
      0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ψ 0 = 0 ∧
      ContDiffOn ℝ 2 φ (Icc (-a) a) ∧ ContDiffOn ℝ 2 ψ (Icc (-a) a) ∧
      LipschitzOnWith K (fun t ↦ max (φ t) (ψ t)) (Icc (-a) a) ∧
      MapsTo Φ B c.target ∧
      ∀ q ∈ B,
        (g q = 0 ↔ q.2 = φ q.1) ∧ (h q = 0 ↔ q.2 = ψ q.1) ∧
        (0 < g q ↔ φ q.1 < q.2) ∧ (0 < h q ↔ ψ q.1 < q.2) ∧
        (1/2 : ℝ) < fderiv ℝ g q (0,1) ∧ (1/2 : ℝ) < fderiv ℝ h q (0,1) ∧
        (c.symm (Φ q) ∈ F.finalFace f ↔ max (φ q.1) (ψ q.1) < q.2) := by
  intro c seed
  obtain ⟨L,W,hWo,h0,hWT,hg,hh,hg0,hh0,hgv,hhv,hBound,hFace⟩ :=
    D.exists_final_crossing_inwardStack hr hC2 F j hCharts hMin f hx hik hi hk
  obtain ⟨a₁,b₁,φ,K₁,ha₁,hb₁,hφ0,hφ,hKL,_,hSub₁,hR₁⟩ :=
    exists_C2_verticalScoreGraph hWo h0 hg hg0 (by rw [hgv]; exact zero_lt_one)
  obtain ⟨a₂,b₂,ψ,K₂,ha₂,hb₂,hψ0,hψ,hKR,_,hSub₂,hR₂⟩ :=
    exists_C2_verticalScoreGraph hWo h0 hh hh0 (by rw [hhv]; exact zero_lt_one)
  let a := min a₁ a₂
  let b := min b₁ b₂
  have hIcc {u v : ℝ} (huv : u ≤ v) : Icc (-u) u ⊆ Icc (-v) v :=
    fun _ hx ↦ ⟨(neg_le_neg huv).trans hx.1,hx.2.trans huv⟩
  have hIoo {u v : ℝ} (huv : u ≤ v) : Ioo (-u) u ⊆ Ioo (-v) v :=
    fun _ hx ↦ ⟨(neg_le_neg huv).trans_lt hx.1,hx.2.trans_le huv⟩
  have hB₁ : Ioo (-a) a ×ˢ Ioo (-b) b ⊆ Ioo (-a₁) a₁ ×ˢ Ioo (-b₁) b₁ :=
    Set.prod_mono (hIoo (min_le_left _ _)) (hIoo (min_le_left _ _))
  have hB₂ : Ioo (-a) a ×ˢ Ioo (-b) b ⊆ Ioo (-a₂) a₂ ×ˢ Ioo (-b₂) b₂ :=
    Set.prod_mono (hIoo (min_le_right _ _)) (hIoo (min_le_right _ _))
  have hL : LipschitzWith K₁ (fun t : Icc (-a) a ↦ φ t.val) :=
    fun t s ↦ hKL (hIcc (min_le_left _ _) t.property) (hIcc (min_le_left _ _) s.property)
  have hR : LipschitzWith K₂ (fun t : Icc (-a) a ↦ ψ t.val) :=
    fun t s ↦ hKR (hIcc (min_le_right _ _) t.property) (hIcc (min_le_right _ _) s.property)
  have hMax : LipschitzOnWith (max K₁ K₂) (fun t ↦ max (φ t) (ψ t)) (Icc (-a) a) :=
    fun t ht s hs ↦ (hL.max hR) ⟨t,ht⟩ ⟨s,hs⟩
  refine ⟨L,a,b,φ,ψ,max K₁ K₂,lt_min ha₁ ha₂,lt_min hb₁ hb₂,hφ0,hψ0,
    hφ.mono (hIcc (min_le_left _ _)),hψ.mono (hIcc (min_le_right _ _)),hMax,
    (fun _ hq ↦ hWT (hSub₁ (hB₁ hq))),?_⟩
  intro q hq
  have hPos := hBound q (hSub₁ (hB₁ hq))
  obtain ⟨h₁,h₂,_⟩ := hR₁ q (hB₁ hq)
  obtain ⟨h₃,h₄,_⟩ := hR₂ q (hB₂ hq)
  exact ⟨h₁,h₃,h₂,h₄,hPos.1,hPos.2,
    (hFace q (hSub₁ (hB₁ hq))).trans ((and_congr h₂ h₄).trans max_lt_iff.symm)⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

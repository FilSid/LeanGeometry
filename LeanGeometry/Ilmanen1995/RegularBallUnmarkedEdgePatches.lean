module

public import LeanGeometry.Ilmanen1995.MaterialFinalFaces
public import LeanGeometry.Ilmanen1995.RegularBallFaceSectors
public import LeanGeometry.Ilmanen1995.TransverseCornerCharts

/-! # Regular half-rectangles at unmarked original edges -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff unitInterval

local notation "Plane" => ℝ × ℝ

namespace MaterialFaceSlitFamily

variable {M : Type*} [TopologicalSpace M] {U : Set M}

/-- Every closed slit of the given original material face is included in this union. -/
@[expose] public noncomputable def closedFaceSlits (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U) : Set M :=
  ⋃ k : Fin (F.cuts f).length, F.path ⟨f,k⟩ '' I

public theorem isClosed_closedFaceSlits (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U) : IsClosed (F.closedFaceSlits f) := by
  exact isClosed_iUnion_of_finite fun k ↦ F.isClosed_closed_path ⟨f,k⟩

/-- An exterior point cannot hit a closed slit of this face except
at one of the two endpoints of a slit of this face. -/
public theorem notMem_closedFaceSlits_of_forall_ne_endpoints (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U) {p : M}
    (hp : p ∉ connectedComponentIn U (F.representative f).val)
    (hUnmarked : ∀ k : Fin (F.cuts f).length,
      p ≠ F.path ⟨f,k⟩ 0 ∧ p ≠ F.path ⟨f,k⟩ 1) :
    p ∉ F.closedFaceSlits f := by
  intro hHit
  obtain ⟨k,t,ht,htp⟩ := mem_iUnion.mp hHit
  by_cases h0 : t = 0
  · subst t
    exact (hUnmarked k).1 htp.symm
  by_cases h1 : t = 1
  · subst t
    exact (hUnmarked k).2 htp.symm
  exact hp (F.open_path_subset_face ⟨f,k⟩
    ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩,htp⟩)

/-- Global endpoint avoidance in particular gives an exterior point an
open neighborhood disjoint from every closed slit of the given face. -/
public theorem exists_open_disjoint_closedFaceSlits (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U) {p : M}
    (hp : p ∉ connectedComponentIn U (F.representative f).val)
    (hUnmarked : p ∉ F.endpoints) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ Disjoint W (F.closedFaceSlits f) := by
  refine ⟨(F.closedFaceSlits f)ᶜ,(F.isClosed_closedFaceSlits f).isOpen_compl,
    F.notMem_closedFaceSlits_of_forall_ne_endpoints f hp ?_,disjoint_compl_left⟩
  intro k
  exact ⟨fun h ↦ hUnmarked ⟨(⟨f,k⟩,false),h.symm⟩,
    fun h ↦ hUnmarked ⟨(⟨f,k⟩,true),h.symm⟩⟩

end MaterialFaceSlitFamily

private theorem exists_independent_linear_score (L : Plane →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ q : Plane →L[ℝ] ℝ, LinearIndependent ℝ ![L,q] := by
  have hComp (z : Plane) : L z = z.1 * L (1,0) + z.2 * L (0,1) := by
    have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hz,map_add,map_smul,map_smul]
    rfl
  by_cases h₁ : L (1,0) = 0
  · exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,
      linearIndependent_pair_of_covector_transverse hL h₁ (by norm_num)⟩
  · refine ⟨ContinuousLinearMap.snd ℝ ℝ ℝ,
      linearIndependent_pair_of_covector_transverse hL (v := (L (0,1),-L (1,0))) ?_ ?_⟩
    · rw [hComp]
      dsimp
      ring
    · simpa using h₁

/-- A regular scalar zero has a genuine smooth closed half-rectangle on
the positive side. Its interior and its edge exhaust the corresponding
subsets of one open rectangular neighborhood. -/
public theorem exists_C2_halfRectangle_of_regular_score {U : Set Plane}
    (hU : IsOpen U) {g : Plane → ℝ} (hg : ContDiffOn ℝ 2 g U)
    {x : Plane} (hx : x ∈ U) (hzero : g x = 0) (hreg : fderiv ℝ g x ≠ 0) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (δ : ℝ), 0 < δ ∧
      let Q := Icc 0 δ ×ˢ Icc (-δ) δ
      let O := e.symm '' (Ioo 0 δ ×ˢ Ioo (-δ) δ)
      let W := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
      x ∈ W ∧ IsOpen W ∧ W ⊆ U ∧ e.symm 0 = x ∧
      e.source ⊆ U ∧ Q ⊆ e.target ∧
      IsOpen O ∧ IsConnected O ∧
      IsClosedEmbedding (fun t : Q ↦ e.symm t.val) ∧
      ContDiffOn ℝ 2 e.symm Q ∧
      (∀ t ∈ Q, Bijective (fderiv ℝ e.symm t)) ∧
      closure O = e.symm '' Q ∧
      W ∩ {z | 0 < g z} = O ∧
      W ∩ {z | g z = 0} = e.symm '' ({0} ×ˢ Ioo (-δ) δ) ∧
      ∀ t ∈ Icc (-δ) δ, g (e.symm (0,t)) = 0 := by
  obtain ⟨q,hq⟩ := exists_independent_linear_score _ hreg
  have hdim : Module.finrank ℝ Plane = 2 := by rw [Module.finrank_prod]; simp
  obtain ⟨e,b,hb,hxS,hSU,hT,hx0,hEq,he,heInv⟩ :=
    exists_rectangular_chart_of_independent_scalar_differentials hdim (by decide)
      hU hx hg q.contDiff.contDiffOn (by simpa [q.hasFDerivAt.fderiv] using hq)
  let δ := b / 2
  have hδ : 0 < δ := half_pos hb
  have hδb : δ < b := half_lt_self hb
  let B := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  let Q := Icc 0 δ ×ˢ Icc (-δ) δ
  let P := Ioo 0 δ ×ˢ Ioo (-δ) δ
  have hI : Icc (-δ) δ ⊆ Ioo (-b) b :=
    fun _ hz ↦ ⟨(neg_lt_neg hδb).trans_le hz.1,hz.2.trans_lt hδb⟩
  have hClosed : Icc (-δ) δ ×ˢ Icc (-δ) δ ⊆ e.target := by
    rw [hT]
    exact Set.prod_mono hI hI
  have hB : B ⊆ e.target := (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hClosed
  have hQ : Q ⊆ e.target :=
    (Set.prod_mono (show Icc 0 δ ⊆ Icc (-δ) δ from
      fun _ hz ↦ ⟨(neg_nonpos.mpr hδ.le).trans hz.1,hz.2⟩)
      (Subset.refl _)).trans hClosed
  have hPB : P ⊆ B :=
    Set.prod_mono (fun _ hz ↦ ⟨(neg_neg_of_pos hδ).trans hz.1,hz.2⟩) (Subset.refl _)
  have hP := hPB.trans hB
  have hCenter : e.symm 0 = x := by rw [← hx0,e.left_inv hxS]
  have hZero : (0 : Plane) ∈ B := ⟨⟨neg_neg_of_pos hδ,hδ⟩,⟨neg_neg_of_pos hδ,hδ⟩⟩
  have hScore (z : Plane) (hz : z ∈ e.target) : g (e.symm z) = z.1 := by
    have ht := congrArg Prod.fst (hEq (e.map_target hz))
    rw [e.right_inv hz] at ht
    simpa [hzero] using ht.symm
  have hQC : ContDiffOn ℝ 2 e.symm Q := heInv.mono hQ
  let _ : CompactSpace Q := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hEmb : IsClosedEmbedding (fun t : Q ↦ e.symm t.val) :=
    hQC.continuousOn.domRestrict.isClosedEmbedding
      (fun u v h ↦ Subtype.ext (e.symm.injOn (hQ u.property) (hQ v.property) h))
  have hClosure : closure P = Q := by
    rw [closure_prod_eq,closure_Ioo hδ.ne,closure_Ioo (neg_lt_self hδ).ne]
  have hC : closure (e.symm '' P) = e.symm '' Q := by
    have hK : IsCompact (closure P) := hClosure.symm ▸ (isCompact_Icc.prod isCompact_Icc)
    rw [← hClosure]
    exact (image_closure_of_isCompact hK (hClosure.symm ▸ hQC.continuousOn)).symm
  refine ⟨e,δ,hδ,⟨0,hZero,hCenter⟩,
    e.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) hB,?_,hCenter,hSU,hQ,
    e.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) hP,
    ((isConnected_Ioo hδ).prod (isConnected_Ioo (neg_lt_self hδ))).image _ (e.continuousOn_symm.mono hP),
    hEmb,hQC,?_,hC,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hSU (e.map_target (hB hz))
  · intro z hz
    apply bijective_fderiv_symm_of_differentiableAt e (hQ hz)
    · exact (he.contDiffAt (e.open_source.mem_nhds (e.map_target (hQ hz)))).differentiableAt (by decide)
    · exact (heInv.contDiffAt (e.open_target.mem_nhds (hQ hz))).differentiableAt (by decide)
  · ext z
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hPos⟩
      have hh : 0 < g (e.symm u) := hPos
      rw [hScore u (hB hu)] at hh
      exact ⟨u,⟨⟨hh,hu.1.2⟩,hu.2⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨⟨u,hPB hu,rfl⟩,?_⟩
      change 0 < g (e.symm u)
      rw [hScore u (hP hu)]
      exact hu.1.1
  · ext z
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hG⟩
      have hh : g (e.symm u) = 0 := hG
      rw [hScore u (hB hu)] at hh
      exact ⟨u,⟨hh,hu.2⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      have h₁ : u.1 = 0 := hu.1
      have huB : u ∈ B := ⟨h₁.symm ▸ ⟨neg_neg_of_pos hδ,hδ⟩,hu.2⟩
      exact ⟨⟨u,huB,rfl⟩,(hScore u (hB huB)).trans h₁⟩
  · intro t ht
    exact hScore (0,t) (hQ ⟨⟨le_rfl,hδ.le⟩,ht⟩)


namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

/-- At a genuine unmarked original edge, the fully cut material face is
exactly the positive half of a regular chart. The closed half-rectangle is
smooth and embedded, and its edge is precisely the original material graph
inside the open window, with the two edge ends on the closed patch. -/
public theorem exists_C2_unmarked_original_edge_patch
    (D : RegularBallCoordinateArrangement S y r) (hr : 0 ≤ r)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
    (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (i : Option (Fin D.n))
    (hC2 : ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    {p : M}
    (hp : p ∈ closure (connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
      (F.representative f).val))
    (hi : D.score i p = 0) (hOnly : ∀ k, k ≠ i → D.score k p ≠ 0)
    (hUnmarked : p ∉ F.closedFaceSlits f) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (δ : ℝ), 0 < δ ∧
      let a := S.charts j
      let Q := Icc 0 δ ×ˢ Icc (-δ) δ
      let O := e.symm '' (Ioo 0 δ ×ˢ Ioo (-δ) δ)
      let W := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
      a p ∈ W ∧ IsOpen W ∧ W ⊆ a.target ∧ e.symm 0 = a p ∧
      e.source ⊆ a.target ∧ Q ⊆ e.target ∧
      IsOpen O ∧ IsConnected O ∧
      IsClosedEmbedding (fun t : Q ↦ e.symm t.val) ∧
      ContDiffOn ℝ 2 e.symm Q ∧
      (∀ t ∈ Q, Bijective (fderiv ℝ e.symm t)) ∧
      closure O = e.symm '' Q ∧
      W ∩ (a '' F.finalFace f) = O ∧
      W ∩ (a '' (D.graph ∩ a.source)) = e.symm '' ({0} ×ˢ Ioo (-δ) δ) ∧
      ∀ t ∈ Icc (-δ) δ, S.inverse j (e.symm (0,t)) ∈ D.graph := by
  let a := S.charts j
  let seed := (F.representative f).val
  let U := S.position ⁻¹' Metric.ball y r \ D.graph
  let C := connectedComponentIn U seed
  have hCS : closure C ⊆ a.source := by
    have h := F.closure_source f
    rw [hChart,materialComplexChart_source] at h
    exact h
  have hpS : p ∈ a.source := hCS hp
  obtain ⟨V,hVo,hpV,hVS,hFace⟩ :=
    D.exists_local_face_iff_one_active_score hr (F.representative f).property hp j hpS i hi hOnly
  let N := (F.closedFaceSlits f)ᶜ
  have hNo : IsOpen N := (F.isClosed_closedFaceSlits f).isOpen_compl
  have hpN : p ∈ N := hUnmarked
  have hAvoid : Disjoint N (F.closedFaceSlits f) := disjoint_compl_left
  let G : Set M := ⋂ k : {k : Option (Fin D.n) // k ≠ i}, {z | D.score k.val z ≠ 0}
  have hGo : IsOpen G :=
    isOpen_iInter_of_finite fun k ↦ (isClosed_eq (D.continuous_score k.val) continuous_const).isOpen_compl
  have hpG : p ∈ G := mem_iInter.mpr fun k ↦ hOnly k.val k.property
  let A := a '' (V ∩ N ∩ G)
  have hS : V ∩ N ∩ G ⊆ a.source := fun _ hz ↦ hVS hz.1.1
  have hA : IsOpen A := a.isOpen_image_of_subset_source ((hVo.inter hNo).inter hGo) hS
  have hAT : A ⊆ a.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact a.map_source (hS hz)
  have hpA : a p ∈ A := ⟨p,⟨⟨hpV,hpN⟩,hpG⟩,rfl⟩
  let s := D.faceScoreSide seed i
  let g (t : Plane) := s * D.score i (S.inverse j t)
  have hs : s ≠ 0 := by
    rcases D.faceScoreSide_eq seed i with h | h
    · change D.faceScoreSide seed i ≠ 0
      rw [h]
      norm_num
    · change D.faceScoreSide seed i ≠ 0
      rw [h]
      norm_num
  have hg : ContDiffOn ℝ 2 g a.target := contDiffOn_const.mul hC2
  have hinv (z : M) (hz : z ∈ a.source) : S.inverse j (a z) = z :=
    (S.inverse_eq j (a.map_source hz)).trans (a.left_inv hz)
  have hg0 : g (a p) = 0 := by
    change s * D.score i (S.inverse j (a p)) = 0
    rw [hinv p hpS,hi,mul_zero]
  have hreg : fderiv ℝ g (a p) ≠ 0 := by
    have hDer := ((hC2.contDiffAt (a.open_target.mem_nhds (a.map_source hpS))).differentiableAt
      (by decide)).hasFDerivAt
    have hEq : fderiv ℝ g (a p) = s • fderiv ℝ (D.score i ∘ S.inverse j) (a p) :=
      (hDer.const_smul s).fderiv
    rw [hEq]
    exact smul_ne_zero hs (D.regular j p hpS i hi)
  have hFaceRead (t : Plane) (ht : t ∈ A) : t ∈ a '' F.finalFace f ↔ 0 < g t := by
    obtain ⟨z,hz,rfl⟩ := ht
    have hzS := hS hz
    have hginv : g (a z) = s * D.score i z := by
      change s * D.score i (S.inverse j (a z)) = _
      rw [hinv z hzS]
    rw [hginv]
    refine ⟨?_,fun h ↦ ⟨z,⟨(hFace z hz.1.1).mpr h,?_⟩,rfl⟩⟩
    · rintro ⟨w,hw,hwz⟩
      have hwS := hCS (subset_closure hw.1)
      exact (hFace z hz.1.1).mp (a.injOn hwS hzS hwz ▸ hw.1)
    · exact fun h ↦ (Set.disjoint_left.mp hAvoid) hz.1.2 h
  have hGraphRead (t : Plane) (ht : t ∈ A) :
      t ∈ a '' (D.graph ∩ a.source) ↔ g t = 0 := by
    obtain ⟨z,hz,rfl⟩ := ht
    have hzS := hS hz
    have hginv : g (a z) = s * D.score i z := by
      change s * D.score i (S.inverse j (a z)) = _
      rw [hinv z hzS]
    rw [hginv,mul_eq_zero,or_iff_right hs]
    constructor
    · rintro ⟨w,hw,hwz⟩
      have hzGraph := a.injOn hw.2 hzS hwz ▸ hw.1
      obtain ⟨k,hk⟩ := mem_iUnion.mp hzGraph
      by_cases hki : k = i
      · exact hki ▸ hk
      · exact ((mem_iInter.mp hz.2 ⟨k,hki⟩) hk).elim
    · intro h
      exact ⟨z,⟨mem_iUnion.mpr ⟨i,h⟩,hzS⟩,rfl⟩
  obtain ⟨e,δ,hδ,hpW,hWo,hWA,he0,heA,hQ,hOo,hOC,hEmb,hSmooth,hRank,
    hClosure,hCut,hEdge,hEdgeClosed⟩ :=
    exists_C2_halfRectangle_of_regular_score hA (hg.mono hAT) hpA hg0 hreg
  refine ⟨e,δ,hδ,hpW,hWo,hWA.trans hAT,he0,heA.trans hAT,hQ,hOo,hOC,hEmb,hSmooth,
    hRank,hClosure,?_,?_,?_⟩
  · rw [← hCut]
    ext t
    exact and_congr_right (fun ht ↦ hFaceRead t (hWA ht))
  · rw [← hEdge]
    ext t
    exact and_congr_right (fun ht ↦ hGraphRead t (hWA ht))
  · intro t ht
    have hAt : e.symm (0,t) ∈ A := heA (e.map_target (hQ ⟨⟨le_rfl,hδ.le⟩,ht⟩))
    obtain ⟨z,hz,hEq⟩ := (hGraphRead _ hAt).mpr (hEdgeClosed t ht)
    rw [← hEq,hinv z hz.2]
    exact hz.1

/-- An actual point of the fully cut face has a closed native square
lying entirely in that face. On this square the identity is a smooth
embedded patch, with the open square as its dense interior. -/
public theorem exists_closed_native_square_of_mem_finalFace
    [LocallyConnectedSpace M] (D : RegularBallCoordinateArrangement S y r)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
    (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j)) {p : M}
    (hp : p ∈ F.finalFace f) :
    ∃ δ : ℝ, 0 < δ ∧
      let a := S.charts j
      let z := a p
      let Q := Icc (z.1 - δ) (z.1 + δ) ×ˢ Icc (z.2 - δ) (z.2 + δ)
      let O := Ioo (z.1 - δ) (z.1 + δ) ×ˢ Ioo (z.2 - δ) (z.2 + δ)
      z ∈ O ∧ IsOpen O ∧ IsConnected O ∧ closure O = Q ∧ Q ⊆ a '' F.finalFace f ∧
      O ∩ (a '' F.finalFace f) = O ∧
      IsClosedEmbedding (Subtype.val : Q → Plane) ∧
      ContDiffOn ℝ 2 (id : Plane → Plane) Q ∧
      ∀ t ∈ Q, Bijective (fderiv ℝ (id : Plane → Plane) t) := by
  let a := S.charts j
  let U := S.position ⁻¹' Metric.ball y r \ D.graph
  let C := connectedComponentIn U (F.representative f).val
  have hCo : IsOpen C := ((Metric.isOpen_ball.preimage S.proper.continuous).sdiff
    D.isClosed_graph).connectedComponentIn
  have hSource : F.finalFace f ⊆ a.source := by
    have h := F.closure_source f
    rw [hChart,materialComplexChart_source] at h
    exact sdiff_subset.trans (subset_closure.trans h)
  have hFace : IsOpen (F.finalFace f) := hCo.sdiff (F.isClosed_closedFaceSlits f)
  let V := a '' F.finalFace f
  have hV : IsOpen V := a.isOpen_image_of_subset_source hFace hSource
  have hzV : a p ∈ V := mem_image_of_mem a hp
  obtain ⟨b,hb,hbV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzV)
  let δ := b / 2
  have hδ : 0 < δ := half_pos hb
  have hδb : δ < b := half_lt_self hb
  let z := a p
  have hLen (u : ℝ) : u - δ < u + δ := by linarith
  have hVQ : Icc (z.1 - δ) (z.1 + δ) ×ˢ Icc (z.2 - δ) (z.2 + δ) ⊆ V := by
    refine Subset.trans ?_ hbV
    change Icc (z.1 - δ) (z.1 + δ) ×ˢ Icc (z.2 - δ) (z.2 + δ) ⊆
      Metric.ball (z.1,z.2) b
    rw [← ball_prod_same,Real.ball_eq_Ioo,Real.ball_eq_Ioo]
    exact Set.prod_mono (fun _ h ↦ ⟨by linarith [h.1],by linarith [h.2]⟩)
      (fun _ h ↦ ⟨by linarith [h.1],by linarith [h.2]⟩)
  refine ⟨δ,hδ,⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,
    isOpen_Ioo.prod isOpen_Ioo,(isConnected_Ioo (hLen _)).prod (isConnected_Ioo (hLen _)),
    ?_,hVQ,inter_eq_left.mpr ((Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hVQ),
    (isClosed_Icc.prod isClosed_Icc).isClosedEmbedding_subtypeVal,contDiff_id.contDiffOn,?_⟩
  · rw [closure_prod_eq,closure_Ioo (hLen _).ne,closure_Ioo (hLen _).ne]
  · intro t _
    rw [fderiv_id]
    exact Function.bijective_id

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995

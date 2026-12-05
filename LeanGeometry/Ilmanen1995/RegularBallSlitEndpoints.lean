module

public import LeanGeometry.Ilmanen1995.RegularBallComplexScores
public import LeanGeometry.Ilmanen1995.RegularBallFaceSectors
public import LeanGeometry.Ilmanen1995.MinimizingCrosscutCorner
public import LeanGeometry.Ilmanen1995.MinimizingCrosscutOriginalEdge

/-! # Endpoint conditions for actual minimizing material slits -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff InnerProductSpace

local notation "Plane" => ℝ × ℝ

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

/-- A score given the sign of its original material face. Its sign
depends on the seed of that component and is fixed throughout it. -/
@[expose] public noncomputable def signedComplexScore (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (seed : M) (i : Option (Fin D.n)) (z : ℂ) : ℝ :=
  D.faceScoreSide seed i * D.complexScore j i z

private theorem faceScoreSide_ne_zero (D : RegularBallCoordinateArrangement S y r)
    (seed : M) (i : Option (Fin D.n)) : D.faceScoreSide seed i ≠ 0 := by
  rcases D.faceScoreSide_eq seed i with h | h <;> rw [h] <;> norm_num

public theorem signedComplexScore_eq_zero_iff (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (seed : M) (i : Option (Fin D.n)) (z : ℂ) :
    D.signedComplexScore j seed i z = 0 ↔ D.complexScore j i z = 0 := by
  simp [signedComplexScore,D.faceScoreSide_ne_zero seed i]

/-- Orientation by the material component sign preserves all the
regularity supplied by the original native scores. -/
public theorem contDiffOn_signedComplexScore_of_atlas
    (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (seed : M) (i : Option (Fin D.n)) {n : ℕ∞ω}
    (h : ContDiffOn ℝ n (D.score i ∘ S.inverse j) (S.charts j).target) :
    ContDiffOn ℝ n (D.signedComplexScore j seed i) (materialComplexChart (S.charts j)).target :=
  contDiffOn_const.mul (D.contDiffOn_complexScore_of_atlas j i h)

private theorem fderiv_signedComplexScore (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (seed : M) (i : Option (Fin D.n)) {z : ℂ}
    (hz : z ∈ (materialComplexChart (S.charts j)).target) :
    fderiv ℝ (D.signedComplexScore j seed i) z =
      D.faceScoreSide seed i • fderiv ℝ (D.complexScore j i) z := by
  have hd := ((D.contDiffOn_complexScore j i).contDiffAt
    ((materialComplexChart (S.charts j)).open_target.mem_nhds hz)).differentiableAt one_ne_zero
  exact fderiv_const_mul hd _

private theorem fderiv_signedComplexScore_ne_zero (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (seed : M) (i : Option (Fin D.n)) {z : ℂ}
    (hz : z ∈ (materialComplexChart (S.charts j)).target) (hi : D.complexScore j i z = 0) :
    fderiv ℝ (D.signedComplexScore j seed i) z ≠ 0 := by
  rw [D.fderiv_signedComplexScore j seed i hz]
  exact smul_ne_zero (D.faceScoreSide_ne_zero seed i) (D.fderiv_complexScore_ne_zero j i hz hi)

private theorem independent_signedComplexScores (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (seed : M) {i k : Option (Fin D.n)} (hik : i ≠ k) {z : ℂ}
    (hz : z ∈ (materialComplexChart (S.charts j)).target)
    (hi : D.complexScore j i z = 0) (hk : D.complexScore j k z = 0) :
    LinearIndependent ℝ
      ![fderiv ℝ (D.signedComplexScore j seed i) z, fderiv ℝ (D.signedComplexScore j seed k) z] := by
  rw [D.fderiv_signedComplexScore j seed i hz,D.fderiv_signedComplexScore j seed k hz]
  exact (LinearIndependent.pair_smul_smul_iff (isUnit_iff_ne_zero.mpr (D.faceScoreSide_ne_zero seed i))
    (isUnit_iff_ne_zero.mpr (D.faceScoreSide_ne_zero seed k))).mpr
      (D.linearIndependent_fderiv_complexScores j hik hz hi hk)

private theorem oriented_score_positive (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (seed : M) (i : Option (Fin D.n))
    (hSrc : connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed ⊆
      (materialComplexChart (S.charts j)).source) {z : ℂ}
    (hz : z ∈ (materialComplexChart (S.charts j)) ''
      connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed) :
    0 < D.signedComplexScore j seed i z := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [signedComplexScore,complexScore,(materialComplexChart (S.charts j)).left_inv (hSrc hx)]
  exact D.faceScoreSide_mul_pos hx i

/-- A genuine minimizing segment whose open part lies in a cut prefix
of an actual material face cannot end at a crossing of two original
score levels. The zero-score germs used for comparison stay within the
actual current complement, including after earlier cuts. -/
public theorem not_minimizing_at_complexScore_crossing (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (seed : M)
    (hSrc : connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed ⊆
      (materialComplexChart (S.charts j)).source)
    (before : List (ℂ × ℂ)) {z w : ℂ} (hzw : z ≠ w)
    (hz : z ∈ (materialComplexChart (S.charts j)).target)
    {i k : Option (Fin D.n)} (hik : i ≠ k)
    (hi : D.complexScore j i z = 0) (hk : D.complexScore j k z = 0)
    (hChord : openSegment ℝ z w ⊆ planarCrosscutDomain
      ((materialComplexChart (S.charts j)) ''
        connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed) before) :
    ¬ ∀ u ∈ connectedComponentIn
          (planarCrosscutDomain ((materialComplexChart (S.charts j)) ''
            connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed) before)ᶜ z,
      dist z w ≤ dist u w := by
  let a := materialComplexChart (S.charts j)
  let C := connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed
  let P := planarCrosscutDomain (a '' C) before
  have hSub : P ⊆ a '' C := (planarCrosscutDomain_subset_avoiding _ _).1
  have hz₁ : D.signedComplexScore j seed i z = 0 := (D.signedComplexScore_eq_zero_iff j seed i z).2 hi
  have hz₂ : D.signedComplexScore j seed k z = 0 := (D.signedComplexScore_eq_zero_iff j seed k z).2 hk
  refine not_minimizing_at_two_active_scores a.open_target hz hzw
    (D.contDiffOn_signedComplexScore_of_atlas j seed i (D.smooth_score i j))
    (D.contDiffOn_signedComplexScore_of_atlas j seed k (D.smooth_score k j))
    (D.independent_signedComplexScores j seed hik hz hi hk) ?_ ?_ hChord
  · intro v hv
    exact ⟨hz₁.symm ▸ (D.oriented_score_positive j seed i hSrc (hSub hv.1)).le,
      hz₂.symm ▸ (D.oriented_score_positive j seed k hSrc (hSub hv.1)).le⟩
  · intro v _ hv hp
    rcases hv with hv | hv
    · exact (D.oriented_score_positive j seed i hSrc (hSub hp)).ne' (hv.trans hz₁)
    · exact (D.oriented_score_positive j seed k hSrc (hSub hp)).ne' (hv.trans hz₂)


/-- If a minimizing segment meets the original graph, precisely one
original score vanishes there. This includes the fixed ball level:
intersections with other coordinate curves are ruled out by the same
current-complement comparison. -/
public theorem exists_unique_active_complexScore_at_minimizing_endpoint
    (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (seed : M)
    (hSrc : connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed ⊆
      (materialComplexChart (S.charts j)).source)
    (before : List (ℂ × ℂ)) {z w : ℂ} (hzw : z ≠ w)
    (hz : z ∈ (materialComplexChart (S.charts j)).target)
    (hGraph : (materialComplexChart (S.charts j)).symm z ∈ D.graph)
    (hChord : openSegment ℝ z w ⊆ planarCrosscutDomain
      ((materialComplexChart (S.charts j)) ''
        connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed) before)
    (hMin : ∀ u ∈ connectedComponentIn
          (planarCrosscutDomain ((materialComplexChart (S.charts j)) ''
            connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed) before)ᶜ z,
      dist z w ≤ dist u w) :
    ∃! i : Option (Fin D.n), D.complexScore j i z = 0 := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hGraph
  refine ⟨i,hi,fun k hk ↦ ?_⟩
  by_contra hki
  exact D.not_minimizing_at_complexScore_crossing j seed hSrc before
    hzw hz hki hk hi hChord hMin


private theorem list_eq_take_get_drop {A : Type*} (L : List A) (k : Fin L.length) :
    L = L.take k.val ++ L[k.val] :: L.drop (k.val+1) := by
  nth_rw 1 [← List.take_append_drop k.val L]
  rw [List.drop_eq_getElem_cons k.isLt]

private theorem signedScore_comparison (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (seed : M) (i : Option (Fin D.n))
    (hSrc : connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed ⊆
      (materialComplexChart (S.charts j)).source)
    {z : ℂ} (hi : D.complexScore j i z = 0) :
    let P := (materialComplexChart (S.charts j)) ''
      connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed
    let g := D.signedComplexScore j seed i
    (∀ a ∈ P ∩ (materialComplexChart (S.charts j)).target, g z ≤ g a) ∧
    (∀ a ∈ (materialComplexChart (S.charts j)).target, g a = g z → a ∉ P) := by
  intro P g
  have hZero : g z = 0 := (D.signedComplexScore_eq_zero_iff j seed i z).2 hi
  refine ⟨fun a ha ↦ hZero.symm ▸ (D.oriented_score_positive j seed i hSrc ha.1).le,?_⟩
  exact fun a _ ha hp ↦ (D.oriented_score_positive j seed i hSrc hp).ne' (ha.trans hZero)

/-- Every endpoint of a selected minimizing cut that lies on the
original arrangement graph hits a unique regular score. Its signed
normal derivative in the actual chart is strictly positive. The
comparison uses the current complementary component at the tested
endpoint. The unsigned material zero need not be on the same side in
neighboring original faces. -/
public theorem original_score_at_material_slit_endpoint
    (D : RegularBallCoordinateArrangement S y r)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
    (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val) (F.cuts f))
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph) :
    ∃ i : Option (Fin D.n), D.complexScore j i z = 0 ∧
      (∀ l, D.complexScore j l z = 0 → l = i) ∧
      ∃ v : ℂ, v ≠ 0 ∧ ⟪w-z,v⟫_ℝ = 0 ∧
        fderiv ℝ (D.signedComplexScore j (F.representative f).val i) z v = 0 ∧
        0 < fderiv ℝ (D.signedComplexScore j (F.representative f).val i) z (w-z) := by
  let a := materialComplexChart (S.charts j)
  let C := connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) (F.representative f).val
  let P := a '' C
  let L := F.cuts f
  let b := L.take k.val
  let c := L.drop (k.val+1)
  let p := (L[k.val]).1
  let q := (L[k.val]).2
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hCOpen : IsOpen C :=
    ((Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph).connectedComponentIn
  have hA : F.chart f = a := hChart
  have hSrc : C ⊆ a.source := by
    rw [← hA]
    exact subset_closure.trans (F.closure_source f)
  have hPOpen : IsOpen P := a.isOpen_image_of_subset_source hCOpen hSrc
  have hChain : ProperPlanarCrosscutChain P L := by
    change ProperPlanarCrosscutChain (a '' C) L
    rw [← hA]
    exact F.chain f
  have hMinimum : PlanarCrosscutChainMinimizing P L := by
    change PlanarCrosscutChainMinimizing (a '' C) L
    rw [← hA]
    exact hMin
  have hAt : L = b ++ (p,q) :: c := list_eq_take_get_drop L k
  have hCut : ProperPlanarCrosscut (planarCrosscutDomain P b) p q :=
    (hAt ▸ hChain : ProperPlanarCrosscutChain P (b ++ (p,q) :: c)).at_step
  have hBoth := hMinimum.min_on_both_endpoint_components_at_step hPOpen hChain hAt
  have hSideDir : (z,w) = (p,q) ∨ (z,w) = (q,p) := by
    rcases hDir with h | h
    · exact Or.inl h
    · exact Or.inr (congrArg Prod.swap h)
  have hTarget : segment ℝ p q ⊆ a.target := by
    rw [← hA]
    exact F.segment_target f k
  have hOriented : z ∈ a.target ∧ z ≠ w ∧
      openSegment ℝ z w ⊆ planarCrosscutDomain P b ∧
      ∀ u ∈ connectedComponentIn (planarCrosscutDomain P b)ᶜ z, dist z w ≤ dist u w := by
    rcases hSideDir with h | h
    · have hh := Prod.mk.inj h
      rw [hh.1,hh.2]
      exact ⟨hTarget (left_mem_segment ℝ _ _),hCut.distinct,hCut.inside,hBoth.1⟩
    · have hh := Prod.mk.inj h
      rw [hh.1,hh.2]
      exact ⟨hTarget (right_mem_segment ℝ _ _),hCut.distinct.symm,
        openSegment_symm ℝ p q ▸ hCut.inside,hBoth.2⟩
  obtain ⟨hZ,hzw,hChord,hCmp⟩ := hOriented
  have hG : a.symm z ∈ D.graph := by
    rw [← hA]
    exact hGraph
  obtain ⟨i,hi,hI⟩ := D.exists_unique_active_complexScore_at_minimizing_endpoint
    j (F.representative f).val hSrc b hzw hZ hG hChord hCmp
  refine ⟨i,hi,hI,?_⟩
  obtain ⟨hSide,hEx⟩ := D.signedScore_comparison j (F.representative f).val i hSrc hi
  exact hMinimum.transverse_at_original_regular_score_endpoint hPOpen hChain hAt hSideDir
    a.open_target hZ (D.contDiffOn_signedComplexScore_of_atlas j (F.representative f).val i (D.smooth_score i j))
    (D.fderiv_signedComplexScore_ne_zero j (F.representative f).val i hZ hi) hSide hEx


private theorem directedEndpoint_mem_segment {e : ℂ × ℂ} {z w : ℂ}
    (h : (z,w) = e ∨ (w,z) = e) : z ∈ segment ℝ e.1 e.2 := by
  rcases h with h | h
  · cases h
    exact left_mem_segment ℝ _ _
  · cases h
    exact right_mem_segment ℝ _ _

/-- Different chosen slits of the same material face do not reuse an
original graph endpoint. A common physical endpoint has a single
coordinate in their actual chart. Both outgoing chords would be
strictly inward normals of the same score in that chart. -/
public theorem material_slits_do_not_share_original_endpoint
    (D : RegularBallCoordinateArrangement S y r)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
    (a : ℕ) (hChart : F.chart f = materialComplexChart (S.charts a))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val) (F.cuts f))
    {j k : Fin (F.cuts f).length} (hjk : j < k)
    {p q z w : ℂ}
    (hOld : (p,q) = (F.cuts f)[j.val] ∨ (q,p) = (F.cuts f)[j.val])
    (hNew : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm p ∈ D.graph) :
    (F.chart f).symm p ≠ (F.chart f).symm z := by
  intro he
  have hp := F.segment_target f j (directedEndpoint_mem_segment hOld)
  have hz := F.segment_target f k (directedEndpoint_mem_segment hNew)
  have hpz := (F.chart f).symm.injOn hp hz he
  subst z
  obtain ⟨i,hi,hUnique,v,hv,hO,hT,hIn⟩ :=
    D.original_score_at_material_slit_endpoint F f a hChart hMin j hOld hGraph
  obtain ⟨l,hl,_,u,hu,hO',hT',hIn'⟩ :=
    D.original_score_at_material_slit_endpoint F f a hChart hMin k hNew hGraph
  have hli : l = i := hUnique l hl
  subst l
  have hOverlap := not_disjoint_openSegments_of_strict_score_normals hv hu hT hT' hO hO' hIn hIn'
  let L := F.cuts f
  let P := F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
    (F.representative f).val
  have hChain : ProperPlanarCrosscutChain P (L.take k.val ++ L[k.val] :: L.drop (k.val+1)) :=
    list_eq_take_get_drop L k ▸ F.chain f
  have hPre : L[j.val] ∈ L.take k.val :=
    List.mem_take_iff_getElem.mpr ⟨j.val,lt_min hjk j.isLt,rfl⟩
  have hDis := (hChain.openSegment_avoids_earlier).2 L[j.val] hPre
  have hOldEq : segment ℝ p q = segment ℝ (L[j.val]).1 (L[j.val]).2 := by
    rcases hOld with h | h
    · rw [← h]
    · rw [← h]
      exact segment_symm ℝ _ _
  have hNewEq : openSegment ℝ p w = openSegment ℝ (L[k.val]).1 (L[k.val]).2 := by
    rcases hNew with h | h
    · rw [← h]
    · rw [← h]
      exact openSegment_symm ℝ _ _
  apply hOverlap
  exact (hNewEq.symm ▸ hOldEq.symm ▸ hDis).symm.mono_left (openSegment_subset_segment ℝ _ _)


/-- At an original graph hit of a selected slit, the local material
face is precisely the positive side of the unique original active
score. The side is computed in a genuine neighborhood of the material
endpoint; it is not an assumption about the chosen face. -/
public theorem exists_local_face_at_material_slit_endpoint
    (D : RegularBallCoordinateArrangement S y r) (hr : 0 ≤ r)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
    (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val) (F.cuts f))
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph) :
    let x := (F.chart f).symm z
    let seed := (F.representative f).val
    let C := connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed
    ∃ (i : Option (Fin D.n)) (V : Set M),
      D.score i x = 0 ∧ (∀ l, D.score l x = 0 → l = i) ∧
      IsOpen V ∧ x ∈ V ∧ V ⊆ (S.charts j).source ∧
      (∀ y ∈ V, y ∈ C ↔ 0 < D.faceScoreSide seed i * D.score i y) ∧
      0 < fderiv ℝ (D.signedComplexScore j seed i) z (w-z) := by
  intro x seed C
  obtain ⟨i,hi,hOne,_,_,_,_,hIn⟩ :=
    D.original_score_at_material_slit_endpoint F f j hChart hMin k hDir hGraph
  have hxClosed : x ∈ F.path ⟨f,k⟩ '' Icc (0 : ℝ) 1 := by
    rw [F.image_closed_path]
    exact ⟨z,directedEndpoint_mem_segment hDir,rfl⟩
  have hxC : x ∈ closure C := F.closed_path_subset_face_closure ⟨f,k⟩ hxClosed
  have hxJ : x ∈ (S.charts j).source := by
    have h := F.closure_source f hxC
    rwa [hChart,materialComplexChart_source] at h
  have hZ (l : Option (Fin D.n)) : D.complexScore j l z = D.score l x := by
    change D.score l ((materialComplexChart (S.charts j)).symm z) =
      D.score l ((F.chart f).symm z)
    rw [hChart]
  have hI : D.score i x = 0 := (hZ i).symm.trans hi
  have hOther (l : Option (Fin D.n)) (hl : l ≠ i) : D.score l x ≠ 0 :=
    fun he ↦ hl (hOne l ((hZ l).trans he))
  obtain ⟨V,hVo,hxV,hVS,hFace⟩ := D.exists_local_face_iff_one_active_score hr
    (F.representative f).property hxC j hxJ i hI hOther
  exact ⟨i,V,hI,fun l hl ↦ hOne l ((hZ l).trans hl),hVo,hxV,hVS,hFace,hIn⟩

end RegularBallCoordinateArrangement


namespace ProperImmersedSurfaceSlice

/-- From a prescribed regular material ball, choose actual minimizing
slit chains with their atlas indices and C² original scores. Along
every chosen slit, an endpoint on the old graph has a unique active
score and the true material face is locally its signed positive side. -/
public theorem exists_material_slits_with_regular_original_endpoints
    {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) :
    ∃ D : RegularBallCoordinateArrangement S y r,
      (∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target) ∧
      let U := S.position ⁻¹' Metric.ball y r \ D.graph
      Finite (ConnectedComponents ↥U) ∧
      ∃ (F : MaterialFaceSlitFamily U) (idx : ConnectedComponents ↥U → Fin D.n),
        (∀ f, F.chart f = materialComplexChart (S.charts (D.chartIndex (idx f)))) ∧
        (∀ f, PlanarCrosscutChainMinimizing
          (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f)) ∧
        ∀ (f : ConnectedComponents ↥U) (k : Fin (F.cuts f).length) (z w : ℂ),
          ((z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val]) →
          (F.chart f).symm z ∈ D.graph →
          let x := (F.chart f).symm z
          let seed := (F.representative f).val
          let C := connectedComponentIn U seed
          let j := D.chartIndex (idx f)
          ∃ (i : Option (Fin D.n)) (V : Set M),
            D.score i x = 0 ∧ (∀ l, D.score l x = 0 → l = i) ∧
            IsOpen V ∧ x ∈ V ∧ V ⊆ (S.charts j).source ∧
            (∀ y ∈ V, y ∈ C ↔ 0 < D.faceScoreSide seed i * D.score i y) ∧
            0 < fderiv ℝ (D.signedComplexScore j seed i) z (w-z) := by
  obtain ⟨D,hSmooth⟩ := S.exists_coordinateArrangement_of_regular_ball_with_C2_scores y r hReg
  obtain ⟨hFinit,F,idx,hChart,hMin⟩ := D.exists_material_slit_family_with_chart_index hr
  refine ⟨D,hSmooth,hFinit,F,idx,hChart,hMin,?_⟩
  intro f k z w hDir hGraph
  exact D.exists_local_face_at_material_slit_endpoint hr F f
    (D.chartIndex (idx f)) (hChart f) (hMin f) k hDir hGraph

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995

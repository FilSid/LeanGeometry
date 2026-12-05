module

public import LeanGeometry.Ilmanen1995.RegularBallSlitEndpoints
public import LeanGeometry.Ilmanen1995.SlitHalfEdgePatches

/-! # Regular square patches at a selected original-graph attachment -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

/-- The actual original face cut by a selected slit has two regular
closed square patches at its original edge endpoint. The equality is
read in the original product chart, after the invertible affine
change from the round chart where the distance minimum was taken. -/
public theorem exists_C2_original_edge_slit_patches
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
      let Q := Icc 0 δ ×ˢ Icc 0 δ
      let O := fun s ↦ slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ)
      let W := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
      let C := connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val
      Complex.equivRealProdCLM z ∈ W ∧ IsOpen W ∧ W ⊆ (S.charts j).target ∧
      (∀ s, IsOpen (O s) ∧ IsConnected (O s) ∧
        IsClosedEmbedding (fun t : Q ↦ slitHalfEdgePatch e s t.val) ∧
        ContDiffOn ℝ 2 (slitHalfEdgePatch e s) Q ∧
        (∀ t ∈ Q, Bijective (fderiv ℝ (slitHalfEdgePatch e s) t)) ∧
        closure (O s) = slitHalfEdgePatch e s '' Q) ∧
      Disjoint (O true) (O false) ∧
      W ∩ ((S.charts j) '' C \ openSegment ℝ (Complex.equivRealProdCLM z)
        (Complex.equivRealProdCLM w)) = O true ∪ O false ∧
      (∀ t ∈ Icc 0 δ, slitHalfEdgePatch e true (t,0) = slitHalfEdgePatch e false (t,0)) ∧
      ∀ s, slitHalfEdgePatch e s (0,0) = Complex.equivRealProdCLM z := by
  let a := S.charts j
  let L := Complex.equivRealProdCLM
  let x := (F.chart f).symm z
  let seed := (F.representative f).val
  let C := connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed
  obtain ⟨i,V,hZero,_,hVo,hxV,hVS,hFace,hIn⟩ :=
    D.exists_local_face_at_material_slit_endpoint hr F f j hChart hMin k hDir hGraph
  let g (x : Plane) := D.faceScoreSide seed i * D.score i (S.inverse j x)
  let U := a '' V
  have hUT : U ⊆ a.target := by
    rintro _ ⟨u,hu,rfl⟩
    exact a.map_source (hVS hu)
  have hCSource : C ⊆ a.source := by
    have hh := (F.closure_source f)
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
  have hzU : L z ∈ U := ⟨x,hxV,haX⟩
  have hU : IsOpen U := a.isOpen_image_of_subset_source hVo hVS
  have hg : ContDiffOn ℝ 2 g a.target := contDiffOn_const.mul (hC2 i j)
  have hgDiff := (hg.contDiffAt (a.open_target.mem_nhds hzT)).differentiableAt (by decide)
  have hRep (t : ℂ) (ht : t ∈ (materialComplexChart a).target) :
      D.signedComplexScore j seed i t = g (L t) := by
    have ht' : L t ∈ (S.charts j).target :=
      (mem_materialComplexChart_target_iff a t).1 ht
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
    have hzt : L z ∈ (S.charts j).target := hzT
    have he : S.inverse j (L z) = a.symm (L z) := S.inverse_eq j hzt
    change D.faceScoreSide seed i * D.score i (S.inverse j (L z)) = 0
    rw [he,← hX]
    exact mul_eq_zero_of_right _ hZero
  have hRead (t : Plane) (ht : t ∈ U) : t ∈ a '' C ↔ 0 < g t := by
    obtain ⟨u,hu,rfl⟩ := ht
    have huS := hVS hu
    have hEq : S.inverse j (a u) = u :=
      (S.inverse_eq j (a.map_source huS)).trans (a.left_inv huS)
    change a u ∈ a '' C ↔ 0 < D.faceScoreSide seed i * D.score i (S.inverse j (a u))
    rw [hEq]
    refine ⟨?_,fun h ↦ mem_image_of_mem _ ((hFace u hu).2 h)⟩
    rintro ⟨v,hv,he⟩
    exact (hFace u hu).1 (a.injOn (hCSource hv) huS he ▸ hv)
  obtain ⟨e,δ,hδ,hzW,hWo,hWU,hBank,hDis,hSplit,hSeam,_,hP⟩ :=
    exists_transverse_straight_slit_endpoint_patches hU (hg.mono hUT) hzU hNative
  refine ⟨e,δ,hδ,hzW,hWo,hWU.trans hUT,hBank,hDis,?_,?_,hP⟩
  · rw [← hSplit,hg0]
    ext t
    constructor
    · rintro ⟨htW,htC,htS⟩
      exact ⟨⟨htW,(hRead t (hWU htW)).1 htC⟩,htS⟩
    · rintro ⟨⟨htW,htC⟩,htS⟩
      exact ⟨htW,(hRead t (hWU htW)).2 htC,htS⟩
  · exact fun t ht ↦ (hSeam t ht).1

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995

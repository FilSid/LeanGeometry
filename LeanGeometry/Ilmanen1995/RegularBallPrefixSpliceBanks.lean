module

public import LeanGeometry.Ilmanen1995.RegularBallFinalOriginalEdgePatches
public import LeanGeometry.Ilmanen1995.TransverseCornerCharts

/-! # A native prefix splice at an original material frontier -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- At an actual original frontier endpoint of a minimizing slit, a single
chart describes both the physical prefix and the next cut. The cut starts
on the inward coordinate ray and separates exactly the two signed
quadrants. The old graph is the transverse coordinate axis in this
window. -/
public theorem exists_prefix_splice_original_frontier_chart
    (hr : 0 ≤ r) (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U) (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph) :
    let x := (F.chart f).symm z
    let C := connectedComponentIn U (F.representative f).val
    let A := C \ ⋃ d : {d : Fin (F.cuts f).length // d.val < k}, F.path ⟨f,d.val⟩ '' I
    let T := F.path ⟨f,k⟩ '' I
    ∃ (e : OpenPartialHomeomorph M Plane) (δ : ℝ), 0 < δ ∧ x ∈ e.source ∧ e x = 0 ∧
      e.target = Ioo (-δ) δ ×ˢ Ioo (-δ) δ ∧
      ∀ q ∈ e.source, (q ∈ A ↔ 0 < (e q).1) ∧
        (q ∈ A \ T ↔ 0 < (e q).1 ∧ (e q).2 ≠ 0) ∧
        (q ∈ D.graph ↔ (e q).1 = 0) ∧
        (q ∈ T ↔ 0 ≤ (e q).1 ∧ (e q).2 = 0) := by
  intro x C A T
  let a := S.charts j
  let L := Complex.equivRealProdCLM
  let seed := (F.representative f).val
  have hZT : z ∈ (materialComplexChart a).target := by
    rw [← hChart]
    apply F.segment_target f k
    rcases hDir with h | h
    · rw [← h]
      exact left_mem_segment ℝ _ _
    · rw [← h]
      exact right_mem_segment ℝ _ _
  have hpT : L z ∈ a.target := (mem_materialComplexChart_target_iff a z).1 hZT
  have hAt : a.symm (L z) = x := by
    change a.symm (L z) = (F.chart f).symm z
    rw [hChart]
    rfl
  have hxS : x ∈ a.source := hAt ▸ a.map_target hpT
  have hax : a x = L z := hAt ▸ a.right_inv hpT
  obtain ⟨i,V,hZero,hOne,hVo,hxV,hVS,hFace,hIn⟩ :=
    D.exists_local_face_at_material_slit_endpoint hr F f j hChart hMin k hDir hGraph
  let K := ⋃ d : {d : Fin (F.cuts f).length // d ≠ k}, F.path ⟨f,d.val⟩ '' I
  have hK : IsClosed K := by
    apply isClosed_iUnion_of_finite
    intro d
    rw [image_eq_range]
    exact (F.embedding f d.val).isClosed_range
  have hxK : x ∉ K := by
    intro hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    exact D.material_original_endpoint_not_mem_other_closed_slit F f j hChart hMin k
      hDir hGraph d.val d.property hd
  let V' := (V \ K) ∩ ⋂ l : {l : Option (Fin D.n) // l ≠ i}, {u | D.score l.val u ≠ 0}
  have hV'o : IsOpen V' := (hVo.sdiff hK).inter
    (isOpen_iInter_of_finite fun l ↦ (isClosed_eq (D.continuous_score l.val) continuous_const).isOpen_compl)
  have hxV' : x ∈ V' := ⟨⟨hxV,hxK⟩,mem_iInter.mpr (fun l h ↦ l.property (hOne l.val h))⟩
  have hV'S : V' ⊆ a.source := inter_subset_left.trans (sdiff_subset.trans hVS)
  let p := L z
  let q := L w
  let Ω := (a '' V') \ {q}
  have hΩo : IsOpen Ω := (a.isOpen_image_of_subset_source hV'o hV'S).sdiff isClosed_singleton
  have hΩT : Ω ⊆ a.target := by
    rintro v ⟨⟨u,hu,rfl⟩,_⟩
    exact a.map_source (hV'S hu)
  have hpq : p ≠ q := by
    intro he
    have hzw : z = w := L.injective he
    rw [← hzw,sub_self,map_zero] at hIn
    exact (lt_irrefl _ hIn)
  have hpΩ : p ∈ Ω := ⟨⟨x,hxV',hax⟩,hpq⟩
  let g (v : Plane) := D.faceScoreSide seed i * D.score i (S.inverse j v)
  have hg : ContDiffOn ℝ 2 g a.target := contDiffOn_const.mul (hC2 i j)
  have hRep : EqOn (D.signedComplexScore j seed i) (g ∘ L)
      (materialComplexChart a).target := by
    intro t ht
    have ht' := (mem_materialComplexChart_target_iff a t).1 ht
    change D.faceScoreSide seed i * D.score i (a.symm (L t)) =
      D.faceScoreSide seed i * D.score i (S.inverse j (L t))
    rw [S.inverse_eq j ht']
  have hNear : D.signedComplexScore j seed i =ᶠ[𝓝 z] g ∘ L :=
    ((materialComplexChart a).open_target.eventually_mem hZT).mono hRep
  have hEq := hNear.fderiv_eq (𝕜 := ℝ)
  have hDiff := ((hg.contDiffAt (a.open_target.mem_nhds hpT)).differentiableAt (by simp)).hasFDerivAt
  rw [hEq,(hDiff.comp z L.toContinuousLinearMap.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,map_sub] at hIn
  have hP : g p = 0 := by
    change D.faceScoreSide seed i * D.score i (S.inverse j (L z)) = 0
    rw [S.inverse_eq j hpT,hAt,hZero,mul_zero]
  obtain ⟨W,h,hWo,hpW,hWΩ,hIndependent,hTrace⟩ :=
    exists_scalar_level_of_transverse_straight_slit hΩo (hg.mono hΩT) hpΩ hIn
  have hIndependent' : LinearIndependent ℝ ![fderiv ℝ g p,fderiv ℝ h p] := by
    rw [h.hasFDerivAt.fderiv]
    exact hIndependent
  obtain ⟨b,δ,hδ,hpB,hBW,hBT,hTip,hRead,_,_⟩ :=
    exists_rectangular_chart_of_independent_scalar_differentials
      (by simp [Module.finrank_prod] : Module.finrank ℝ Plane = 2)
      (by simp : (2 : WithTop ℕ∞) ≠ 0) hWo hpW (hg.mono (hWΩ.trans hΩT))
      h.contDiff.contDiffOn hIndependent'
  have hbT : b.source ⊆ a.target := hBW.trans (hWΩ.trans hΩT)
  let e := a.trans b
  have hDirClosed : segment ℝ z w =
      segment ℝ ((F.cuts f)[k.val]).1 ((F.cuts f)[k.val]).2 := by
    rcases hDir with h | h
    · rw [← h]
    · rw [← h]
      exact segment_symm ℝ _ _
  have hAT : T ⊆ a.source := by
    intro v hv
    have hh := F.closure_source f (F.closed_path_subset_face_closure ⟨f,k⟩ hv)
    rwa [hChart,materialComplexChart_source] at hh
  have hChartT : a '' T = segment ℝ p q := by
    have hSel (v : ℂ) (hv : v ∈ segment ℝ z w) :
        L v = a ((F.chart f).symm v) := by
      have hvT : v ∈ (materialComplexChart a).target := by
        rw [← hChart]
        exact F.segment_target f k (hDirClosed ▸ hv)
      rw [hChart]
      exact (a.right_inv ((mem_materialComplexChart_target_iff a v).1 hvT)).symm
    have haff : L '' segment ℝ z w = segment ℝ p q :=
      image_segment ℝ L.toLinearEquiv.toLinearMap.toAffineMap z w
    change a '' (F.path ⟨f,k⟩ '' I) = _
    rw [F.image_closed_path,← hDirClosed,image_image,← haff]
    exact (show EqOn (a ∘ (F.chart f).symm) L (segment ℝ z w) from
      fun v hv ↦ (hSel v hv).symm).image_eq
  have hxE : x ∈ e.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hxS,show a x ∈ b.source by rw [hax]; exact hpB⟩
  refine ⟨e,δ,hδ,hxE,?_,?_,?_⟩
  · rw [OpenPartialHomeomorph.trans_apply,hax]
    exact hTip
  · rw [OpenPartialHomeomorph.trans_target,inter_eq_left.mpr _,hBT]
    exact fun v hv ↦ hbT (b.map_target hv)
  · intro u hu
    have huS : u ∈ a.source := hu.1
    have huB : a u ∈ b.source := hu.2
    have huW := hBW huB
    have huΩ := hWΩ huW
    have huV' : u ∈ V' := by
      obtain ⟨v,hv,hva⟩ := huΩ.1
      exact a.injOn (hV'S hv) huS hva ▸ hv
    have hProj : e u = (g (a u) - g p,h (a u) - h p) := hRead huB
    rw [hP,sub_zero] at hProj
    have hg' : g (a u) = D.faceScoreSide seed i * D.score i u := by
      change D.faceScoreSide seed i * D.score i (S.inverse j (a u)) = _
      rw [S.inverse_eq j (a.map_source huS),a.left_inv huS]
    have hA : u ∈ A ↔ 0 < (e u).1 := by
      rw [hProj]
      change u ∈ A ↔ 0 < g (a u)
      rw [hg',← hFace u huV'.1.1]
      refine ⟨fun hu ↦ hu.1,fun hu ↦ ⟨hu,?_⟩⟩
      intro hPast
      obtain ⟨d,hd⟩ := mem_iUnion.mp hPast
      exact huV'.1.2 (mem_iUnion.mpr ⟨⟨d.val,fun he ↦ (ne_of_lt d.property) (congrArg Fin.val he)⟩,hd⟩)
    have hG : u ∈ D.graph ↔ (e u).1 = 0 := by
      rw [hProj]
      change u ∈ D.graph ↔ g (a u) = 0
      rw [hg']
      have hs : D.faceScoreSide seed i ≠ 0 := by
        rcases D.faceScoreSide_eq seed i with h | h <;> rw [h] <;> norm_num
      rw [mul_eq_zero,or_iff_right hs]
      constructor
      · intro hu
        obtain ⟨l,hl⟩ := mem_iUnion.mp hu
        by_cases he : l = i
        · exact he ▸ hl
        · exact ((mem_iInter.mp huV'.2 ⟨l,he⟩) hl).elim
      · exact fun h ↦ mem_iUnion.mpr ⟨i,h⟩
    have hT : u ∈ T ↔ 0 ≤ (e u).1 ∧ (e u).2 = 0 := by
      have hT' : u ∈ T ↔ a u ∈ segment ℝ p q := by
        rw [← hChartT]
        exact ⟨mem_image_of_mem a,fun ⟨v,hv,hvu⟩ ↦ a.injOn (hAT hv) huS hvu ▸ hv⟩
      have hEnd : a u ≠ q := huΩ.2
      have hOpen : a u ∈ openSegment ℝ p q ↔ 0 < (e u).1 ∧ (e u).2 = 0 := by
        calc
          _ ↔ g p < g (a u) ∧ h (a u) = h p := hTrace (a u) huW
          _ ↔ _ := by rw [hProj,hP]; simp only [sub_eq_zero]
      rw [hT',segment_eq_image_lineMap,openSegment_eq_image_lineMap] at *
      constructor
      · rintro ⟨t,ht,hte⟩
        rcases lt_or_eq_of_le ht.1 with ha | ha
        · have h1 : t < 1 := lt_of_le_of_ne ht.2 (fun he ↦ hEnd (hte ▸ he ▸ lineMap_apply_one p q))
          obtain ⟨hpos,heq⟩ := hOpen.mp ⟨t,⟨ha,h1⟩,hte⟩
          exact ⟨hpos.le,heq⟩
        · have he : a u = p := by rw [← hte,← ha,lineMap_apply_zero]
          have hE : e u = 0 := by change b (a u) = 0; rw [he,hTip]
          rw [hE]
          exact ⟨le_rfl,rfl⟩
      · rintro ⟨hPos,hZero'⟩
        rcases lt_or_eq_of_le hPos with hPos | hEq
        · obtain ⟨t,ht,hte⟩ := hOpen.mpr ⟨hPos,hZero'⟩
          exact ⟨t,Ioo_subset_Icc_self ht,hte⟩
        · have he : e u = 0 := Prod.ext hEq.symm hZero'
          have he' : b (a u) = b p := he.trans hTip.symm
          have hp' := b.injOn huB hpB he'
          exact ⟨0,⟨le_rfl,zero_le_one⟩,(lineMap_apply_zero p q).trans hp'.symm⟩
    refine ⟨hA,?_,hG,hT⟩
    rw [Set.mem_sdiff,hA,hT]
    exact ⟨fun h ↦ ⟨h.1,fun he ↦ h.2 ⟨h.1.le,he⟩⟩,
      fun h ↦ ⟨h.1,fun he ↦ h.2 he.2⟩⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

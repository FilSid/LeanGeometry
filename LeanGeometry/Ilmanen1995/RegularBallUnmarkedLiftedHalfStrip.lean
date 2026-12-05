module

public import LeanGeometry.Ilmanen1995.RegularBallPrefixLocalGeometry
import all LeanGeometry.Ilmanen1995.RegularBallUnmarkedVertexBankLimits

/-! # Lifted half-strip charts on the smooth original material frontier -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
set_option quotPrecheck false in
local notation "Half" => ℝ × ↥(Ici (0 : ℝ))
set_option quotPrecheck false in
local notation "origin" => ((0 : ℝ), (⟨0,le_rfl⟩ : ↥(Ici (0 : ℝ))))

private theorem openSubtype_homeomorph_extension {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}
    (hS : IsOpen S) (hT : IsOpen T) (u : S) (H : S ≃ₜ T) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = S ∧ e.target = T ∧
      ∀ z : S, e z.val = (H z).val := by
  let S' : TopologicalSpace.Opens X := ⟨S,hS⟩
  let T' : TopologicalSpace.Opens Y := ⟨T,hT⟩
  let inclS := S'.openPartialHomeomorphSubtypeCoe ⟨u⟩
  let inclT := T'.openPartialHomeomorphSubtypeCoe ⟨H u⟩
  let e := inclS.symm.trans (H.toOpenPartialHomeomorph.trans inclT)
  have hInclSSource : inclS.source = univ := rfl
  have hInclTSource : inclT.source = univ := rfl
  have hInclSTarget : inclS.target = S := S'.openPartialHomeomorphSubtypeCoe_target ⟨u⟩
  have hInclTTarget : inclT.target = T := T'.openPartialHomeomorphSubtypeCoe_target ⟨H u⟩
  refine ⟨e,?_,?_,?_⟩
  · simp [e,hInclSTarget,hInclTSource]
  · simp [e,hInclSSource,hInclTTarget]
  · intro z
    have hl : inclS.symm z.val = z := inclS.left_inv (hInclSSource.symm ▸ mem_univ _)
    change (H (inclS.symm z.val)).val = _
    rw [hl]

namespace UnmarkedVertexBankChart

variable {M : Type*} [TopologicalSpace M] {A G : Set M} {x : M}
  (B : UnmarkedVertexBankChart A G x)

/-- The entire open lifted window of one smooth material shore has
half-strip coordinates. The boundary is the zero-height face, and the
material projection is the given native chart with its axes exchanged. -/
public theorem exists_cutOpen_openHalfStrip :
    ∃ e : OpenPartialHomeomorph Half (MaterialCutOpen A),
      e.source = {q | q.2.val < B.radius ∧ q.1 ∈ Ioo (-B.radius) B.radius} ∧
      e.target = MaterialCutOpen.lift B.window B.shore ∧
      origin ∈ e.source ∧ (e origin).project.val = x ∧
      ∀ q ∈ e.source, (e q).project.val = B.chart (q.2.val,q.1) ∧
        (e q ∈ MaterialCutOpen.boundary A ↔ q.2.val = 0) ∧
        ((e q).project.val ∈ G ↔ q.2.val = 0) := by
  let R := B.radius
  let c := B.chart
  let S : Set Half := {q | q.2.val < R ∧ q.1 ∈ Ioo (-R) R}
  let T : Set (MaterialCutOpen A) := MaterialCutOpen.lift B.window B.shore
  let coord (q : Half) : Plane := (q.2.val,q.1)
  let W : Set Plane := Ioo (-R) R ×ˢ Ioo (-R) R
  let O : Set Plane := Ioo 0 R ×ˢ Ioo (-R) R
  have hR : 0 < R := B.radius_pos
  have hO : O ⊆ W := fun _ h ↦ ⟨⟨(neg_neg_of_pos hR).trans h.1.1,h.1.2⟩,h.2⟩
  have hWS : W ⊆ c.source :=
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans B.closed_box_source
  have hOS : O ⊆ c.source := hO.trans hWS
  have hWOpen : IsOpen B.window := c.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hWS
  have hOOpen : IsOpen B.shore := c.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hOS
  have hTOpen : IsOpen T := MaterialCutOpen.isOpen_lift hWOpen hOOpen
  have hSOpen : IsOpen S := by
    exact (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_Ioo.preimage continuous_fst)
  have hOrigin : origin ∈ S := ⟨hR,neg_neg_of_pos hR,hR⟩
  have hCoord (q : S) : coord q.val ∈ W :=
    ⟨⟨(neg_neg_of_pos hR).trans_le q.val.2.property,q.property.1⟩,q.property.2⟩
  have hWin (q : S) : c (coord q.val) ∈ B.window := mem_image_of_mem _ (hCoord q)
  have hCl (q : S) : c (coord q.val) ∈ closure B.shore := by
    apply mem_closure_image (c.continuousAt (hWS (hCoord q)))
    rw [closure_prod_eq,closure_Ioo hR.ne]
    exact ⟨⟨q.val.2.property,q.property.1.le⟩,subset_closure q.property.2⟩
  let f (q : S) : T := ⟨B.liftAt (hWin q) (hCl q),hWin q,B.liftAt_isOn (hWin q) (hCl q)⟩
  have hf (q : S) : (f q).val.project.val = c (coord q.val) := rfl
  have hcb (p : T) : p.val.project.val ∈ c.target := by
    obtain ⟨q,hq,he⟩ := p.property.1
    exact he ▸ c.map_source (hWS hq)
  have hbox (p : T) : c.symm p.val.project.val ∈ W := by
    obtain ⟨q,hq,he⟩ := p.property.1
    rwa [← he,c.left_inv (hWS hq)]
  have hNonneg (p : T) : 0 ≤ (c.symm p.val.project.val).1 := by
    by_contra! hNeg
    have hNear : ∀ᶠ z in 𝓝 p.val.project.val, (c.symm z).1 < 0 :=
      ((c.symm.continuousAt (hcb p)).fst).preimage_mem_nhds (Iio_mem_nhds hNeg)
    have hCl := MaterialBankGerm.mem_closure_of_isOn p.property.2
    obtain ⟨z,hz,hn⟩ := ((mem_closure_iff_frequently.mp hCl).and_eventually hNear).exists
    obtain ⟨q,hq,rfl⟩ := hz
    rw [c.left_inv (hOS hq)] at hn
    exact (not_lt_of_ge hq.1.1.le) hn
  let g (p : T) : S :=
    ⟨((c.symm p.val.project.val).2,⟨(c.symm p.val.project.val).1,hNonneg p⟩),
      (hbox p).1.2,(hbox p).2⟩
  have hg (p : T) : coord (g p).val = c.symm p.val.project.val := by
    exact Prod.ext rfl rfl
  have hInvLeft (q : S) : g (f q) = q := by
    apply Subtype.ext
    apply Prod.ext
    · change (c.symm (c (coord q.val))).2 = q.val.1
      rw [c.left_inv (hWS (hCoord q))]
    · apply Subtype.ext
      change (c.symm (c (coord q.val))).1 = q.val.2.val
      rw [c.left_inv (hWS (hCoord q))]
  have hUnique {y : M} (hyW : y ∈ B.window) (hyQ : y ∈ closure B.shore)
      (u : MaterialCutOpen A) (hProj : u.project.val = y) (hShore : u.side.IsOn B.shore) :
      u = B.liftAt hyW hyQ := by
    rcases u with ⟨⟨w,hw⟩,b⟩
    change w = y at hProj
    subst w
    exact congrArg (MaterialCutOpen.mk ⟨y,hw⟩) (b.eq_of_isOn_centered_bank (B.centeredAt hyW hyQ) () hShore)
  have hInvRight (p : T) : f (g p) = p := by
    have hp : p.val.project.val = c (coord (g p).val) := by
      rw [hg,c.right_inv (hcb p)]
    exact Subtype.ext (hUnique (hWin (g p)) (hCl (g p)) p.val hp p.property.2).symm
  have hCoordC : Continuous (fun q : S ↦ coord q.val) :=
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).comp continuous_subtype_val
  have hC : Continuous (fun q : S ↦ c (coord q.val)) :=
    c.continuousOn.comp_continuous hCoordC (fun q ↦ hWS (hCoord q))
  have hfC : Continuous f := by
    apply (continuous_iff_continuousAt).mpr
    intro q
    exact tendsto_subtype_rng.mpr (B.tendsto_liftAt hWin hCl (hWin q) (hCl q) (hC.continuousAt (x := q)).tendsto)
  have hgC : Continuous g := by
    have h := c.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp MaterialCutOpen.continuous_project).comp continuous_subtype_val) hcb
    exact (h.snd.prodMk (h.fst.subtype_mk hNonneg)).subtype_mk _
  let H : S ≃ₜ T := ⟨⟨f,g,hInvLeft,hInvRight⟩,hfC,hgC⟩
  obtain ⟨e,hSource,hTarget,hMap⟩ := openSubtype_homeomorph_extension hSOpen hTOpen ⟨origin,hOrigin⟩ H
  have h0 : origin ∈ e.source := hSource.symm ▸ hOrigin
  have hRead (q : Half) (hq : q ∈ e.source) : (e q).project.val = c (coord q) :=
    (congrArg (fun p : MaterialCutOpen A ↦ p.project.val) (hMap ⟨q,hSource ▸ hq⟩)).trans (hf _)
  refine ⟨e,hSource,hTarget,h0,(hRead origin h0).trans B.center,?_⟩
  intro q hq
  let z := coord q
  have hz : z ∈ W := hCoord ⟨q,hSource ▸ hq⟩
  have he := hRead q hq
  have hMat : c z ∈ A ↔ 0 < q.2.val := by
    constructor
    · intro h
      obtain ⟨w,hw,hEq⟩ := B.face_eq ▸ (show c z ∈ B.window ∩ A from ⟨mem_image_of_mem _ hz,h⟩)
      change 0 < z.1
      rw [← c.injOn (hOS hw) (hWS hz) hEq]
      exact hw.1.1
    · intro h
      have hWinA : c z ∈ B.window ∩ A := by
        rw [B.face_eq]
        exact mem_image_of_mem _ ⟨⟨h,hz.1.2⟩,hz.2⟩
      exact hWinA.2
  have hInt : c z ∈ interior A ↔ 0 < q.2.val := by
    refine ⟨fun h ↦ hMat.mp (interior_subset h),fun h ↦ ?_⟩
    have hzO : z ∈ O := ⟨⟨h,hz.1.2⟩,hz.2⟩
    exact interior_maximal (B.face_eq.symm.trans_subset inter_subset_right) hOOpen (mem_image_of_mem _ hzO)
  have hGraph : c z ∈ G ↔ q.2.val = 0 := by
    constructor
    · intro h
      obtain ⟨w,hw,hwz⟩ := B.graph_eq ▸
        (show c z ∈ B.window ∩ G from ⟨mem_image_of_mem _ hz,h⟩)
      have hw₀ : w.1 = 0 := mem_singleton_iff.mp hw.1
      have hwW : w ∈ W := ⟨⟨hw₀.symm ▸ neg_neg_of_pos hR,hw₀.symm ▸ hR⟩,hw.2⟩
      change z.1 = 0
      rwa [← c.injOn (hWS hwW) (hWS hz) hwz]
    · intro h
      exact (B.graph_eq.symm ▸ (show c z ∈ c '' ({0} ×ˢ Ioo (-R) R) from
        mem_image_of_mem _ ⟨h,hz.2⟩)).2
  refine ⟨he,?_,he ▸ hGraph⟩
  change (e q).project.val ∈ frontier A ↔ q.2.val = 0
  rw [he,frontier,Set.mem_sdiff,hInt]
  have hclA : c z ∈ closure A := he ▸ (e q).project.property
  rw [and_iff_right hclA]
  refine ⟨fun h ↦ (le_of_not_gt h).antisymm q.2.property,?_⟩
  intro h
  rw [h]
  exact lt_irrefl _

end UnmarkedVertexBankChart

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : ProperImmersedSurfaceSlice M E}
  {y : E} {r : ℝ} (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- At a regular original boundary visit of any actual prefix which has
no active slit on this shore, the native material coordinates give a
half-strip centered at that visit. Its positive height is exactly the
open face under the canonical interior embedding. -/
public theorem exists_cutOpen_prefix_unmarked_halfStrip (hr : 0 ≤ r)
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (depth j : ℕ)
    (hChart : F.chart f = materialComplexChart (S.charts j)) (i : Option (Fin D.n))
    (hC2 : ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (v : MaterialCutOpen (F.prefixFace f depth))
    (hi : D.score i v.project.val = 0) (hOnly : ∀ k, k ≠ i → D.score k v.project.val ≠ 0)
    (hNo : v.project.val ∉ F.prefixClosedSlits f depth) :
    let A := F.prefixFace f depth
    let hLC := ChartedSpace.locallyConnectedSpace Plane M
    let hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
    let hA : IsOpen A := @MaterialFaceSlitFamily.isOpen_prefixFace M _ U F f hLC hU depth
    ∃ e : OpenPartialHomeomorph Half (MaterialCutOpen A),
      origin ∈ e.source ∧ e origin = v ∧
      (∀ q ∈ e.source, e q ∈ MaterialCutOpen.boundary A ↔ q.2.val = 0) ∧
      (∀ q ∈ e.source, e q ∉ range (@MaterialCutOpen.ofInterior M _ hLC A hA) ↔ q.2.val = 0) ∧
      ∀ q ∈ e.source, (e q).project.val ∈ D.graph ↔ q.2.val = 0 := by
  intro A hLC hU hA
  let : LocallyConnectedSpace M := hLC
  have hCl := closure_mono (show A ⊆ connectedComponentIn U (F.representative f).val from sdiff_subset)
    v.project.property
  have hj : v.project.val ∈ (S.charts j).source := by
    simpa only [hChart,materialComplexChart_source] using F.closure_source f hCl
  obtain ⟨B,_⟩ := D.exists_prefix_unmarkedVertexBankChart hr F f depth j i hC2 hCl hj hi hOnly hNo
  obtain ⟨e,_,hTarget,h0,hCenter,hRead⟩ := B.exists_cutOpen_openHalfStrip
  have hLifted : e origin ∈ MaterialCutOpen.lift B.window B.shore := by
    rw [← hTarget]
    exact e.map_source h0
  have hWin : v.project.val ∈ B.window :=
    Eq.mp (congrArg (fun z : M ↦ z ∈ B.window) hCenter) hLifted.1
  have hShore : v.project.val ∈ closure B.shore :=
    Eq.mp (congrArg (fun z : M ↦ z ∈ closure B.shore) hCenter)
      (MaterialBankGerm.mem_closure_of_isOn hLifted.2)
  let C := B.centeredAt hWin hShore
  let E := MaterialCutOpen.projectFiberEquivBank v.project C
  have hv : e origin = v := by
    let a : {w : MaterialCutOpen A // w.project = v.project} := ⟨e origin,Subtype.ext hCenter⟩
    let b : {w : MaterialCutOpen A // w.project = v.project} := ⟨v,rfl⟩
    exact congrArg Subtype.val (E.injective (Subsingleton.elim (E a) (E b)))
  refine ⟨e,h0,hv,fun q hq ↦ (hRead q hq).2.1,?_,fun q hq ↦ (hRead q hq).2.2⟩
  intro q hq
  change e q ∈ (range (MaterialCutOpen.ofInterior hA))ᶜ ↔ q.2.val = 0
  rw [← MaterialCutOpen.boundary_eq_compl_range_ofInterior hA]
  exact (hRead q hq).2.1

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995

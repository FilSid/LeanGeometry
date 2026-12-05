module

public import LeanGeometry.Ilmanen1995.RegularBallPrefixCutOpen
public import LeanGeometry.Ilmanen1995.RegularBallUnmarkedLiftedHalfStrip
import all LeanGeometry.Ilmanen1995.RegularBallUnmarkedLiftedHalfStrip

/-! # A half-space chart at an actual original crossing shore -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
set_option quotPrecheck false in
local notation "Half" => ℝ × ↥(Ici (0 : ℝ))
set_option quotPrecheck false in
local notation "origin" => ((0 : ℝ), (⟨0,Set.mem_Ici.mpr le_rfl⟩ : ↥(Ici (0 : ℝ))))

private def axisSign (s : Bool) (x : ℝ) : ℝ := if s then x else -x

private theorem axisSign_involutive (s : Bool) (x : ℝ) : axisSign s (axisSign s x) = x := by
  cases s <;> simp [axisSign]

private theorem continuous_axisSign (s : Bool) : Continuous (axisSign s) := by
  cases s
  · exact continuous_neg
  · exact continuous_id

private theorem mem_crossingOpenHalf_signed {b x : ℝ} (s : Bool) :
    x ∈ crossingOpenHalf b s ↔ 0 < axisSign s x ∧ axisSign s x < b := by
  cases s
  · change (-b < x ∧ x < 0) ↔ (0 < -x ∧ -x < b)
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  · rfl

private theorem crossingOpenHalf_subset {b : ℝ} (hb : 0 < b) (s : Bool) :
    crossingOpenHalf b s ⊆ Ioo (-b) b := by
  cases s
  · exact fun _ h ↦ ⟨h.1,h.2.trans hb⟩
  · exact fun _ h ↦ ⟨(neg_neg_of_pos hb).trans h.1,h.2⟩

private theorem axisSign_mem_closure_crossingOpenHalf {b x : ℝ} (hb : 0 < b) (s : Bool)
    (h₀ : 0 ≤ x) (hb' : x < b) : axisSign s x ∈ closure (crossingOpenHalf b s) := by
  cases s
  · change -x ∈ closure (Ioo (-b) 0)
    rw [closure_Ioo (neg_lt_zero.mpr hb).ne]
    exact ⟨neg_le_neg hb'.le,neg_nonpos.mpr h₀⟩
  · change x ∈ closure (Ioo 0 b)
    rw [closure_Ioo hb.ne]
    exact ⟨h₀,hb'.le⟩

private def unfoldQuadrant (u : Half) : Plane :=
  (u.2.val + max u.1 0,u.2.val + max (-u.1) 0)

private theorem continuous_unfoldQuadrant : Continuous unfoldQuadrant := by
  unfold unfoldQuadrant
  fun_prop

private theorem unfoldQuadrant_nonneg (u : Half) : 0 ≤ (unfoldQuadrant u).1 ∧ 0 ≤ (unfoldQuadrant u).2 :=
  ⟨add_nonneg u.2.property (le_max_right _ _),add_nonneg u.2.property (le_max_right _ _)⟩

private theorem unfoldQuadrant_read (u : Half) :
    (unfoldQuadrant u).1 - (unfoldQuadrant u).2 = u.1 ∧
      min (unfoldQuadrant u).1 (unfoldQuadrant u).2 = u.2.val := by
  unfold unfoldQuadrant
  rcases le_total 0 u.1 with h | h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero,min_eq_right (le_add_of_nonneg_right h)]
    exact ⟨by ring,rfl⟩
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),add_zero,min_eq_left (le_add_of_nonneg_right (neg_nonneg.mpr h))]
    exact ⟨by ring,rfl⟩

private theorem unfoldQuadrant_inverse (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    unfoldQuadrant (a-b,⟨min a b,le_min ha hb⟩) = (a,b) := by
  unfold unfoldQuadrant
  apply Prod.ext
  · change min a b + max (a-b) 0 = a
    rcases le_total a b with h | h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]; ring
  · change min a b + max (-(a-b)) 0 = b
    rcases le_total a b with h | h
    · rw [min_eq_left h,max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr h))]; ring
    · rw [min_eq_right h,max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr h)),add_zero]

namespace MaterialCutOpen

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : Set M} {x : M} {ι : Type}

/-- A genuine open quadrant bank gives a half-space chart of the lifted
shore. The two physical rays retain distinct tangential signs, and height
zero is exactly the physical axes. -/
public theorem exists_openHalfStrip_of_quadrant_bank
    (B : MaterialCenteredBankFamily A x ι) (i : ι)
    (c : OpenPartialHomeomorph Plane M) (b : ℝ) (hb : 0 < b) (s t : Bool)
    (hSource : Ioo (-b) b ×ˢ Ioo (-b) b ⊆ c.source)
    (hWindow : B.banks.window = c '' (Ioo (-b) b ×ˢ Ioo (-b) b))
    (hBank : B.banks.bank i = c '' (crossingOpenHalf b s ×ˢ crossingOpenHalf b t))
    (hLocal : ∀ z : ↥(closure A), ∃ J : Type, Finite J ∧ Nonempty (MaterialCenteredBankFamily A z.val J)) :
    ∃ e : OpenPartialHomeomorph Half (MaterialCutOpen A),
      e.target = lift B.banks.window (B.banks.bank i) ∧ origin ∈ e.source ∧
      ∀ u ∈ e.source,
        let w := c.symm (e u).project.val
        (e u).project.val = c w ∧ w ∈ Ioo (-b) b ×ˢ Ioo (-b) b ∧
        ((if s then w.1 else -w.1) = u.2.val + max u.1 0) ∧
        ((if t then w.2 else -w.2) = u.2.val + max (-u.1) 0) ∧
        (w.1 = 0 ∨ w.2 = 0 ↔ u.2.val = 0) := by
  classical
  let W := Ioo (-b) b ×ˢ Ioo (-b) b
  let O := crossingOpenHalf b s ×ˢ crossingOpenHalf b t
  let T : Set (MaterialCutOpen A) := lift B.banks.window (B.banks.bank i)
  let S : Set Half := {u | (unfoldQuadrant u).1 < b ∧ (unfoldQuadrant u).2 < b}
  let coord (u : Half) : Plane := (axisSign s (unfoldQuadrant u).1,axisSign t (unfoldQuadrant u).2)
  have hO : O ⊆ W := Set.prod_mono (crossingOpenHalf_subset hb _) (crossingOpenHalf_subset hb _)
  have hOS : O ⊆ c.source := hO.trans hSource
  have hTC : IsOpen T := isOpen_lift B.banks.isOpen_window (B.banks.open_bank i)
  have hSC : IsOpen S := (isOpen_Iio.preimage continuous_unfoldQuadrant.fst).inter
    (isOpen_Iio.preimage continuous_unfoldQuadrant.snd)
  have hOrigin : origin ∈ S := by simpa [S,unfoldQuadrant] using And.intro hb hb
  have hW (u : S) : coord u.val ∈ W := by
    have hSide {v : ℝ} (hv : 0 ≤ v) (hv' : v < b) (d : Bool) : axisSign d v ∈ Ioo (-b) b := by
      cases d
      · exact ⟨neg_lt_neg hv',(neg_nonpos.mpr hv).trans_lt hb⟩
      · exact ⟨(neg_neg_of_pos hb).trans_le hv,hv'⟩
    exact ⟨hSide (unfoldQuadrant_nonneg u.val).1 u.property.1 s,
      hSide (unfoldQuadrant_nonneg u.val).2 u.property.2 t⟩
  have hWin (u : S) : c (coord u.val) ∈ B.banks.window := hWindow.symm ▸ mem_image_of_mem _ (hW u)
  have hClBank (u : S) : c (coord u.val) ∈ closure (B.banks.bank i) := by
    rw [hBank]
    apply mem_closure_image (c.continuousAt (hSource (hW u)))
    rw [closure_prod_eq]
    exact ⟨axisSign_mem_closure_crossingOpenHalf hb _ (unfoldQuadrant_nonneg u.val).1 u.property.1,
      axisSign_mem_closure_crossingOpenHalf hb _ (unfoldQuadrant_nonneg u.val).2 u.property.2⟩
  have hSub : B.banks.bank i ⊆ A :=
    (subset_iUnion B.banks.bank i).trans (B.banks.union_bank ▸ inter_subset_right)
  let base (u : S) : ↥(closure A) := ⟨c (coord u.val),closure_mono hSub (hClBank u)⟩
  have hUnique (u : S) : ∃! g : MaterialBankGerm A (base u).val, g.IsOn (B.banks.bank i) := by
    obtain ⟨J,_,⟨C⟩⟩ := hLocal (base u)
    have hConv (d : Bool) : Convex ℝ (crossingOpenHalf b d) := by cases d <;> exact convex_Ioo _ _
    exact existsUnique_isOn_of_convex_bank B.banks i C (hWin u) (hClBank u)
      c ((hConv s).prod (hConv t)) hOS hBank (c.map_source (hSource (hW u)))
  let f (u : S) : T := ⟨⟨base u,(hUnique u).exists.choose⟩,hWin u,(hUnique u).exists.choose_spec⟩
  have hFRead (u : S) : (f u).val.project.val = c (coord u.val) := rfl
  have hBaseC : Continuous base := by
    apply Continuous.subtype_mk
    exact c.continuousOn.comp_continuous
      (((continuous_axisSign s).comp continuous_unfoldQuadrant.fst).prodMk
        ((continuous_axisSign t).comp continuous_unfoldQuadrant.snd) |>.comp continuous_subtype_val)
      (fun u ↦ hSource (hW u))
  have hfC : Continuous f := by
    apply Continuous.subtype_mk
    refine continuous_of_unique_project_on_bank hBaseC (fun u ↦ (f u).val) (fun _ ↦ rfl)
      B.banks i (fun u ↦ (f u).property) ?_ (isProperMap_project hLocal).isClosedMap
    rintro u ⟨q,g⟩ hq hg
    change q = base u at hq
    subst q
    exact congrArg (MaterialCutOpen.mk (base u))
      ((hUnique u).unique hg.2 (hUnique u).exists.choose_spec)
  let cw (p : T) := c.symm p.val.project.val
  have hpT (p : T) : p.val.project.val ∈ c.target := by
    obtain ⟨z,hz,hEq⟩ := hWindow ▸ p.property.1
    exact hEq ▸ c.map_source (hSource hz)
  have hcw (p : T) : cw p ∈ W := by
    obtain ⟨z,hz,hEq⟩ := hWindow ▸ p.property.1
    change c.symm p.val.project.val ∈ W
    rwa [← hEq,c.left_inv (hSource hz)]
  have hNonneg (p : T) (a : Bool) :
      0 ≤ if a then axisSign s (cw p).1 else axisSign t (cw p).2 := by
    let h (y : M) : ℝ := if a then axisSign s (c.symm y).1 else axisSign t (c.symm y).2
    have hh : ContinuousAt h p.val.project.val := by
      cases a
      · exact (continuous_axisSign t).continuousAt.comp_of_eq (c.symm.continuousAt (hpT p)).snd rfl
      · exact (continuous_axisSign s).continuousAt.comp_of_eq (c.symm.continuousAt (hpT p)).fst rfl
    change 0 ≤ h p.val.project.val
    by_contra! hn
    have hpCl := MaterialBankGerm.mem_closure_of_isOn p.property.2
    obtain ⟨z,hz,hNeg⟩ := ((mem_closure_iff_frequently.mp hpCl).and_eventually
      (hh.preimage_mem_nhds (Iio_mem_nhds hn))).exists
    obtain ⟨w,hw,rfl⟩ := hBank ▸ hz
    change h (c w) < 0 at hNeg
    have hval : 0 < h (c w) := by
      dsimp [h]
      rw [c.left_inv (hOS hw)]
      cases a
      · exact ((mem_crossingOpenHalf_signed t).mp hw.2).1
      · exact ((mem_crossingOpenHalf_signed s).mp hw.1).1
    exact hval.not_gt hNeg
  let a₁ (p : T) := axisSign s (cw p).1
  let a₂ (p : T) := axisSign t (cw p).2
  let raw (p : T) : Half := (a₁ p-a₂ p,⟨min (a₁ p) (a₂ p),le_min (hNonneg p true) (hNonneg p false)⟩)
  have hInv (p : T) : unfoldQuadrant (raw p) = (a₁ p,a₂ p) :=
    unfoldQuadrant_inverse _ _ (hNonneg p true) (hNonneg p false)
  let g (p : T) : S := ⟨raw p,by
    change (unfoldQuadrant (raw p)).1 < b ∧ (unfoldQuadrant (raw p)).2 < b
    rw [hInv]
    refine ⟨?_,?_⟩
    · cases s <;> dsimp [a₁,axisSign]
      · exact neg_lt.mp (hcw p).1.1
      · exact (hcw p).1.2
    · cases t <;> dsimp [a₂,axisSign]
      · exact neg_lt.mp (hcw p).2.1
      · exact (hcw p).2.2⟩
  have hgRead (p : T) : coord (g p).val = cw p := by
    change (axisSign s (unfoldQuadrant (raw p)).1,axisSign t (unfoldQuadrant (raw p)).2) = _
    rw [hInv]
    exact Prod.ext (axisSign_involutive _ _) (axisSign_involutive _ _)
  have hInvRight (p : T) : f (g p) = p := by
    have hp : (f (g p)).val.project = p.val.project := Subtype.ext (by
      rw [hFRead,hgRead]; exact c.right_inv (hpT p))
    rcases p with ⟨⟨y,k⟩,hk⟩
    generalize hq : g ⟨⟨y,k⟩,hk⟩ = u at hp ⊢
    change base u = y at hp
    subst y
    exact Subtype.ext (congrArg (MaterialCutOpen.mk (base u))
      ((hUnique u).unique (hUnique u).exists.choose_spec hk.2))
  have hInvLeft (u : S) : g (f u) = u := by
    have hRead : cw (f u) = coord u.val := by
      change c.symm (c (coord u.val)) = coord u.val
      exact c.left_inv (hSource (hW u))
    have ha : a₁ (f u) = (unfoldQuadrant u.val).1 := by
      dsimp [a₁]; rw [hRead]; exact axisSign_involutive _ _
    have hb' : a₂ (f u) = (unfoldQuadrant u.val).2 := by
      dsimp [a₂]; rw [hRead]; exact axisSign_involutive _ _
    apply Subtype.ext
    apply Prod.ext
    · change a₁ (f u)-a₂ (f u) = u.val.1
      rw [ha,hb']; exact (unfoldQuadrant_read u.val).1
    · apply Subtype.ext
      change min (a₁ (f u)) (a₂ (f u)) = u.val.2.val
      rw [ha,hb']; exact (unfoldQuadrant_read u.val).2
  have hgC : Continuous g := by
    have h := c.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp continuous_project).comp continuous_subtype_val) hpT
    have h₁ : Continuous a₁ := (continuous_axisSign s).comp h.fst
    have h₂ : Continuous a₂ := (continuous_axisSign t).comp h.snd
    exact ((h₁.sub h₂).prodMk ((h₁.min h₂).subtype_mk _)).subtype_mk _
  let H : S ≃ₜ T := ⟨⟨f,g,hInvLeft,hInvRight⟩,hfC,hgC⟩
  obtain ⟨e,hES,hET,hE⟩ := openSubtype_homeomorph_extension hSC hTC ⟨origin,hOrigin⟩ H
  refine ⟨e,hET,hES.symm ▸ hOrigin,?_⟩
  intro u hu
  let q : S := ⟨u,hES ▸ hu⟩
  have hEq : e u = (f q).val := hE q
  rw [hEq]
  have hw : c.symm (f q).val.project.val = coord u := by
    rw [hFRead,c.left_inv (hSource (hW q))]
  rw [hw]
  refine ⟨hFRead q,hW q,axisSign_involutive _ _,axisSign_involutive _ _,?_⟩
  have hs0 (v : ℝ) (d : Bool) : axisSign d v = 0 ↔ v = 0 := by cases d <;> simp [axisSign]
  change axisSign s (unfoldQuadrant u).1 = 0 ∨ axisSign t (unfoldQuadrant u).2 = 0 ↔ u.2.val = 0
  rw [hs0,hs0,← (unfoldQuadrant_read u).2,min_eq_iff]
  rcases unfoldQuadrant_nonneg u with ⟨h₁,h₂⟩
  aesop

end MaterialCutOpen

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ} (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- At every chosen visit of a genuine original crossing and at every
prefix, its own physical quadrant gives a centered half-space chart.
The two original score rays remain opposite signed boundary directions. -/
public theorem exists_cutOpen_prefix_crossing_halfStrip (hr : 0 ≤ r)
    (F : MaterialFaceSlitFamily U)
    (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val) (F.cuts f))
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (f : ConnectedComponents ↥U) (depth : ℕ) (v : MaterialCutOpen (F.prefixFace f depth))
    {i k : Option (Fin D.n)} (hik : i ≠ k)
    (hi : D.score i v.project.val = 0) (hk : D.score k v.project.val = 0) :
    let A := F.prefixFace f depth
    let hLC := ChartedSpace.locallyConnectedSpace Plane M
    let hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
    let hA : IsOpen A := @MaterialFaceSlitFamily.isOpen_prefixFace M _ U F f hLC hU depth
    ∃ e : OpenPartialHomeomorph Half (MaterialCutOpen A),
      origin ∈ e.source ∧ e origin = v ∧
      (∀ q ∈ e.source, e q ∈ MaterialCutOpen.boundary A ↔ q.2.val = 0) ∧
      (∀ q ∈ e.source, e q ∉ range (@MaterialCutOpen.ofInterior M _ hLC A hA) ↔ q.2.val = 0) ∧
      (∀ q ∈ e.source, (e q).project.val ∈ D.graph ↔ q.2.val = 0) ∧
      (∀ q ∈ e.source, q.2.val = 0 →
        (D.score i (e q).project.val = 0 ↔ q.1 ≤ 0) ∧
        (D.score k (e q).project.val = 0 ↔ 0 ≤ q.1)) := by
  intro A hLC hU hA
  let : LocallyConnectedSpace M := hLC
  obtain ⟨P,hP⟩ := D.exists_prefixCrossingBanks hr F j hCharts hMin hC2 hik hi hk
  obtain ⟨B,hW,hB⟩ := hP f depth
  let b := P.crossing.radius / 2
  have hb : 0 < b := half_pos P.crossing.radius_pos
  let c := P.crossing.chart.symm
  let a := (MaterialBankGerm.equivBank B).symm v.side
  have hV : v.side = MaterialBankGerm.ofBank B a := by
    simpa only [MaterialBankGerm.equivBank_apply] using ((MaterialBankGerm.equivBank B).apply_symm_apply v.side).symm
  have hVOn : v.side.IsOn (B.banks.bank a) := hV.symm ▸
    (MaterialBankGerm.isOn_ofBank_iff B a).mpr (Eventually.of_forall fun _ hz ↦ hz)
  have hSource : Ioo (-b) b ×ˢ Ioo (-b) b ⊆ c.source := by
    change Ioo (-b) b ×ˢ Ioo (-b) b ⊆ P.crossing.chart.target
    rw [P.crossing.target_eq]
    have hbR : b < P.crossing.radius := half_lt_self P.crossing.radius_pos
    have hSub : Ioo (-b) b ⊆ Ioo (-P.crossing.radius) P.crossing.radius := fun _ h ↦
      ⟨(neg_lt_neg hbR).trans h.1,h.2.trans hbR⟩
    exact Set.prod_mono hSub hSub
  have hBank : B.banks.bank a = c '' (crossingOpenHalf b a.val.1 ×ˢ crossingOpenHalf b a.val.2) := hB a
  have hLocal (z : ↥(closure A)) : ∃ J : Type, Finite J ∧ Nonempty (MaterialCenteredBankFamily A z.val J) :=
    D.exists_centered_prefixFace_banks F j hCharts hMin hr hC2 f depth z.property
  obtain ⟨e,hTarget,hOrigin,hRead⟩ := MaterialCutOpen.exists_openHalfStrip_of_quadrant_bank
    B a c b hb a.val.1 a.val.2 hSource hW hBank hLocal
  have hCenterCoord : P.crossing.chart (e origin).project.val = 0 := by
    obtain ⟨_,_,h₁,h₂,_⟩ := hRead origin hOrigin
    have hS (s : Bool) (u : ℝ) : (if s then u else -u) = 0 ↔ u = 0 := by cases s <;> simp
    simp only [neg_zero,max_self,zero_add] at h₁ h₂
    exact Prod.ext ((hS _ _).mp h₁) ((hS _ _).mp h₂)
  have hT (u : Half) (hu : u ∈ e.source) : (e u).project.val ∈ P.crossing.chart.source := by
    obtain ⟨he,hz,_,_,_⟩ := hRead u hu
    exact he.symm ▸ c.map_source (hSource hz)
  have hProj : (e origin).project = v.project := Subtype.ext
    (P.crossing.chart.injOn (hT origin hOrigin) P.crossing.mem_source (hCenterCoord.trans P.crossing.center.symm))
  have hUOn : (e origin).side.IsOn (B.banks.bank a) := by
    have h : e origin ∈ MaterialCutOpen.lift B.banks.window (B.banks.bank a) := by
      rw [← hTarget]
      exact e.map_source hOrigin
    exact h.2
  have hCenter : e origin = v := by
    generalize hz : e origin = z at hProj hUOn ⊢
    rcases z with ⟨w,g⟩
    change w = v.project at hProj
    subst w
    exact congrArg (MaterialCutOpen.mk v.project) ((g.eq_of_isOn_centered_bank B a hUOn).trans hV.symm)
  have hGraph (u : Half) (hu : u ∈ e.source) : (e u).project.val ∈ D.graph ↔ u.2.val = 0 :=
    (P.crossing.graph _ (hT u hu)).trans (hRead u hu).2.2.2.2
  have hBoundary (u : Half) (hu : u ∈ e.source) : e u ∈ MaterialCutOpen.boundary A ↔ u.2.val = 0 := by
    change (e u).project.val ∈ frontier A ↔ u.2.val = 0
    rw [hA.frontier_eq]
    refine ⟨fun h ↦ ?_,fun h ↦ ⟨(e u).project.property,fun hA' ↦ ?_⟩⟩
    · by_contra h0
      have hPos : 0 < u.2.val := lt_of_le_of_ne u.2.property (Ne.symm h0)
      obtain ⟨hRead₀,hBox,h₁,h₂,_⟩ := hRead u hu
      have hm : P.crossing.chart (e u).project.val ∈ crossingOpenHalf b a.val.1 ×ˢ crossingOpenHalf b a.val.2 := by
        have h1P : 0 < axisSign a.val.1 (P.crossing.chart (e u).project.val).1 := by
          change 0 < axisSign a.val.1 (c.symm (e u).project.val).1
          rw [axisSign,h₁]
          exact add_pos_of_pos_of_nonneg hPos (le_max_right _ _)
        have h2P : 0 < axisSign a.val.2 (P.crossing.chart (e u).project.val).2 := by
          change 0 < axisSign a.val.2 (c.symm (e u).project.val).2
          rw [axisSign,h₂]
          exact add_pos_of_pos_of_nonneg hPos (le_max_right _ _)
        have hSmall {w : ℝ} (d : Bool) (hw : w ∈ Ioo (-b) b) : axisSign d w < b := by
          cases d
          · exact neg_lt.mp hw.1
          · exact hw.2
        exact ⟨(mem_crossingOpenHalf_signed _).mpr ⟨h1P,hSmall _ hBox.1⟩,
          (mem_crossingOpenHalf_signed _).mpr ⟨h2P,hSmall _ hBox.2⟩⟩
      have hOn : (e u).project.val ∈ B.banks.bank a := by
        rw [hBank,hRead₀]
        exact mem_image_of_mem _ hm
      exact h.2 ((B.banks.union_bank ▸ mem_iUnion.mpr ⟨a,hOn⟩ : (e u).project.val ∈ B.banks.window ∩ A).2)
    · have hx : (e u).project.val ∈ U := connectedComponentIn_subset U _ hA'.1
      exact hx.2 ((hGraph u hu).mpr h)
  refine ⟨e,hOrigin,hCenter,hBoundary,?_,hGraph,?_⟩
  · intro u hu
    change e u ∈ (range (MaterialCutOpen.ofInterior hA))ᶜ ↔ u.2.val = 0
    rw [← MaterialCutOpen.boundary_eq_compl_range_ofInterior hA]
    exact hBoundary u hu
  · intro u hu h0
    obtain ⟨_,_,h₁,h₂,_⟩ := hRead u hu
    have hSign (s : Bool) (w : ℝ) : (if s then w else -w) = 0 ↔ w = 0 := by cases s <;> simp
    rw [h0,zero_add] at h₁ h₂
    obtain ⟨hi',hk'⟩ := P.crossing.axes _ (hT u hu)
    exact ⟨hi'.trans ((hSign a.val.1 (c.symm (e u).project.val).1).symm.trans (by rw [h₁,max_eq_right_iff])),
      hk'.trans ((hSign a.val.2 (c.symm (e u).project.val).2).symm.trans (by rw [h₂,max_eq_right_iff,neg_nonpos]))⟩

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995

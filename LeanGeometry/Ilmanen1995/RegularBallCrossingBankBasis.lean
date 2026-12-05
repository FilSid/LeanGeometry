module

public import LeanGeometry.Ilmanen1995.RegularBallFinalCrossingPatches
public import LeanGeometry.Ilmanen1995.MaterialBankGerms
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! # Cofinal banks at actual original crossings -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement.FinalCrossingPatch

open Function Metric Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {p : M} {i k : Option (Fin D.n)} {n : ℕ∞ω} (P : D.FinalCrossingPatch F p i k n)

local notation "e" => P.crossing.chart
local notation "R" => P.crossing.radius
local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

private theorem crossingOpenHalf_mono {a b : ℝ} (hab : a ≤ b) (s : Bool) :
    crossingOpenHalf a s ⊆ crossingOpenHalf b s := by
  cases s
  · exact fun _ h ↦ ⟨(neg_le_neg hab).trans_lt h.1,h.2⟩
  · exact fun _ h ↦ ⟨h.1,h.2.trans_le hab⟩

private theorem crossingOpenHalf_subset_box {b : ℝ} (hb : 0 < b) (s : Bool) :
    crossingOpenHalf b s ⊆ Ioo (-b) b := by
  cases s
  · exact fun _ h ↦ ⟨h.1,h.2.trans hb⟩
  · exact fun _ h ↦ ⟨(neg_neg_of_pos hb).trans h.1,h.2⟩

private theorem crossingOpenHalf_side_unique {b u : ℝ} {s t : Bool}
    (hs : u ∈ crossingOpenHalf b s) (ht : u ∈ crossingOpenHalf b t) : s = t := by
  cases s <;> cases t
  · rfl
  · exact ((not_lt_of_gt hs.2) ht.1).elim
  · exact ((not_lt_of_gt ht.2) hs.1).elim
  · rfl

private theorem crossingOpenHalf_inter_box {a b : ℝ} (hab : a ≤ b) (s : Bool) :
    crossingOpenHalf b s ∩ Ioo (-a) a = crossingOpenHalf a s := by
  ext u
  cases s
  · exact ⟨fun h ↦ ⟨h.2.1,h.1.2⟩,fun h ↦
      ⟨⟨(neg_le_neg hab).trans_lt h.1,h.2⟩,h.1,h.2.trans (neg_lt_zero.mp (h.1.trans h.2))⟩⟩
  · exact ⟨fun h ↦ ⟨h.1.1,h.2.2⟩,fun h ↦
      ⟨⟨h.1,h.2.trans_le hab⟩,(neg_neg_of_pos (h.1.trans h.2)).trans h.1,h.2⟩⟩

private theorem box_subset_target {b : ℝ} (hbR : b ≤ R) :
    Ioo (-b) b ×ˢ Ioo (-b) b ⊆ (e).target := by
  rw [P.crossing.target_eq]
  have h : Ioo (-b) b ⊆ Ioo (-R) R :=
    fun _ hz ↦ ⟨(neg_le_neg hbR).trans_lt hz.1,hz.2.trans_le hbR⟩
  exact Set.prod_mono h h

private theorem inv_center : (e).symm 0 = p := by
  rw [← P.crossing.center, (e).left_inv P.crossing.mem_source]

/-- A smaller quadrant of the actual crossing retains its membership
in the selected final face. -/
public theorem sector_subset_finalFace_iff_full_radius {b : ℝ} (hb : 0 < b) (hbR : b ≤ R)
    (f : ConnectedComponents ↥U) {s t : Bool}
    (hAd : D.crossingSectorAdmissible p i k s t) :
    crossingChartSector e b s t ⊆ F.finalFace f ↔
      crossingChartSector e R s t ⊆ F.finalFace f := by
  have hSub : crossingChartSector e b s t ⊆ crossingChartSector e R s t :=
    image_mono (Set.prod_mono (crossingOpenHalf_mono hbR s) (crossingOpenHalf_mono hbR t))
  refine ⟨?_,fun h ↦ hSub.trans h⟩
  intro h
  obtain ⟨x,hx⟩ := (P.isOpen_isConnected_sector hb hbR s t).2.nonempty
  have hxF := h hx
  have hxU := F.finalFace_subset_finalRegion f hxF
  have hC : connectedComponentIn F.finalRegion x = F.finalFace f :=
    (F.connectedComponentIn_finalRegion hxU).trans (congrArg F.finalFace
      (F.label_eq_of_mem_finalFace f hxF))
  exact hC ▸ P.sector_subset_final_component P.crossing.radius_pos le_rfl hAd (hSub hx)

/-- The two signs identifying a genuine local bank of the selected
final face, using the entire crossing chart to fix the labels. -/
public abbrev CrossingBankLabel (f : ConnectedComponents ↥U) :=
  {a : Bool × Bool // D.crossingSectorAdmissible p i k a.1 a.2 ∧
    crossingChartSector e R a.1 a.2 ⊆ F.finalFace f}

/-- The actual local banks in any smaller concentric crossing window.
Their finite labels do not depend on the radius. -/
public noncomputable def crossingBanks (f : ConnectedComponents ↥U)
    (b : ℝ) (hb : 0 < b) (hbR : b ≤ R) :
    MaterialFaceLocalBanks (F.finalFace f) p (P.CrossingBankLabel f) := by
  let Q (a : Bool × Bool) := crossingChartSector e b a.1 a.2
  let W := (e).symm '' (Ioo (-b) b ×ˢ Ioo (-b) b)
  have hT := box_subset_target P hbR
  have hpW : p ∈ W :=
    ⟨0,⟨⟨neg_neg_of_pos hb,hb⟩,⟨neg_neg_of_pos hb,hb⟩⟩,inv_center P⟩
  have hFinal : W ∩ F.finalRegion =
      ⋃ s : Bool, ⋃ t : Bool, ⋃ (_ : D.crossingSectorAdmissible p i k s t), Q (s,t) :=
    P.local_final_eq_iUnion_admissible hb hbR
  refine ⟨W,(e).isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) hT,hpW,
    fun a ↦ Q a.val,fun a ↦ (P.isOpen_isConnected_sector hb hbR a.val.1 a.val.2).1,
    fun a ↦ (P.isOpen_isConnected_sector hb hbR a.val.1 a.val.2).2,?_,?_⟩
  · intro a c hac
    refine disjoint_left.mpr ?_
    rintro x ⟨z,hz,hzx⟩ ⟨w,hw,hwx⟩
    have hEq : z = w := (e).symm.injOn
      (hT ⟨crossingOpenHalf_subset_box hb _ hz.1,crossingOpenHalf_subset_box hb _ hz.2⟩)
      (hT ⟨crossingOpenHalf_subset_box hb _ hw.1,crossingOpenHalf_subset_box hb _ hw.2⟩)
      (hzx.trans hwx.symm)
    subst w
    exact hac (Subtype.ext (Prod.ext (crossingOpenHalf_side_unique hz.1 hw.1)
      (crossingOpenHalf_side_unique hz.2 hw.2)))
  · ext x
    constructor
    · intro hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      have hLoc : x ∈ W ∩ F.finalRegion := hFinal.symm ▸
        mem_iUnion.mpr ⟨a.val.1,mem_iUnion.mpr ⟨a.val.2,mem_iUnion.mpr ⟨a.property.1,ha⟩⟩⟩
      exact ⟨hLoc.1,(P.sector_subset_finalFace_iff_full_radius hb hbR f a.property.1).mpr a.property.2 ha⟩
    · intro hx
      have hxF := F.finalFace_subset_finalRegion f hx.2
      obtain ⟨s,t,hs⟩ := mem_iUnion₂.mp (hFinal ▸ (show x ∈ W ∩ F.finalRegion from ⟨hx.1,hxF⟩))
      obtain ⟨hAd,hxQ⟩ := mem_iUnion.mp hs
      have hC : connectedComponentIn F.finalRegion x = F.finalFace f :=
        (F.connectedComponentIn_finalRegion hxF).trans (congrArg F.finalFace
          (F.label_eq_of_mem_finalFace f hx.2))
      have hQ := hC ▸ P.sector_subset_final_component hb hbR hAd hxQ
      exact mem_iUnion.mpr ⟨⟨(s,t),hAd,(P.sector_subset_finalFace_iff_full_radius hb hbR f hAd).mp hQ⟩,hxQ⟩

@[simp] public theorem crossingBanks_window (f : ConnectedComponents ↥U) {b : ℝ}
    (hb : 0 < b) (hbR : b ≤ R) :
    (P.crossingBanks f b hb hbR).window = (e).symm '' (Ioo (-b) b ×ˢ Ioo (-b) b) := by
  unfold crossingBanks
  rfl

@[simp] public theorem crossingBanks_bank (f : ConnectedComponents ↥U) {b : ℝ}
    (hb : 0 < b) (hbR : b ≤ R) (a : P.CrossingBankLabel f) :
    (P.crossingBanks f b hb hbR).bank a = crossingChartSector e b a.val.1 a.val.2 := by
  unfold crossingBanks
  rfl

/-- Every indexed bank actually approaches the chosen crossing,
including when several local banks belong to the same final face. -/
public theorem center_mem_closure_crossingBank [T2Space M] (f : ConnectedComponents ↥U)
    {b : ℝ} (hb : 0 < b) (hbR : b < R) (a : P.CrossingBankLabel f) :
    p ∈ closure ((P.crossingBanks f b hb hbR.le).bank a) := by
  have h0 : (0 : Plane) ∈ (e).target :=
    box_subset_target P hbR.le ⟨⟨neg_neg_of_pos hb,hb⟩,⟨neg_neg_of_pos hb,hb⟩⟩
  have hZero : ∀ s, (0 : ℝ) ∈ crossingClosedHalf b s := by
    intro s
    cases s
    · exact ⟨neg_nonpos.mpr hb.le,le_rfl⟩
    · exact ⟨le_rfl,hb.le⟩
  have hM := (P.mem_closure_sector_iff hb hbR a.val.1 a.val.2 h0).mpr
    ⟨hZero a.val.1,hZero a.val.2⟩
  exact (congrArg (fun x : M ↦ x ∈ closure ((P.crossingBanks f b hb hbR.le).bank a))
    (inv_center P)).mp hM

/-- The closed physical window is exactly the image of its closed coordinate rectangle. -/
public theorem closure_crossingBank_window [T2Space M] (f : ConnectedComponents ↥U)
    {b : ℝ} (hb : 0 < b) (hbR : b < R) :
    closure (P.crossingBanks f b hb hbR.le).window = (e).symm '' (Icc (-b) b ×ˢ Icc (-b) b) := by
  have hC : closure (Ioo (-b) b ×ˢ Ioo (-b) b) = Icc (-b) b ×ˢ Icc (-b) b := by
    rw [closure_prod_eq,closure_Ioo ((neg_neg_of_pos hb).trans hb).ne]
  have hK : IsCompact (closure (Ioo (-b) b ×ˢ Ioo (-b) b)) := hC.symm ▸ isCompact_Icc.prod isCompact_Icc
  have hT : Icc (-b) b ×ˢ Icc (-b) b ⊆ (e).target := by
    rw [P.crossing.target_eq]
    have h : Icc (-b) b ⊆ Ioo (-R) R :=
      fun _ hz ↦ ⟨(neg_lt_neg hbR).trans_le hz.1,hz.2.trans_lt hbR⟩
    exact Set.prod_mono h h
  change closure ((e).symm '' (Ioo (-b) b ×ˢ Ioo (-b) b)) = _
  rw [← hC]
  exact (image_closure_of_isCompact hK ((e).continuousOn_symm.mono (hC.symm ▸ hT))).symm

/-- The stable crossing windows form a neighborhood basis even with
their closures required to lie inside a prescribed open neighborhood. -/
public theorem exists_crossingBanks_closure_window_subset [T2Space M] (f : ConnectedComponents ↥U)
    {V : Set M} (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ (b : ℝ) (hb : 0 < b) (hbR : b < R),
      closure (P.crossingBanks f b hb hbR.le).window ⊆ V ∧
        ∀ a : P.CrossingBankLabel f, p ∈ closure ((P.crossingBanks f b hb hbR.le).bank a) := by
  have h0T : (0 : Plane) ∈ (e).target := P.crossing.center ▸ (e).map_source P.crossing.mem_source
  have hNear : (e).symm ⁻¹' V ∈ 𝓝 (0 : Plane) :=
    ((e).continuousOn_symm.continuousAt ((e).open_target.mem_nhds h0T)).preimage_mem_nhds
      (hV.mem_nhds ((inv_center P).symm ▸ hpV))
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp hNear
  let b := min δ R / 2
  have hMin : 0 < min δ R := lt_min hδ P.crossing.radius_pos
  have hb : 0 < b := half_pos hMin
  have hbδ : b < δ := (half_lt_self hMin).trans_le (min_le_left _ _)
  have hbR : b < R := (half_lt_self hMin).trans_le (min_le_right _ _)
  refine ⟨b,hb,hbR,?_,fun a ↦ P.center_mem_closure_crossingBank f hb hbR a⟩
  rw [P.closure_crossingBank_window f hb hbR]
  rintro _ ⟨z,hz,rfl⟩
  apply hB
  change z ∈ Metric.ball ((0 : ℝ),(0 : ℝ)) δ
  rw [← ball_prod_same,Real.ball_eq_Ioo,zero_sub,zero_add]
  exact ⟨⟨(neg_lt_neg hbδ).trans_le hz.1.1,hz.1.2.trans_lt hbδ⟩,
    ⟨(neg_lt_neg hbδ).trans_le hz.2.1,hz.2.2.trans_lt hbδ⟩⟩

/-- The actual windows are nested when their coordinate radii are nested. -/
public theorem crossingBanks_window_mono (f : ConnectedComponents ↥U)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b ≤ R) :
    (P.crossingBanks f a ha (hab.trans hbR)).window ⊆
      (P.crossingBanks f b (ha.trans_le hab) hbR).window := by
  have h : Ioo (-a) a ⊆ Ioo (-b) b :=
    fun _ hz ↦ ⟨(neg_le_neg hab).trans_lt hz.1,hz.2.trans_le hab⟩
  exact image_mono (Set.prod_mono h h)

/-- A bank keeps exactly its physical part in the smaller window.
In particular each label traces a connected piece after shrinkage. -/
public theorem crossingBank_eq_window_inter (f : ConnectedComponents ↥U)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b ≤ R) (c : P.CrossingBankLabel f) :
    let A := P.crossingBanks f a ha (hab.trans hbR)
    let B := P.crossingBanks f b (ha.trans_le hab) hbR
    A.bank c = A.window ∩ B.bank c := by
  intro A B
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,⟨crossingOpenHalf_subset_box ha _ hz.1,crossingOpenHalf_subset_box ha _ hz.2⟩,rfl⟩,
      ⟨z,⟨crossingOpenHalf_mono hab _ hz.1,crossingOpenHalf_mono hab _ hz.2⟩,rfl⟩⟩
  · rintro ⟨⟨z,hz,hzx⟩,⟨w,hw,hwx⟩⟩
    have hT₁ := box_subset_target P (hab.trans hbR) hz
    have hb := ha.trans_le hab
    have hT₂ := box_subset_target P hbR
      ⟨crossingOpenHalf_subset_box hb _ hw.1,crossingOpenHalf_subset_box hb _ hw.2⟩
    have he := (e).symm.injOn hT₁ hT₂ (hzx.trans hwx.symm)
    subst w
    exact ⟨z,⟨crossingOpenHalf_inter_box hab c.val.1 ▸ ⟨hw.1,hz.1⟩,
      crossingOpenHalf_inter_box hab c.val.2 ▸ ⟨hw.2,hz.2⟩⟩,hzx⟩

/-- Inside the shrunken window the closed material bank has the same
trace as the old closed bank. -/
public theorem closure_crossingBank_inter_smaller_window (f : ConnectedComponents ↥U)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b ≤ R) (c : P.CrossingBankLabel f) :
    let A := P.crossingBanks f a ha (hab.trans hbR)
    let B := P.crossingBanks f b (ha.trans_le hab) hbR
    closure (A.bank c) ∩ A.window = closure (B.bank c) ∩ A.window := by
  intro A B
  have h : A.bank c = A.window ∩ B.bank c := P.crossingBank_eq_window_inter f ha hab hbR c
  rw [h]
  refine subset_antisymm
    (inter_subset_inter_left _ (closure_mono inter_subset_right)) ?_
  rintro x ⟨hxB,hxA⟩
  exact ⟨A.isOpen_window.inter_closure ⟨hxA,hxB⟩,hxA⟩

/-- For a fixed genuine crossing window, one can shrink inside an
arbitrary open neighborhood and retain a connected trace of every bank. -/
public theorem exists_crossingBanks_connected_shrink [T2Space M] (f : ConnectedComponents ↥U)
    {b : ℝ} (hb : 0 < b) (hbR : b ≤ R) {W : Set M} (hW : IsOpen W) (hpW : p ∈ W) :
    let B := P.crossingBanks f b hb hbR
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∩ B.window ∧
      ∀ c : P.CrossingBankLabel f, IsConnected (V ∩ B.bank c) := by
  intro B
  obtain ⟨d,hd,hdR,hSmall,_⟩ := P.exists_crossingBanks_closure_window_subset f hW hpW
  let a := min b d
  have ha : 0 < a := lt_min hb hd
  have hab : a ≤ b := min_le_left _ _
  have had : a ≤ d := min_le_right _ _
  let A := P.crossingBanks f a ha (hab.trans hbR)
  have hAV : A.window ⊆ W :=
    (P.crossingBanks_window_mono f ha had hdR.le).trans (subset_closure.trans hSmall)
  refine ⟨A.window,A.isOpen_window,A.mem_window,
    subset_inter hAV (P.crossingBanks_window_mono f ha hab hbR),?_⟩
  intro c
  have h : A.bank c = A.window ∩ B.bank c := P.crossingBank_eq_window_inter f ha hab hbR c
  exact h ▸ A.connected_bank c

/-- The stable crossing labels form a centered bank family for every
strictly smaller concentric window. -/
public noncomputable def centeredCrossingBanks [T2Space M] (f : ConnectedComponents ↥U)
    (b : ℝ) (hb : 0 < b) (hbR : b < R) :
    MaterialCenteredBankFamily (F.finalFace f) p (P.CrossingBankLabel f) where
  banks := P.crossingBanks f b hb hbR.le
  approaches := P.center_mem_closure_crossingBank f hb hbR
  shrink := fun W hW hpW ↦ P.exists_crossingBanks_connected_shrink f hb hbR.le (W := W) hW hpW

/-- A centered bank family can initially be chosen with its entire
closed window in any prescribed open neighborhood of the crossing. -/
public theorem exists_centeredCrossingBanks_closure_window_subset [T2Space M]
    (f : ConnectedComponents ↥U) {V : Set M} (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ B : MaterialCenteredBankFamily (F.finalFace f) p (P.CrossingBankLabel f),
      closure B.banks.window ⊆ V := by
  obtain ⟨b,hb,hbR,hSub,_⟩ := P.exists_crossingBanks_closure_window_subset f hV hpV
  exact ⟨P.centeredCrossingBanks f b hb hbR,hSub⟩

/-- There is a stable label precisely when the crossing belongs to
the frontier of this particular final material face. -/
public theorem nonempty_crossingBankLabel_iff [T2Space M] (f : ConnectedComponents ↥U) :
    Nonempty (P.CrossingBankLabel f) ↔ p ∈ frontier (F.finalFace f) := by
  obtain ⟨x,hx⟩ := (F.isConnected_finalFace f).nonempty
  have hC : connectedComponentIn F.finalRegion x = F.finalFace f :=
    (F.connectedComponentIn_finalRegion (F.finalFace_subset_finalRegion f hx)).trans
      (congrArg F.finalFace (F.label_eq_of_mem_finalFace f hx))
  let b := R/2
  have hb : 0 < b := half_pos P.crossing.radius_pos
  have hbR : b < R := half_lt_self P.crossing.radius_pos
  have hFront := P.center_mem_frontier_final_iff_sector hb hbR x
  change p ∈ frontier (connectedComponentIn F.finalRegion x) ↔
    ∃ s t : Bool, D.crossingSectorAdmissible p i k s t ∧
      crossingChartSector e b s t ⊆ connectedComponentIn F.finalRegion x at hFront
  rw [hC] at hFront
  rw [hFront]
  constructor
  · rintro ⟨⟨⟨s,t⟩,hAd,hSub⟩⟩
    exact ⟨s,t,hAd,(P.sector_subset_finalFace_iff_full_radius hb hbR.le f hAd).mpr hSub⟩
  · rintro ⟨s,t,hAd,hSub⟩
    exact ⟨⟨(s,t),hAd,(P.sector_subset_finalFace_iff_full_radius hb hbR.le f hAd).mp hSub⟩⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement.FinalCrossingPatch

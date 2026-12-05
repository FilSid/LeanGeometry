module

public import LeanGeometry.Ilmanen1995.RegularBallSlitEndpoints
public import LeanGeometry.Ilmanen1995.CrossingSectorFaceIncidence
public import LeanGeometry.Ilmanen1995.MixedArrangementCrossingCharts
import all LeanGeometry.Ilmanen1995.CrossingSectorFaceIncidence
import Mathlib.Tactic.Linarith

/-! # Original crossing patches after the actual minimizing slits -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1

namespace MaterialFaceSlitFamily

/-- In a finite family of material faces, the union of the closed
physical slit traces is closed. -/
public theorem isClosed_closedSlitCarrier {M : Type*} [TopologicalSpace M] [T2Space M]
    {U : Set M} [Finite (ConnectedComponents ↥U)] (F : MaterialFaceSlitFamily U) :
    IsClosed (⋃ d : F.Cut, F.path d '' I) := by
  apply isClosed_iUnion_of_finite
  intro d
  rw [F.image_closed_path]
  have hK : IsCompact (segment ℝ ((F.cuts d.1)[d.2.val]).1 ((F.cuts d.1)[d.2.val]).2) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  exact (hK.image_of_continuousOn ((F.chart d.1).continuousOn_symm.mono
    (F.segment_target d.1 d.2))).isClosed

end MaterialFaceSlitFamily

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

/-- No point of a closed minimizing slit lies at an original crossing.
An interior point avoids the entire original graph, and an endpoint
on that graph has exactly one active score by the minimizing argument. -/
public theorem not_mem_closedSlitCarrier_of_two_active_scores
    (D : RegularBallCoordinateArrangement S y r)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val) (F.cuts f))
    {p : M} {i k : Option (Fin D.n)} (hik : i ≠ k)
    (hi : D.score i p = 0) (hk : D.score k p = 0) :
    p ∉ ⋃ d : F.Cut, F.path d '' I := by
  intro h
  obtain ⟨⟨f,l⟩,t,ht,he⟩ := mem_iUnion.mp h
  have hG : p ∈ D.graph := mem_iUnion.mpr ⟨i,hi⟩
  have hEnds {z w : ℂ}
      (hDir : (z,w) = (F.cuts f)[l.val] ∨ (w,z) = (F.cuts f)[l.val])
      (hz : (F.chart f).symm z = p) : False := by
    obtain ⟨a,_,hUnique,_⟩ := D.original_score_at_material_slit_endpoint F f (j f)
      (hCharts f) (hMin f) l hDir (hz.symm ▸ hG)
    have hScore (b : Option (Fin D.n)) : D.complexScore (j f) b z = D.score b p := by
      change D.score b ((materialComplexChart (S.charts (j f))).symm z) = _
      rw [← hCharts f,hz]
    exact hik ((hUnique i ((hScore i).trans hi)).trans (hUnique k ((hScore k).trans hk)).symm)
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · subst t
    apply hEnds (z := ((F.cuts f)[l.val]).1) (w := ((F.cuts f)[l.val]).2) (Or.inl rfl)
    simpa [MaterialFaceSlitFamily.path,AffineMap.lineMap_apply_module] using he
  rcases lt_or_eq_of_le ht.2 with ht1 | ht1
  · have hpF := F.open_path_subset_face ⟨f,l⟩ (mem_image_of_mem _ ⟨ht0,ht1⟩)
    exact (connectedComponentIn_subset _ _ hpF).2 (he.symm ▸ hG)
  · subst t
    apply hEnds (z := ((F.cuts f)[l.val]).2) (w := ((F.cuts f)[l.val]).1) (Or.inr rfl)
    simpa [MaterialFaceSlitFamily.path,AffineMap.lineMap_apply_module] using he

/-- Which side of the original open ball is read in the two crossing
coordinates. If the ball boundary does not meet the crossing, its sign
is locally constant. -/
@[expose] public def crossingInsideBall (D : RegularBallCoordinateArrangement S y r)
    (p : M) (i k : Option (Fin D.n)) (z : Plane) : Prop :=
  if i = none then z.1 < 0 else if k = none then z.2 < 0 else D.score none p < 0

/-- A crossing chart off all the closed slit paths, with both scores as
coordinates and the actual open ball identified on its source. -/
public structure FinalCrossingPatch (D : RegularBallCoordinateArrangement S y r)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (p : M) (i k : Option (Fin D.n)) (n : ℕ∞ω) where
  crossing : MaterialLevelCrossing (fun l ↦ {z | D.score l z = 0}) i k p (D.score i) (D.score k)
  atlasIndex : ℕ
  source_subset : crossing.chart.source ⊆ (S.charts atlasIndex).source
  smooth : ContDiffOn ℝ n (crossing.chart ∘ (S.charts atlasIndex).symm)
    ((S.charts atlasIndex) '' crossing.chart.source)
  smooth_symm : ContDiffOn ℝ n ((S.charts atlasIndex) ∘ crossing.chart.symm) crossing.chart.target
  disjoint_slits : Disjoint crossing.chart.source (⋃ d : F.Cut, F.path d '' I)
  ball_side : ∀ z ∈ crossing.chart.source,
    z ∈ S.position ⁻¹' Metric.ball y r ↔ D.crossingInsideBall p i k (crossing.chart z)

/-- Form the common chart for the physical crossing, excluding every
closed slit. Its regularity is inherited from the actual score family. -/
public theorem exists_finalCrossingPatch [T2Space M]
    (D : RegularBallCoordinateArrangement S y r) (hr : 0 ≤ r)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    [Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))]
    (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val) (F.cuts f))
    {n : ℕ∞ω} (hn : n ≠ 0)
    (hSmooth : ∀ l a, ContDiffOn ℝ n (D.score l ∘ S.inverse a) (S.charts a).target)
    {p : M} {i k : Option (Fin D.n)} (hik : i ≠ k)
    (hi : D.score i p = 0) (hk : D.score k p = 0) :
    Nonempty (D.FinalCrossingPatch F p i k n) := by
  let G := ⋃ d : F.Cut, F.path d '' I
  let H := if D.score none p = 0 then univ
    else {z : M | 0 < D.faceScoreSide p none * D.score none z}
  let U := Gᶜ ∩ H
  have hHO : IsOpen H := by
    unfold H
    split_ifs
    · exact isOpen_univ
    · exact isOpen_Ioi.preimage (continuous_const.mul (D.continuous_score none))
  have hU : IsOpen U := F.isClosed_closedSlitCarrier.isOpen_compl.inter hHO
  have hpH : p ∈ H := by
    unfold H
    split_ifs with h
    · exact mem_univ _
    · rcases lt_or_gt_of_ne h with hneg | hpos
      · simpa [faceScoreSide,not_lt_of_gt hneg] using hneg
      · simp [faceScoreSide,hpos]
  have hpU : p ∈ U :=
    ⟨D.not_mem_closedSlitCarrier_of_two_active_scores F j hCharts hMin hik hi hk,hpH⟩
  obtain ⟨a,ha⟩ := S.cover p
  let e := S.charts a
  let levels (l : Option (Fin D.n)) := {z : M | D.score l z = 0}
  have hLevelClosed (l : Option (Fin D.n)) : IsClosed (levels l) :=
    isClosed_eq (D.continuous_score l) continuous_const
  have hOther (l : Option (Fin D.n)) (hli : l ≠ i) (hlk : l ≠ k) : p ∉ levels l :=
    D.no_triple p i k l hik hli.symm hlk.symm hi hk
  have hRep (z : M) (hz : z ∈ e.source) : S.inverse a (e z) = z :=
    (S.inverse_eq a (e.map_source hz)).trans (e.left_inv hz)
  have hLevel (l : Option (Fin D.n)) (hl : D.score l p = 0) (z : M) (hz : z ∈ U ∩ e.source) :
      z ∈ levels l ↔ (D.score l ∘ S.inverse a) (e z) = (D.score l ∘ S.inverse a) (e p) := by
    simp only [comp_apply,hRep z hz.2,hRep p ha,hl]
    rfl
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Module.finrank_prod]
  obtain ⟨d,b,hb,hpD,hDS,hBox,h0,hCoord,hSmoothD,hSmoothInv,hAxes,hGraph,_,_,_⟩ :=
    exists_transverse_material_corner_chart hdim hn levels hLevelClosed hik e hU hpU ha hOther
      (hSmooth i a) (hSmooth k a) (D.crossing a p ha i k hik hi hk) (hLevel i hi) (hLevel k hk)
  have hDef : EqOn d (fun z ↦ (D.score i z,D.score k z)) d.source := by
    intro z hz
    have h := hCoord hz
    change d z = (D.score i (S.inverse a (e z)) - D.score i (S.inverse a (e p)),
      D.score k (S.inverse a (e z)) - D.score k (S.inverse a (e p))) at h
    simpa only [hRep z (hDS hz).2,hRep p ha,hi,hk,sub_zero] using h
  refine ⟨⟨⟨d,b,hb,hpD,hBox,h0,hDef,hAxes,hGraph⟩,a,fun z hz ↦ (hDS hz).2,
    hSmoothD,hSmoothInv,disjoint_left.mpr (fun z hz hG ↦ (hDS hz).1.1 hG),?_⟩⟩
  intro z hz
  rw [D.mem_openBall_iff_boundary_score_neg hr]
  have hcoord := hDef hz
  by_cases hI : i = none
  · change D.score none z < 0 ↔ D.crossingInsideBall p i k (d z)
    rw [crossingInsideBall,ite_eq_left hI,hcoord,hI]
  by_cases hK : k = none
  · change D.score none z < 0 ↔ D.crossingInsideBall p i k (d z)
    rw [crossingInsideBall,ite_eq_right hI,ite_eq_left hK,hcoord,hK]
  have hn : D.score none p ≠ 0 := hOther none (Ne.symm hI) (Ne.symm hK)
  have hSign : 0 < D.faceScoreSide p none * D.score none z := by
    have h : z ∈ H := (hDS hz).1.2
    rwa [show H = {z : M | 0 < D.faceScoreSide p none * D.score none z} from ite_eq_right hn] at h
  change D.score none z < 0 ↔ D.crossingInsideBall p i k (d z)
  rw [crossingInsideBall,ite_eq_right hI,ite_eq_right hK]
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hzNeg : D.score none z < 0 := by simpa [faceScoreSide,not_lt_of_gt hneg] using hSign
    simp [hneg,hzNeg]
  · have hzPos : 0 < D.score none z := by simpa [faceScoreSide,hpos] using hSign
    simp [not_lt_of_gt hpos,not_lt_of_gt hzPos]

/-- The open face of a labeled quadrant reaches the actual material
ball exactly when every active ball-boundary coordinate is negative. -/
@[expose] public def crossingSectorAdmissible (D : RegularBallCoordinateArrangement S y r)
    (p : M) (i k : Option (Fin D.n)) (s t : Bool) : Prop :=
  if i = none then s = false else if k = none then t = false else D.score none p < 0

private theorem crossingInsideBall_iff_admissible (D : RegularBallCoordinateArrangement S y r)
    (p : M) (i k : Option (Fin D.n)) {b : ℝ} {z : Plane} {s t : Bool}
    (hz : z ∈ crossingOpenHalf b s ×ˢ crossingOpenHalf b t) :
    D.crossingInsideBall p i k z ↔ D.crossingSectorAdmissible p i k s t := by
  have hs : z.1 < 0 ↔ s = false := by
    cases s
    · exact iff_of_true hz.1.2 rfl
    · exact iff_of_false (not_lt_of_gt hz.1.1) (by decide)
  have ht : z.2 < 0 ↔ t = false := by
    cases t
    · exact iff_of_true hz.2.2 rfl
    · exact iff_of_false (not_lt_of_gt hz.2.1) (by decide)
  by_cases hI : i = none
  · simpa only [crossingInsideBall,crossingSectorAdmissible,ite_eq_left hI] using hs
  by_cases hK : k = none
  · simpa only [crossingInsideBall,crossingSectorAdmissible,ite_eq_right hI,ite_eq_left hK] using ht
  simp [crossingInsideBall,crossingSectorAdmissible,hI,hK]

namespace FinalCrossingPatch

variable {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {p : M} {i k : Option (Fin D.n)} {n : ℕ∞ω} (P : D.FinalCrossingPatch F p i k n)

local notation "e" => P.crossing.chart
local notation "R" => P.crossing.radius
local notation "U₀" => S.position ⁻¹' Metric.ball y r \ D.graph
local notation "U₁" => U₀ \ ⋃ d : F.Cut, F.path d '' I

/-- In the crossing neighborhood, removing the actual closed slits
does not change the original graph complement inside the ball. -/
public theorem local_final_eq_original :
    (e).source ∩ U₁ = (e).source ∩ U₀ := by
  ext x
  exact ⟨fun hx ↦ ⟨hx.1,hx.2.1⟩,
    fun hx ↦ ⟨hx.1, hx.2,fun h ↦ disjoint_left.mp P.disjoint_slits hx.1 h⟩⟩

/-- Read the final complement off the two nonzero coordinates and the
actual open-ball side in the crossing chart. -/
public theorem mem_final_iff_coordinate {z : Plane} (hz : z ∈ (e).target) :
    (e).symm z ∈ U₁ ↔ D.crossingInsideBall p i k z ∧ z.1 ≠ 0 ∧ z.2 ≠ 0 := by
  have hSrc := (e).map_target hz
  have hInv := (e).right_inv hz
  have hB := P.ball_side _ hSrc
  have hG := P.crossing.graph _ hSrc
  change ((e).symm z ∈ D.graph ↔ (e ((e).symm z)).1 = 0 ∨ (e ((e).symm z)).2 = 0) at hG
  rw [hInv] at hB hG
  have hNo : (e).symm z ∉ ⋃ d : F.Cut, F.path d '' I :=
    fun h ↦ disjoint_left.mp P.disjoint_slits hSrc h
  simp only [Set.mem_sdiff,hB,hG,hNo,not_false_eq_true,and_true,not_or,ne_eq]

private theorem sector_coords_subset {b : ℝ} (hb : 0 < b) (hbR : b ≤ R) (s t : Bool) :
    crossingOpenHalf b s ×ˢ crossingOpenHalf b t ⊆ (e).target := by
  rw [P.crossing.target_eq]
  have h : Ioo (-b) b ⊆ Ioo (-R) R :=
    fun _ hz ↦ ⟨(neg_le_neg hbR).trans_lt hz.1,hz.2.trans_le hbR⟩
  exact Set.prod_mono ((crossingOpenHalf_subset_interval hb s).trans h)
    ((crossingOpenHalf_subset_interval hb t).trans h)

/-- Every ball-admissible quadrant lies wholly in the actual final
complement, even when the ball boundary is one of the axes. -/
public theorem sector_subset_final {b : ℝ} (hb : 0 < b) (hbR : b ≤ R) (s t : Bool)
    (hAd : D.crossingSectorAdmissible p i k s t) :
    crossingChartSector e b s t ⊆ U₁ := by
  rintro _ ⟨z,hz,rfl⟩
  exact (P.mem_final_iff_coordinate (P.sector_coords_subset hb hbR s t hz)).mpr
    ⟨(D.crossingInsideBall_iff_admissible p i k hz).mpr hAd,
      ne_zero_of_mem_crossingOpenHalf hz.1,ne_zero_of_mem_crossingOpenHalf hz.2⟩

/-- Precisely the admissible quadrants cover the local cut material
region. This formula holds also in the smaller rectangles used to
make the patch closures compact. -/
public theorem local_final_eq_iUnion_admissible {b : ℝ} (hb : 0 < b) (hbR : b ≤ R) :
    ((e).symm '' (Ioo (-b) b ×ˢ Ioo (-b) b)) ∩ U₁ =
      ⋃ s : Bool, ⋃ t : Bool, ⋃ (_ : D.crossingSectorAdmissible p i k s t),
        crossingChartSector e b s t := by
  have hTarget : Ioo (-b) b ×ˢ Ioo (-b) b ⊆ (e).target := by
    rw [P.crossing.target_eq]
    have h : Ioo (-b) b ⊆ Ioo (-R) R :=
      fun _ hz ↦ ⟨(neg_le_neg hbR).trans_lt hz.1,hz.2.trans_le hbR⟩
    exact Set.prod_mono h h
  ext x
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,hx⟩
    obtain ⟨hB,h1,h2⟩ := (P.mem_final_iff_coordinate (hTarget hz)).mp hx
    have hHalf (u : ℝ) (hu : u ∈ Ioo (-b) b) (hn : u ≠ 0) :
        ∃ s, u ∈ crossingOpenHalf b s := by
      rcases lt_or_gt_of_ne hn with h | h
      · exact ⟨false,hu.1,h⟩
      · exact ⟨true,h,hu.2⟩
    obtain ⟨s,hs⟩ := hHalf _ hz.1 h1
    obtain ⟨t,ht⟩ := hHalf _ hz.2 h2
    have hAd := (D.crossingInsideBall_iff_admissible p i k ⟨hs,ht⟩).mp hB
    exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨t,
      mem_iUnion.mpr ⟨hAd,mem_image_of_mem _ ⟨hs,ht⟩⟩⟩⟩
  · intro hx
    obtain ⟨s,t,hxQ⟩ := mem_iUnion₂.mp hx
    obtain ⟨hst,hxQ⟩ := mem_iUnion.mp hxQ
    refine ⟨?_,P.sector_subset_final hb hbR s t hst hxQ⟩
    obtain ⟨z,hz,rfl⟩ := hxQ
    exact mem_image_of_mem _
      ⟨crossingOpenHalf_subset_interval hb s hz.1,crossingOpenHalf_subset_interval hb t hz.2⟩

/-- A quadrant is a nonempty connected open subset in the material chart. -/
public theorem isOpen_isConnected_sector {b : ℝ} (hb : 0 < b) (hbR : b ≤ R) (s t : Bool) :
    IsOpen (crossingChartSector e b s t) ∧ IsConnected (crossingChartSector e b s t) := by
  have hT := P.sector_coords_subset hb hbR s t
  exact ⟨(e).isOpen_image_symm_of_subset_target
    ((isOpen_crossingOpenHalf b s).prod (isOpen_crossingOpenHalf b t)) hT,
    ((isConnected_crossingOpenHalf hb s).prod (isConnected_crossingOpenHalf hb t)).image _
      ((e).continuousOn_symm.mono hT)⟩

/-- A ball-admissible local quadrant is contained in the final
connected component of any of its points. -/
public theorem sector_subset_final_component {b : ℝ} (hb : 0 < b) (hbR : b ≤ R) {s t : Bool}
    (hAd : D.crossingSectorAdmissible p i k s t) {x : M} (hx : x ∈ crossingChartSector e b s t) :
    crossingChartSector e b s t ⊆ connectedComponentIn U₁ x :=
  (P.isOpen_isConnected_sector hb hbR s t).2.isPreconnected.subset_connectedComponentIn hx
    (P.sector_subset_final hb hbR s t hAd)

/-- The same quadrant lies in the original material face selected by
any of its points. -/
public theorem sector_subset_original_component {b : ℝ} (hb : 0 < b) (hbR : b ≤ R) {s t : Bool}
    (hAd : D.crossingSectorAdmissible p i k s t) {x : M} (hx : x ∈ crossingChartSector e b s t) :
    crossingChartSector e b s t ⊆ connectedComponentIn U₀ x :=
  (P.isOpen_isConnected_sector hb hbR s t).2.isPreconnected.subset_connectedComponentIn hx
    ((P.sector_subset_final hb hbR s t hAd).trans sdiff_subset)

end FinalCrossingPatch

/-- The closed interval on a selected side of a crossing, including
the shared coordinate axis. -/
@[expose] public def crossingClosedHalf (b : ℝ) (s : Bool) : Set ℝ :=
  if s then Icc 0 b else Icc (-b) 0

private theorem closure_crossingOpenHalf {b : ℝ} (hb : 0 < b) (s : Bool) :
    closure (crossingOpenHalf b s) = crossingClosedHalf b s := by
  cases s
  · exact closure_Ioo (neg_neg_of_pos hb).ne
  · exact closure_Ioo hb.ne

private theorem isCompact_crossingClosedHalf (b : ℝ) (s : Bool) :
    IsCompact (crossingClosedHalf b s) := by
  cases s <;> exact isCompact_Icc

private theorem crossingClosedHalf_subset {b : ℝ} (hb : 0 < b) (s : Bool) :
    crossingClosedHalf b s ⊆ Icc (-b) b := by
  intro u hu
  cases s
  · exact ⟨hu.1,hu.2.trans hb.le⟩
  · exact ⟨(neg_nonpos.mpr hb.le).trans hu.1,hu.2⟩

private theorem zero_mem_crossingClosedHalf {b : ℝ} (hb : 0 < b) (s : Bool) :
    (0 : ℝ) ∈ crossingClosedHalf b s := by
  cases s
  · exact ⟨neg_nonpos.mpr hb.le,le_rfl⟩
  · exact ⟨le_rfl,hb.le⟩

private theorem mem_crossingClosedHalf_iff_eq_side {b u : ℝ} {s a : Bool}
    (hu : u ∈ crossingOpenHalf b s) : u ∈ crossingClosedHalf b a ↔ s = a := by
  cases s <;> cases a
  · exact iff_of_true ⟨hu.1.le,hu.2.le⟩ rfl
  · exact iff_of_false (fun h ↦ (not_lt_of_ge h.1) hu.2) (by decide)
  · exact iff_of_false (fun h ↦ (not_lt_of_ge h.2) hu.1) (by decide)
  · exact iff_of_true ⟨hu.1.le,hu.2.le⟩ rfl

namespace FinalCrossingPatch

variable {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {p : M} {i k : Option (Fin D.n)} {n : ℕ∞ω} (P : D.FinalCrossingPatch F p i k n)

local notation "e" => P.crossing.chart
local notation "R" => P.crossing.radius
local notation "U₀" => S.position ⁻¹' Metric.ball y r \ D.graph
local notation "U₁" => U₀ \ ⋃ d : F.Cut, F.path d '' I

private theorem closedSector_subset {b : ℝ} (hb : 0 < b) (hbR : b < R) (s t : Bool) :
    crossingClosedHalf b s ×ˢ crossingClosedHalf b t ⊆ (e).target := by
  rw [P.crossing.target_eq]
  have h : Icc (-b) b ⊆ Ioo (-R) R :=
    fun _ hz ↦ ⟨(neg_lt_neg hbR).trans_le hz.1,hz.2.trans_lt hbR⟩
  exact Set.prod_mono ((crossingClosedHalf_subset hb s).trans h)
    ((crossingClosedHalf_subset hb t).trans h)

/-- The smaller closed quadrant parametrizes an embedded material
patch, including both bounding rays and the common crossing. -/
public theorem isClosedEmbedding_closedSector [T2Space M]
    {b : ℝ} (hb : 0 < b) (hbR : b < R) (s t : Bool) :
    IsClosedEmbedding (fun z : ↥(crossingClosedHalf b s ×ˢ crossingClosedHalf b t) ↦
      (e).symm z.val) := by
  let Q := crossingClosedHalf b s ×ˢ crossingClosedHalf b t
  let _ : CompactSpace Q := isCompact_iff_compactSpace.mp
    ((isCompact_crossingClosedHalf b s).prod (isCompact_crossingClosedHalf b t))
  have hT := P.closedSector_subset hb hbR s t
  exact ((e).continuousOn_symm.mono hT).domRestrict.isClosedEmbedding
    (fun x y hxy ↦ Subtype.ext ((e).symm.injOn (hT x.property) (hT y.property) hxy))

/-- The physical closure of the open material quadrant is exactly
the image of the closed rectangle. -/
public theorem closure_sector [T2Space M] {b : ℝ} (hb : 0 < b) (hbR : b < R) (s t : Bool) :
    closure (crossingChartSector e b s t) =
      (e).symm '' (crossingClosedHalf b s ×ˢ crossingClosedHalf b t) := by
  have hClosure : closure (crossingOpenHalf b s ×ˢ crossingOpenHalf b t) =
      crossingClosedHalf b s ×ˢ crossingClosedHalf b t := by
    rw [closure_prod_eq,closure_crossingOpenHalf hb,closure_crossingOpenHalf hb]
  have hK : IsCompact (closure (crossingOpenHalf b s ×ˢ crossingOpenHalf b t)) :=
    hClosure.symm ▸ (isCompact_crossingClosedHalf b s).prod (isCompact_crossingClosedHalf b t)
  have hT : closure (crossingOpenHalf b s ×ˢ crossingOpenHalf b t) ⊆ (e).target :=
    hClosure.symm ▸ P.closedSector_subset hb hbR s t
  rw [crossingChartSector, ← hClosure]
  exact (image_closure_of_isCompact hK ((e).continuousOn_symm.mono hT)).symm

/-- Exact membership in the physical sector closure within the larger
crossing chart. -/
public theorem mem_closure_sector_iff [T2Space M] {b : ℝ} (hb : 0 < b) (hbR : b < R)
    (s t : Bool) {z : Plane} (hz : z ∈ (e).target) :
    (e).symm z ∈ closure (crossingChartSector e b s t) ↔
      z ∈ crossingClosedHalf b s ×ˢ crossingClosedHalf b t := by
  rw [P.closure_sector hb hbR s t]
  refine ⟨?_,mem_image_of_mem _⟩
  rintro ⟨w,hw,heq⟩
  exact ((e).symm.injOn (P.closedSector_subset hb hbR s t hw) hz heq) ▸ hw

/-- On either original active level, an open ray lies in precisely
the closed sectors on its two sides. -/
public theorem ray_mem_closure_sector_iff [T2Space M] {b u : ℝ} (hb : 0 < b) (hbR : b < R)
    (s t side : Bool) (hu : u ∈ crossingOpenHalf b side) :
    ((e).symm (u,0) ∈ closure (crossingChartSector e b s t) ↔ side = s) ∧
      ((e).symm (0,u) ∈ closure (crossingChartSector e b s t) ↔ side = t) := by
  have huC : u ∈ crossingClosedHalf b side :=
    (mem_crossingClosedHalf_iff_eq_side hu).mpr rfl
  have h0C := zero_mem_crossingClosedHalf hb side
  constructor
  · rw [P.mem_closure_sector_iff hb hbR s t
      (P.closedSector_subset hb hbR side side ⟨huC,h0C⟩)]
    have h0 := zero_mem_crossingClosedHalf hb t
    exact ⟨fun h ↦ (mem_crossingClosedHalf_iff_eq_side hu).mp h.1,
      fun h ↦ ⟨(mem_crossingClosedHalf_iff_eq_side hu).mpr h,h0⟩⟩
  · rw [P.mem_closure_sector_iff hb hbR s t
      (P.closedSector_subset hb hbR side side ⟨h0C,huC⟩)]
    have h0 := zero_mem_crossingClosedHalf hb s
    exact ⟨fun h ↦ (mem_crossingClosedHalf_iff_eq_side hu).mp h.2,
      fun h ↦ ⟨h0,(mem_crossingClosedHalf_iff_eq_side hu).mpr h⟩⟩

/-- For an admissible quadrant and any final component, the closure
of their intersection is the entire closed quadrant precisely for
the component that contains that sector. -/
public theorem mem_closure_finalComponent_inter_sector_iff [T2Space M]
    {b : ℝ} (hb : 0 < b) (hbR : b < R) {s t : Bool}
    (hAd : D.crossingSectorAdmissible p i k s t) (x : M) {z : Plane} (hz : z ∈ (e).target) :
    let C := connectedComponentIn U₁ x
    let Q := crossingChartSector e b s t
    (e).symm z ∈ closure (C ∩ Q) ↔
      z ∈ crossingClosedHalf b s ×ˢ crossingClosedHalf b t ∧ Q ⊆ C := by
  intro C Q
  constructor
  · intro hC
    have hQ := closure_mono inter_subset_right hC
    obtain ⟨w,hwC,hwQ⟩ := closure_nonempty_iff.mp ⟨(e).symm z,hC⟩
    have hSub := P.sector_subset_final_component hb hbR.le hAd hwQ
    rw [← connectedComponentIn_eq hwC] at hSub
    exact ⟨(P.mem_closure_sector_iff hb hbR s t hz).mp hQ,hSub⟩
  · rintro ⟨hZ,hSub⟩
    rw [inter_eq_right.mpr hSub]
    exact (P.mem_closure_sector_iff hb hbR s t hz).mpr hZ

private theorem center_mem_frontier_iff_sector_of_local_eq [T2Space M] {b : ℝ}
    (hb : 0 < b) (hbR : b < R) {A : Set M} (hA : A ⊆ U₀)
    (hLocal : (e).source ∩ A = (e).source ∩ U₁) (x : M) :
    p ∈ frontier (connectedComponentIn A x) ↔
      ∃ s t : Bool, D.crossingSectorAdmissible p i k s t ∧
        crossingChartSector e b s t ⊆ connectedComponentIn A x := by
  let W := (e).symm '' (Ioo (-b) b ×ˢ Ioo (-b) b)
  have hI : Ioo (-b) b ⊆ Ioo (-R) R :=
    fun _ hz ↦ ⟨(neg_lt_neg hbR).trans hz.1,hz.2.trans hbR⟩
  have hBox : Ioo (-b) b ×ˢ Ioo (-b) b ⊆ (e).target := by
    rw [P.crossing.target_eq]
    exact Set.prod_mono hI hI
  have h0 : (0 : Plane) ∈ Ioo (-b) b ×ˢ Ioo (-b) b :=
    ⟨⟨neg_neg_of_pos hb,hb⟩,⟨neg_neg_of_pos hb,hb⟩⟩
  have hCenter : (e).symm 0 = p := by
    rw [← P.crossing.center,(e).left_inv P.crossing.mem_source]
  have hpW : p ∈ W := ⟨0,h0,hCenter⟩
  have hWO : IsOpen W := (e).isOpen_image_symm_of_subset_target
    (isOpen_Ioo.prod isOpen_Ioo) hBox
  have hWS : W ⊆ (e).source := by
    rintro _ ⟨z,hz,rfl⟩
    exact (e).map_target (hBox hz)
  have hSame : W ∩ A = W ∩ U₁ := by
    ext z
    exact ⟨fun hz ↦ ⟨hz.1,(hLocal ▸ (show z ∈ (e).source ∩ A from ⟨hWS hz.1,hz.2⟩)).2⟩,
      fun hz ↦ ⟨hz.1,(hLocal.symm ▸ (show z ∈ (e).source ∩ U₁ from ⟨hWS hz.1,hz.2⟩)).2⟩⟩
  have hCover := hSame.trans (P.local_final_eq_iUnion_admissible hb hbR.le)
  constructor
  · intro hP
    obtain ⟨z,hzW,hzC⟩ := mem_closure_iff.mp (frontier_subset_closure hP) W hWO hpW
    have hzA : z ∈ W ∩ A := ⟨hzW,connectedComponentIn_subset _ _ hzC⟩
    obtain ⟨s,t,hzS⟩ := mem_iUnion₂.mp (hCover ▸ hzA)
    obtain ⟨hAd,hzQ⟩ := mem_iUnion.mp hzS
    have hQA : crossingChartSector e b s t ⊆ A := by
      intro w hw
      have h : w ∈ ⋃ a : Bool, ⋃ c : Bool, ⋃ (_ : D.crossingSectorAdmissible p i k a c),
          crossingChartSector e b a c :=
        mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨hAd,hw⟩⟩⟩
      exact (show w ∈ W ∩ A from hCover.symm ▸ h).2
    have hComp := (P.isOpen_isConnected_sector hb hbR.le s t).2.isPreconnected
      |>.subset_connectedComponentIn hzQ hQA
    exact ⟨s,t,hAd,connectedComponentIn_eq hzC ▸ hComp⟩
  · rintro ⟨s,t,_,hSub⟩
    have hZeroQ := (P.mem_closure_sector_iff hb hbR s t (hBox h0)).mpr
      ⟨zero_mem_crossingClosedHalf hb s,zero_mem_crossingClosedHalf hb t⟩
    have hpQ : p ∈ closure (crossingChartSector e b s t) :=
      (congrArg (fun z : M ↦ z ∈ closure (crossingChartSector e b s t)) hCenter).mp hZeroQ
    have hpGraph : p ∈ D.graph := (P.crossing.graph p P.crossing.mem_source).mpr
      (Or.inl (congrArg Prod.fst P.crossing.center))
    exact ⟨closure_mono hSub hpQ,fun hInt ↦
      (hA (connectedComponentIn_subset _ _ (interior_subset hInt))).2 hpGraph⟩

/-- The original crossing is on a final component frontier exactly
when that component contains an admissible local sector. -/
public theorem center_mem_frontier_final_iff_sector [T2Space M] {b : ℝ}
    (hb : 0 < b) (hbR : b < R) (x : M) :
    p ∈ frontier (connectedComponentIn U₁ x) ↔
      ∃ s t : Bool, D.crossingSectorAdmissible p i k s t ∧
        crossingChartSector e b s t ⊆ connectedComponentIn U₁ x :=
  P.center_mem_frontier_iff_sector_of_local_eq hb hbR sdiff_subset rfl x

/-- The same local sector test enumerates every original material
face incident to the crossing. -/
public theorem center_mem_frontier_original_iff_sector [T2Space M] {b : ℝ}
    (hb : 0 < b) (hbR : b < R) (x : M) :
    p ∈ frontier (connectedComponentIn U₀ x) ↔
      ∃ s t : Bool, D.crossingSectorAdmissible p i k s t ∧
        crossingChartSector e b s t ⊆ connectedComponentIn U₀ x :=
  P.center_mem_frontier_iff_sector_of_local_eq hb hbR Subset.rfl P.local_final_eq_original.symm x

end FinalCrossingPatch

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.Ilmanen1995.PositiveDensityOfLowDefect
public import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Comparing the limiting weight with Hausdorff area

A disjoint ball selection bounds Hausdorff area on the entire support
using the lower mass at actual material limits. Conversely, corrected
monotonicity supplies uniform small-ball upper bounds on bounded sets.
Both comparisons use the ambient Hausdorff measure and allow
noncompact support.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

section HausdorffComparison

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private theorem hausdorff_le_of_quadratic_lower {μ : Measure X} {A U : Set X}
    (hAU : A ⊆ U) (hU : IsOpen U) {c : ℝ} (hc : 0 < c)
    (hl : ∀ x ∈ A, ∀ r : ℝ, 0 < r → r ≤ 1 → c*r^2 ≤ μ.real (Metric.ball x r)) :
    μH[2] A ≤ ENNReal.ofReal (64/c) * μ U := by
  classical
  obtain ⟨a,_,ha,ha0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hs (n : ℕ) (x : A) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r ≤ a n ∧ Metric.ball x.val r ⊆ U := by
    obtain ⟨b,hb,hsub⟩ := Metric.isOpen_iff.mp hU _ (hAU x.property)
    exact ⟨min (min 1 (a n)) b,lt_min (lt_min zero_lt_one (ha n)) hb,
      (min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),
      (Metric.ball_subset_ball (min_le_right _ _)).trans hsub⟩
  choose r hr hr1 hra hrU using hs
  choose I _ hdis hcov using fun n ↦ Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    univ (Subtype.val : A → X) (r n) 1 (fun x _ ↦ hr1 n x) 4 (by norm_num)
  have hI (n : ℕ) : (I n).Countable := (hdis n).countable_of_isOpen
    (fun _ _ ↦ Metric.isOpen_ball) (fun x _ ↦ ⟨x.val,Metric.mem_ball_self (hr n x)⟩)
  let (n : ℕ) : Countable (I n) := hI n
  let T (n : ℕ) (x : I n) := Metric.ball x.val.val (4*r n x.val)
  have hd (n : ℕ) (x : I n) : Metric.ediam (T n x) ≤ ENNReal.ofReal (8 * r n x.val) := by
    apply Metric.ediam_le
    intro y hy z hz
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have h := dist_triangle y x.val.val z
    rw [dist_comm x.val.val z] at h
    linarith [Metric.mem_ball.mp hy,Metric.mem_ball.mp hz]
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (8 * a n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (ha0.const_mul 8)
  refine (Measure.hausdorffMeasure_le_liminf_tsum 2 A _ hlim T
    (.of_forall fun n x ↦ (hd n x).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hra n x.val) (by norm_num)))) ?_).trans ?_
  · refine .of_forall fun n x hx ↦ ?_
    obtain ⟨y,hy,h⟩ := hcov n ⟨x,hx⟩ (mem_univ _)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,h (Metric.mem_ball_self (hr n _))⟩
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  refine .of_forall fun n ↦ ?_
  have hbound : (∑' x : I n, μ (Metric.ball x.val.val (r n x.val))) ≤ μ U := by
    rw [← measure_biUnion (μ := μ) (hI n) (hdis n) (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
    exact measure_mono (iUnion₂_subset fun x _ ↦ hrU n x)
  refine le_trans ?_ (mul_le_mul_right hbound (ENNReal.ofReal (64/c)))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x ↦ ?_
  rw [ENNReal.rpow_two]
  have hlow := ENNReal.ofReal_le_of_le_toReal (hl _ x.val.property _ (hr n x.val) (hr1 n x.val))
  refine (pow_le_pow_left' (hd n x) 2).trans (le_trans ?_ (mul_le_mul_right hlow _))
  rw [← ENNReal.ofReal_pow (by have := hr n x.val; positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  field_simp
  ring

private theorem hausdorff_null_of_quadratic_lower {μ : Measure X} [μ.OuterRegular] {A : Set X}
    (hA : μ A = 0) {c : ℝ} (hc : 0 < c)
    (hl : ∀ x ∈ A, ∀ r : ℝ, 0 < r → r ≤ 1 → c*r^2 ≤ μ.real (Metric.ball x r)) :
    μH[2] A = 0 := by
  by_contra hn
  let d := ENNReal.ofReal (64/c)
  have hpos : d ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 64/c)).ne'
  have htop : d ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨U,hAU,hU,hlt⟩ := A.exists_isOpen_lt_of_lt _ (hA.trans_lt
    (ENNReal.div_pos hn htop))
  rw [ENNReal.lt_div_iff_mul_lt (.inl hpos) (.inl htop),mul_comm] at hlt
  exact hlt.not_ge (hausdorff_le_of_quadratic_lower hAU hU hc hl)

omit [SecondCountableTopology X] in
private theorem hausdorff_normalized_null_iff {A : Set X} :
    μHE[2] A = 0 ↔ μH[2] A = 0 := by
  rw [Measure.euclideanHausdorffMeasure_def,smul_apply,ENNReal.smul_def,smul_eq_mul,
    mul_eq_zero]
  rw [ENNReal.coe_eq_zero,or_iff_right (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero 2)]
  norm_num

omit [SecondCountableTopology X] in
private theorem hausdorff_normalized_lt_top {A : Set X} (hA : μH[2] A < ∞) :
    μHE[2] A < ∞ := by
  rw [Measure.euclideanHausdorffMeasure_def,smul_apply,ENNReal.smul_def,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (by simpa using hA)

end HausdorffComparison

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [T2Space M] [SecondCountableTopology M] [BorelSpace M]
    [IsManifold 𝓘(ℝ,Plane) (↑(⊤ : ℕ∞)) M]

omit [SecondCountableTopology E] in
private theorem lower_ball_uniform
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    {R : ℝ} (x : E) (hx : x ∈ (surfaceVarifoldMass W).support)
    (hxR : ‖x‖ ≤ R) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    Real.pi / (128+(R+1)^2/2) * r^2 ≤ (surfaceVarifoldMass W).real (Metric.ball x r) := by
  have hR := (norm_nonneg x).trans hxR
  refine le_trans ?_ (lower_ball_mass_of_vague_unit_defect S W hV hDef hx hr hr1)
  gcongr

/-- The Euclidean area of the entire spatial support is locally finite
and has no mass on sets of zero spatial weight. -/
public theorem support_area_of_vague_unit_defect
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0)) :
    let μ := surfaceVarifoldMass W
    let ν := (μHE[2] : Measure E).restrict μ.support
    IsFiniteMeasureOnCompacts ν ∧ ν ≪ μ := by
  intro μ ν
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  constructor
  · constructor
    intro K hK
    obtain ⟨R,hR⟩ := hK.isBounded.subset_ball (0:E)
    rw [show ν = (μHE[2] : Measure E).restrict μ.support from rfl,
      Measure.restrict_apply hK.isClosed.measurableSet]
    apply hausdorff_normalized_lt_top
    refine (hausdorff_le_of_quadratic_lower (μ := μ) (inter_subset_left.trans hR)
      Metric.isOpen_ball (by positivity : 0 < Real.pi / (128+(R+1)^2/2)) ?_).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
    intro x hx
    exact lower_ball_uniform S W hV hDef x hx.2 (by simpa [Metric.mem_ball] using
      (Metric.mem_ball.mp (hR hx.1)).le)
  · apply Measure.AbsolutelyContinuous.mk
    intro A hA h0
    rw [show ν = (μHE[2] : Measure E).restrict μ.support from rfl,
      Measure.restrict_apply hA,hausdorff_normalized_null_iff]
    have hcover : A ∩ μ.support ⊆ ⋃ n : ℕ, (A ∩ μ.support) ∩ Metric.ball 0 (n:ℝ) := by
      rw [← inter_iUnion,Metric.iUnion_ball_nat,inter_univ]
    refine measure_mono_null hcover (measure_iUnion_null fun n ↦ ?_)
    refine hausdorff_null_of_quadratic_lower
      (measure_mono_null (inter_subset_left.trans inter_subset_left) h0)
      (by positivity : 0 < Real.pi / (128+((n:ℝ)+1)^2/2)) ?_
    intro x hx
    exact lower_ball_uniform S W hV hDef x hx.1.2 (by simpa using (Metric.mem_ball.mp hx.2).le)

private theorem restrict_ac_hausdorff_of_upper {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {A : Set X} (hA : MeasurableSet A)
    {C : ℝ≥0∞} (hC : C ≠ 0) (hCt : C ≠ ∞)
    (hb : ∀ x ∈ A, ∀ r : ℝ, 0 < r → r < 2 →
      μ (Metric.ball x r) ≤ C * ENNReal.ofReal (r^2)) :
    μ.restrict A ≪ (μHE[2] : Measure X) := by
  have hl : C⁻¹ • μ.restrict A ≤ (μH[2] : Measure X) := by
    apply Measure.le_hausdorffMeasure _ _ 1 zero_lt_one
    intro s hs
    rw [smul_apply,smul_eq_mul, Measure.restrict_apply' hA,ENNReal.inv_mul_le_iff hC hCt,
      ENNReal.rpow_two]
    rcases (s ∩ A).eq_empty_or_nonempty with he|⟨x,hx,hxA⟩
    · rw [he,measure_empty]; exact bot_le
    let d := (Metric.ediam s).toReal
    have hf := (hs.trans_lt ENNReal.one_lt_top).ne
    have hd : d < 2 :=
      lt_of_le_of_lt (ENNReal.toReal_mono ENNReal.one_ne_top hs) (by norm_num)
    have he : ENNReal.ofReal (d^2) = Metric.ediam s ^ 2 := by
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hf]
    rw [← he]
    have hc : Tendsto (fun r : ℝ ↦ C * ENNReal.ofReal (r^2)) (𝓝[>] d)
        (𝓝 (C * ENNReal.ofReal (d^2))) :=
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds
        (continuousAt_id.pow 2))) (.inr hCt)
    apply ge_of_tendsto hc
    filter_upwards [Ioo_mem_nhdsGT hd] with r hr
    have hr0 := ENNReal.toReal_nonneg.trans_lt hr.1
    refine le_trans (measure_mono ?_) (hb x hxA r hr0 hr.2)
    intro y hy
    apply Metric.mem_ball.mpr
    apply (ENNReal.ofReal_lt_ofReal_iff hr0).mp
    rw [← edist_dist]
    exact (Metric.edist_le_ediam_of_mem hy.1 hx).trans_lt
      ((ENNReal.lt_ofReal_iff_toReal_lt hf).mpr hr.1)
  intro s hs
  have hle := hl s
  rw [smul_apply,smul_eq_mul, ENNReal.inv_mul_le_iff hC hCt,
    hausdorff_normalized_null_iff.mp hs,mul_zero] at hle
  exact le_bot_iff.mp hle

omit [SecondCountableTopology E] in
/-- Finite upper area ratios of a weak static shrinker imply absolute
continuity with respect to Euclidean two-dimensional Hausdorff measure. -/
public theorem IsWeakStaticSurfaceShrinker.mass_absolutelyContinuous_area
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) : surfaceVarifoldMass W ≪ (μHE[2] : Measure E) := by
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hac (n : ℕ) : μ.restrict (Metric.ball 0 (n:ℝ)) ≪ (μHE[2] : Measure E) := by
    let C := ENNReal.ofReal (Real.exp (((n:ℝ)+3)/2 * 2) / 2^2) *
      μ (Metric.ball 0 ((n:ℝ)+2)) + 1
    have hC : C ≠ 0 := by unfold C; positivity
    have hCt : C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      measure_ball_lt_top.ne,ENNReal.one_ne_top⟩
    apply restrict_ac_hausdorff_of_upper Metric.isOpen_ball.measurableSet hC hCt
    intro x hx r hr hr2
    have hx0 : ‖x‖ < n := by simpa [Metric.mem_ball] using hx
    have hsub : Metric.ball x 2 ⊆ Metric.ball (0:E) ((n:ℝ)+2) := by
      intro y hy
      apply Metric.mem_ball.mpr
      have h := dist_triangle y x (0:E)
      rw [dist_zero_right x] at h
      linarith [Metric.mem_ball.mp hy]
    have hmono := monotoneOn_weakStaticShrinker_ball_area_ratio W hW x 3
      (show r ∈ Ioo 0 3 from ⟨hr,by linarith⟩) (show (2:ℝ) ∈ Ioo 0 3 by norm_num) hr2.le
    rw [← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne'
      ENNReal.ofReal_ne_top,div_eq_mul_inv,mul_comm,← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hr)]
    refine le_trans ?_ (le_trans hmono ?_)
    · apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      rw [← one_div]
      exact div_le_div_of_nonneg_right (Real.one_le_exp (by positivity)) (sq_nonneg _)
    · refine le_trans ?_ le_self_add
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr)) (measure_mono hsub)
  intro s hs
  have hcov : s ⊆ ⋃ n : ℕ, s ∩ Metric.ball (0:E) (n:ℝ) := by
    rw [← inter_iUnion,Metric.iUnion_ball_nat,inter_univ]
  apply measure_mono_null hcov
  refine measure_iUnion_null fun n ↦ ?_
  rw [← Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
  exact hac n hs

end LeanGeometry.Ilmanen1995

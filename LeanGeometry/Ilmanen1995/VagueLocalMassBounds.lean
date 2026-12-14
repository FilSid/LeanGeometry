module

public import LeanGeometry.Ilmanen1995.WeakAreaBlowup
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.UrysohnsLemma

/-! # Local tests for vague convergence, with compact inner sets -/

namespace LeanGeometry.Ilmanen1995.VagueMeasureTendsto

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

variable {X : Type*} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  {μ : ℕ → Measure X} {ν : Measure X}
  [∀ j, IsFiniteMeasureOnCompacts (μ j)] [IsFiniteMeasureOnCompacts ν]

omit [SecondCountableTopology X] [IsFiniteMeasureOnCompacts ν] in
/-- Vague convergence bounds the mass of any fixed compact set uniformly,
including the finite prefix of the sequence. -/
public theorem exists_uniform_compact_mass (h : VagueMeasureTendsto μ atTop ν)
    {K : Set X} (hK : IsCompact K) (x : X) :
    ∃ C : ℝ≥0, ∀ j, μ j K ≤ C := by
  obtain ⟨r,hr⟩ := hK.isBounded.subset_ball x
  obtain ⟨f,hfK,_,hc,h01⟩ := exists_continuous_one_zero_of_isCompact hK
    Metric.isOpen_ball.isClosed_compl (disjoint_compl_right_iff_subset.mpr hr)
  let a (j : ℕ) := ∫ x, f x ∂μ j
  have ha : Tendsto a atTop (𝓝 (∫ x, f x ∂ν)) := h f f.continuous hc
  obtain ⟨C,hC⟩ := Bornology.IsBounded.exists_norm_le (Metric.isBounded_range_of_tendsto a ha)
  refine ⟨Real.toNNReal (max 0 C), fun j ↦ ?_⟩
  have hi : μ j K ≤ ENNReal.ofReal (a j) :=
    (f.continuous.integrable_of_hasCompactSupport hc).measure_le_integral
      (.of_forall fun z ↦ (h01 z).1) (fun z hz ↦ (hfK hz).ge)
  exact hi.trans (ENNReal.ofReal_le_ofReal
    (le_trans (le_abs_self _) ((by simpa only [Real.norm_eq_abs] using hC (a j) (mem_range_self j) :
      |a j| ≤ C).trans (le_max_right _ _))))

omit [∀ j, IsFiniteMeasureOnCompacts (μ j)] in
/-- All sufficiently late supports meet each positive ball about a point in
the limiting support. A compactly supported test lies inside that ball. -/
public theorem eventually_support_meets_ball (h : VagueMeasureTendsto μ atTop ν)
    {x : X} (hx : x ∈ ν.support) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ j in atTop, (Metric.ball x r ∩ (μ j).support).Nonempty := by
  let K := Metric.closedBall x (r/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hpos : 0 < ν K :=
    ((Measure.mem_support_iff_forall x).1 hx _ (Metric.ball_mem_nhds _ (half_pos hr))).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hKU : K ⊆ Metric.ball x r := Metric.closedBall_subset_ball (half_lt_self hr)
  obtain ⟨f,hfK,hf0,hc,h01⟩ := exists_continuous_one_zero_of_isCompact hK
    Metric.isOpen_ball.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKU)
  have hi : ν K ≤ ENNReal.ofReal (∫ z, f z ∂ν) :=
    (f.continuous.integrable_of_hasCompactSupport hc).measure_le_integral
      (.of_forall fun z ↦ (h01 z).1) (fun z hz ↦ (hfK hz).ge)
  have hIpos := ENNReal.ofReal_pos.mp (hpos.trans_le hi)
  filter_upwards [(h f f.continuous hc).eventually (eventually_gt_nhds hIpos)] with j hj
  exact Measure.nonempty_inter_support_of_pos ((ENNReal.ofReal_pos.mpr hj).trans_le
    (integral_le_measure (fun z _ ↦ (h01 z).2) (fun z hz ↦ (hf0 hz).le)))

omit [SecondCountableTopology X] [IsFiniteMeasureOnCompacts ν] in
/-- Pass an eventual lower bound on a compact inner set to an open outer set.
The test is one on the compact set and zero off the open set. A real error
term tending to zero is allowed. -/
public theorem lower_real_open_of_eventual_compact
    (h : VagueMeasureTendsto μ atTop ν) {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hνU : ν U ≠ ⊤)
    {a b : ℝ} (ha : 0 ≤ a) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ᶠ j in atTop, b ≤ a * (μ j).real K + e j) :
    b ≤ a * ν.real U := by
  obtain ⟨f,hfK,hf0,hc,h01⟩ := exists_continuous_one_zero_of_isCompact hK
    hU.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKU)
  let I (j : ℕ) := ∫ z, f z ∂μ j
  let L := ∫ z, f z ∂ν
  have hi : Tendsto I atTop (𝓝 L) := h f f.continuous hc
  have hlim : Tendsto (fun j ↦ a * I j + e j) atTop (𝓝 (a * L)) := by
    simpa only [add_zero] using (hi.const_mul a).add he
  have hLower : b ≤ a * L := by
    apply ge_of_tendsto hlim
    filter_upwards [hb] with j hj
    have hB : μ j K ≤ ENNReal.ofReal (I j) :=
      (f.continuous.integrable_of_hasCompactSupport hc).measure_le_integral
        (.of_forall fun z ↦ (h01 z).1) (fun z hz ↦ (hfK hz).ge)
    have hI0 : 0 ≤ I j := integral_nonneg fun z ↦ (h01 z).1
    have hBR : (μ j).real K ≤ I j := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal hI0] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
    exact hj.trans (add_le_add_left (mul_le_mul_of_nonneg_left hBR ha) _)
  have hUpper : ENNReal.ofReal L ≤ ν U :=
    integral_le_measure (fun z _ ↦ (h01 z).2) (fun z hz ↦ (hf0 hz).le)
  have hL0 : 0 ≤ L := integral_nonneg fun z ↦ (h01 z).1
  have hLR : L ≤ ν.real U := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hL0] using ENNReal.toReal_mono hνU hUpper
  exact hLower.trans (mul_le_mul_of_nonneg_left hLR ha)

end LeanGeometry.Ilmanen1995.VagueMeasureTendsto

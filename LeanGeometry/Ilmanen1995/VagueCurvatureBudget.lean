module

public import LeanGeometry.Ilmanen1995.CurvatureAtomConcentration
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Strict small energy and the limiting curvature budget -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace VagueMeasureTendsto

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {l : Filter ι} {μ : ι → Measure X} {ν : Measure X}

/-- A strict upper bound for the limit mass of a compact set holds
eventually for that same compact set in the approximating measures. -/
public theorem eventually_measure_compact_lt
    [ν.OuterRegular] [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    (hconv : VagueMeasureTendsto μ l ν) {K : Set X} (hK : IsCompact K)
    {b : ℝ≥0∞} (hb : ν K < b) :
    ∀ᶠ i in l, μ i K < b := by
  by_contra hn
  have hFreq : ∃ᶠ i in l, b ≤ μ i K :=
    (not_eventually.mp hn).mono fun _ hi ↦ le_of_not_gt hi
  exact hb.not_ge (measure_compact_ge_of_vague_tendsto_frequently hconv hK hFreq)

/-- A moving upper mass bound on an open set passes to the limit whenever
the sequence of bounds converges. -/
public theorem measure_open_le_of_tendsto_bound
    [l.NeBot] [Measure.Regular ν]
    (hconv : VagueMeasureTendsto μ l ν) {U : Set X} (hU : IsOpen U)
    {b : ι → ℝ≥0∞} {a : ℝ≥0∞} (hb : Tendsto b l (𝓝 a))
    (hBound : ∀ᶠ i in l, μ i U ≤ b i) :
    ν U ≤ a := by
  by_contra! hn
  obtain ⟨c, hac, hcν⟩ := exists_between hn
  apply hcν.not_ge (measure_open_le_of_vague_tendsto hconv hU ?_)
  filter_upwards [hBound, hb.eventually (eventually_lt_nhds hac)] with i hi hib
  exact hi.trans hib.le

end VagueMeasureTendsto

section Balls

variable {X ι : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {l : Filter ι} {μ : ι → Measure X} {ν : Measure X}

/-- At a point strictly below the atom threshold, a closed neighborhood
has simultaneous strict upper bounds for the limit and eventually for
the prelimit, with a common upper bound below the threshold. -/
public theorem exists_closedBall_joint_slack_of_singleton_lt
    [ν.OuterRegular] [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    (hconv : VagueMeasureTendsto μ l ν) (x : X) {ε : ℝ≥0∞} (hx : ν {x} < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ≥0∞, b < ε ∧ ν (Metric.closedBall x r) < b ∧
      ∀ᶠ i in l, μ i (Metric.closedBall x r) < b := by
  obtain ⟨b, hb, hbε⟩ := exists_between hx
  obtain ⟨U, hU, hUo, hUb⟩ := ({x} : Set X).exists_isOpen_lt_of_lt b hb
  obtain ⟨d, hd, hBall⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds (hU (mem_singleton x)))
  have hClosed : ν (Metric.closedBall x (d/2)) < b :=
    (measure_mono ((Metric.closedBall_subset_ball (half_lt_self hd)).trans hBall)).trans_lt hUb
  exact ⟨d/2,half_pos hd,b,hbε,hClosed,hconv.eventually_measure_compact_lt (isCompact_closedBall _ _) hClosed⟩

/-- On each compact region disjoint from the large atoms, one radius and
one upper mass bound with strict slack work for all centers. The same
bound controls the limit and eventually every approximating measure. -/
public theorem exists_uniform_closedBall_joint_slack_of_no_large_atom
    [ν.OuterRegular] [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    (hconv : VagueMeasureTendsto μ l ν) {K : Set X} (hK : IsCompact K)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hSmall : ∀ x ∈ K, ν {x} < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ≥0∞, b < ε ∧
      (∀ x ∈ K, ν (Metric.closedBall x r) < b) ∧
      ∀ᶠ i in l, ∀ x ∈ K, μ i (Metric.closedBall x r) < b := by
  classical
  choose d hd b hb hν hμ using fun x : K ↦
    exists_closedBall_joint_slack_of_singleton_lt hconv x.val (hSmall x.val x.property)
  let U (x : K) := Metric.ball x.val (d x)
  have hU (x : K) : IsOpen (U x) := Metric.isOpen_ball
  have hCover : K ⊆ ⋃ x : K, U x := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (hd ⟨x,hx⟩)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hCover
  let V (x : t) := U x.val
  have hV : K ⊆ ⋃ x : t, V x := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hxy⟩
  obtain ⟨r, hr, hrCover⟩ := lebesgue_number_lemma_of_metric hK (fun x : t ↦ hU x.val) hV
  have hEventually : ∀ᶠ i in l, ∀ y ∈ t, μ i (Metric.closedBall y.val (d y)) < b y := by
    rw [eventually_all_finset]
    exact fun y _ ↦ hμ y
  let B := t.sup b
  have hB : B < ε := (Finset.sup_lt_iff hε).mpr (fun y _ ↦ hb y)
  have hSubset (x : X) (hx : x ∈ K) :
      ∃ y : t, Metric.closedBall x (r/2) ⊆ Metric.closedBall y.val.val (d y.val) := by
    obtain ⟨y, hy⟩ := hrCover x hx
    exact ⟨y, (Metric.closedBall_subset_ball (half_lt_self hr)).trans
      (hy.trans Metric.ball_subset_closedBall)⟩
  refine ⟨r/2,half_pos hr,B,hB, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := hSubset x hx
    exact ((measure_mono hy).trans_lt (hν y.val)).trans_le (Finset.le_sup y.property)
  · filter_upwards [hEventually] with i hi x hx
    obtain ⟨y,hy⟩ := hSubset x hx
    exact ((measure_mono hy).trans_lt (hi y.val y.property)).trans_le (Finset.le_sup y.property)

/-- Quadratic upper bounds on prelimit open balls, with vanishing error
at each radius, give the same bound on every closed ball of the limit. -/
public theorem measure_closedBall_le_of_vague_quadratic_budget
    [l.NeBot] [ν.Regular]
    (hconv : VagueMeasureTendsto μ l ν) (x : X) (A C : ℝ)
    (hBudget : ∀ r : ℝ, 0 < r → ∃ e : ι → ℝ, Tendsto e l (𝓝 0) ∧
      ∀ᶠ i in l, μ i (Metric.ball x r) ≤ ENNReal.ofReal (A + C*r^2 + e i))
    {R : ℝ} (hR : 0 ≤ R) :
    ν (Metric.closedBall x R) ≤ ENNReal.ofReal (A + C*R^2) := by
  have hOpen (r : ℝ) (hr : 0 < r) : ν (Metric.ball x r) ≤ ENNReal.ofReal (A+C*r^2) := by
    obtain ⟨e,he,hBound⟩ := hBudget r hr
    have hLimit : Tendsto (fun i ↦ ENNReal.ofReal (A+C*r^2 + e i)) l
        (𝓝 (ENNReal.ofReal (A+C*r^2))) := by
      have hCt : Continuous (fun t : ℝ ↦ ENNReal.ofReal (A+C*r^2 + t)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
      change Tendsto ((fun t : ℝ ↦ ENNReal.ofReal (A+C*r^2 + t)) ∘ e) l _
      simpa only [add_zero] using (hCt.tendsto 0).comp he
    exact hconv.measure_open_le_of_tendsto_bound Metric.isOpen_ball hLimit hBound
  have hContinuous : Continuous (fun r : ℝ ↦ ENNReal.ofReal (A+C*r^2)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))
  have hLim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (A+C*r^2)) (𝓝[>] R) (𝓝 (ENNReal.ofReal (A+C*R^2))) :=
    hContinuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hLim
  filter_upwards [self_mem_nhdsWithin (s := Ioi R)] with r hr
  exact (measure_mono (Metric.closedBall_subset_ball hr)).trans (hOpen r (hR.trans_lt hr))

/-- The exact cardinal bound for threshold atoms in a closed ball of the
limit of curvature measures with a quadratic budget and vanishing error. -/
public theorem finite_largeAtomSet_closedBall_ncard_mul_le_of_vague_quadratic_budget
    [l.NeBot] [ν.Regular]
    (hconv : VagueMeasureTendsto μ l ν) (x : X) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hBudget : ∀ r : ℝ, 0 < r → ∃ e : ι → ℝ, Tendsto e l (𝓝 0) ∧
      ∀ᶠ i in l, μ i (Metric.ball x r) ≤ ENNReal.ofReal (A + C*r^2 + e i))
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    (largeAtomSet ν (Metric.closedBall x R) (ENNReal.ofReal ε)).Finite ∧
      ((largeAtomSet ν (Metric.closedBall x R) (ENNReal.ofReal ε)).ncard : ℝ) * ε ≤ A + C*R^2 := by
  have hMass := measure_closedBall_le_of_vague_quadratic_budget hconv x A C hBudget hR
  obtain ⟨hFin,hCount⟩ := finite_largeAtomSet_ncard_mul_le ν
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMass) (ENNReal.ofReal_pos.mpr hε)
  refine ⟨hFin, ?_⟩
  have hBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hCount.trans hMass)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hε.le,
    ENNReal.toReal_ofReal (add_nonneg hA (mul_nonneg hC (sq_nonneg R)))] using hBound

end Balls
end LeanGeometry.Ilmanen1995

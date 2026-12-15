module

public import LeanGeometry.Ilmanen1995.IntegralFlatLimit
public import LeanGeometry.Ilmanen1995.RegularAnnularCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Filter.Curry

/-! # Uniform lower ratios for late approximations on each small annulus -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace MaterialCutMass

variable {E : Type*} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure E} {ν : Measure E} [ν.Regular]
    [∀ j, IsFiniteMeasureOnCompacts (μ j)] {x : E} {m : ℝ}

local notation "scales" => (Filter.curry (𝓝[>] (0:ℝ)) (atTop : Filter ℕ))

variable (hV : VagueMeasureTendsto μ atTop ν)
    (hd : Tendsto (fun r ↦ ν.real (Metric.ball x r) / (Real.pi*r^2)) (𝓝[>] 0) (𝓝 m))

include hd in
omit [∀ j, IsFiniteMeasureOnCompacts (μ j)] [ν.Regular] [ProperSpace E] [BorelSpace E] in
private theorem scaled_ball_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun a : ℝ ↦ ν.real (Metric.ball x (a*s)) / a^2) (𝓝[>] 0)
      (𝓝 (Real.pi*m*s^2)) := by
  have h : Tendsto (fun a : ℝ ↦ a*s) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, (show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).mono
      fun _ ha ↦ mul_pos ha hs⟩
    simpa using (show Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).mul_const s
  rw [show Real.pi*m*s^2 = m*(Real.pi*s^2) by ring]
  apply ((hd.comp h).mul_const (Real.pi*s^2)).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hp : 0 < a := ha
  dsimp only [comp_apply]
  field_simp [Real.pi_ne_zero]

include hV hd in
private theorem scaled_lower {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (h : c < Real.pi*m*s^2) :
    ∀ᶠ p in scales, c*p.1^2 < (μ p.2).real (Metric.ball x (p.1*s)) := by
  apply eventually_curry_iff.mpr
  filter_upwards [self_mem_nhdsWithin,
    (scaled_ball_limit hd hs).eventually (Ioi_mem_nhds h)] with a ha hb
  have hp : 0 < a := ha
  have hv := (lt_div_iff₀ (sq_pos_of_pos hp)).mp hb
  have hn : 0 ≤ c*a^2 := mul_nonneg hc (sq_nonneg _)
  have hw : ENNReal.ofReal (c*a^2) < ν (Metric.ball x (a*s)) :=
    (ENNReal.ofReal_lt_iff_lt_toReal hn measure_ball_lt_top.ne).mpr hv
  filter_upwards [hV.eventually_lt_measure_open Metric.isOpen_ball hw] with i hi
  exact (ENNReal.ofReal_lt_iff_lt_toReal hn measure_ball_lt_top.ne).mp hi

include hV hd in
private theorem scaled_upper {s c : ℝ} (hs : 0 < s) (h : Real.pi*m*s^2 < c) :
    ∀ᶠ p in scales, (μ p.2).real (Metric.closedBall x (p.1*s)) < c*p.1^2 := by
  have ht : Continuous (fun t : ℝ ↦ Real.pi*m*t^2) := by fun_prop
  obtain ⟨v,hv,hsv⟩ := ((ht.continuousAt (x := s)).eventually (Iio_mem_nhds h)
    |>.filter_mono (nhdsWithin_le_nhds (s := Ioi s)) |>.and
    (show ∀ᶠ v in 𝓝[>] s, s < v from self_mem_nhdsWithin)).exists
  apply eventually_curry_iff.mpr
  filter_upwards [self_mem_nhdsWithin,(scaled_ball_limit hd (hs.trans hsv)).eventually
    (Iio_mem_nhds hv)] with a ha hb
  have hp : 0 < a := ha
  have hv' := (div_lt_iff₀ (sq_pos_of_pos hp)).mp hb
  have hw : ν (Metric.ball x (a*v)) < ENNReal.ofReal (c*a^2) :=
    (ENNReal.lt_ofReal_iff_toReal_lt measure_ball_lt_top.ne).mpr hv'
  have hc := (measure_mono (Metric.closedBall_subset_ball (mul_lt_mul_of_pos_left hsv hp))).trans_lt hw
  filter_upwards [hV.eventually_measure_compact_lt (isCompact_closedBall _ _) hc] with i hi
  exact (ENNReal.lt_ofReal_iff_toReal_lt (isCompact_closedBall _ _).measure_lt_top.ne).mp hi

include hV hd in
private theorem uniform_lower {α : ℝ} (ha : 0 ≤ α) (hm : α < m)
    {Z : Set ℝ} (hz : IsCompact Z) (hpos : ∀ s ∈ Z, 0 < s) :
    ∀ᶠ p in scales, ∀ t ∈ Z,
      Real.pi*α*(p.1*t)^2 < (μ p.2).real (Metric.ball x (p.1*t)) := by
  let A : Set (ℝ × (ℝ × ℕ)) := {z | Real.pi*α*(z.2.1*z.1)^2 <
    (μ z.2.2).real (Metric.ball x (z.2.1*z.1))}
  have hA : A ∈ (𝓝ˢ Z) ×ˢ scales := by
    apply hz.mem_nhdsSet_prod_of_forall
    intro s hs
    have h0 := hpos s hs
    obtain ⟨c,hc,hc'⟩ := exists_between
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hm Real.pi_pos) (sq_pos_of_pos h0))
    have ht : Continuous (fun t : ℝ ↦ Real.pi*m*t^2) := by fun_prop
    have ht' : Continuous (fun t : ℝ ↦ Real.pi*α*t^2) := by fun_prop
    have hnear : ∀ᶠ u in 𝓝 s, c < Real.pi*m*u^2 ∧ 0 < u :=
      ((ht.continuousAt (x := s)).eventually (Ioi_mem_nhds hc')).and (eventually_gt_nhds h0)
    obtain ⟨v,⟨hcv,hv⟩,hvs⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ u in 𝓝[<] s, u < s from self_mem_nhdsWithin)).exists
    have hm' := scaled_lower hV hd hv (le_trans (by positivity) hc.le) hcv
    have hps : ∀ᶠ p in scales, 0 < p.1 :=
      eventually_curry_iff.mpr ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).mono
        fun _ h ↦ Eventually.of_forall fun _ ↦ h)
    have ht0 : ∀ᶠ t in 𝓝 s, v < t ∧ Real.pi*α*t^2 < c :=
      (eventually_gt_nhds hvs).and ((ht'.continuousAt (x := s)).eventually (Iio_mem_nhds hc))
    apply (ht0.prod_mk (hm'.and hps)).mono
    rintro ⟨t,a,i⟩ ⟨⟨hvt,hct⟩,hmi,hap⟩
    change 0 < a at hap
    change Real.pi*α*(a*t)^2 < (μ i).real (Metric.ball x (a*t))
    calc
      _ = (Real.pi*α*t^2)*a^2 := by ring
      _ < c*a^2 := mul_lt_mul_of_pos_right hct (sq_pos_of_pos hap)
      _ < (μ i).real (Metric.ball x (a*v)) := hmi
      _ ≤ _ := measureReal_mono (Metric.ball_subset_ball
        (mul_le_mul_of_nonneg_left hvt.le hap.le)) measure_ball_lt_top.ne
  obtain ⟨U,hU,V,hV',hUV⟩ := mem_prod_iff.mp hA
  exact mem_of_superset hV' fun p hp t ht ↦ hUV (a := (t,p)) ⟨subset_of_mem_nhdsSet hU ht,hp⟩

end MaterialCutMass

end LeanGeometry.Ilmanen1995

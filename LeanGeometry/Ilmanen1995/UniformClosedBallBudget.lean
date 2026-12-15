module

public import LeanGeometry.Ilmanen1995.VagueCurvatureBudget
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-! # Uniform estimates in the radius under vague convergence -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A continuous upper budget for every limit closed ball gives a
simultaneous budget, with arbitrarily small slack, at all radii in
a compact range. No convergence on individual spheres is required. -/
public theorem VagueMeasureTendsto.eventually_closedBall_budget
    {μ : ℕ → Measure X} [∀ j, IsFiniteMeasureOnCompacts (μ j)] {Λ : Measure X} [Λ.OuterRegular]
    (h : VagueMeasureTendsto μ atTop Λ) (x : X) {B : ℝ → ℝ} (hc : Continuous B)
    (hp : ∀ r : ℝ, 0 ≤ r → 0 ≤ B r)
    (hb : ∀ r : ℝ, 0 ≤ r → Λ (Metric.closedBall x r) ≤ ENNReal.ofReal (B r))
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ r ∈ Icc 0 R,
      μ j (Metric.closedBall x r) < ENNReal.ofReal (B r+ε) := by
  by_contra hn
  choose σ hσ hbad using frequently_atTop.mp (not_eventually.mp hn)
  have ht : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  push Not at hbad
  choose r hr hfail using hbad
  obtain ⟨a,ha,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq (x := r) hr
  have hB : Tendsto B (𝓝[>] a) (𝓝 (B a)) := hc.continuousWithinAt
  obtain ⟨b,hb₁,hb₂⟩ := ((show ∀ᶠ b in 𝓝[>] a, b ∈ Ioi a from self_mem_nhdsWithin).and
    (hB.eventually (gt_mem_nhds (show B a < B a + ε/2 by linarith)))).exists
  have ha₁ : a < b := hb₁
  have hpos := hp a ha.1
  have hb' : Λ (Metric.closedBall x b) < ENNReal.ofReal (B a + ε/2) :=
    (hb b (ha.1.trans ha₁.le)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hb₂)
  have hx := (ht.comp hφ.tendsto_atTop).eventually
    (h.eventually_measure_compact_lt (isCompact_closedBall _ _) hb')
  have hL := (hc.continuousAt.tendsto.comp hl).add_const ε
  obtain ⟨j,hj,hjb,hja⟩ := (hx.and ((hl.eventually (gt_mem_nhds ha₁)).and
    (hL.eventually (lt_mem_nhds (show B a + ε/2 < B a + ε by linarith))))).exists
  exact hj.not_ge ((ENNReal.ofReal_le_ofReal hja.le).trans ((hfail (φ j)).trans
    (measure_mono (Metric.closedBall_subset_closedBall hjb.le))))

end LeanGeometry.Ilmanen1995

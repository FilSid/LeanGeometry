module

public import LeanGeometry.Ilmanen1995.ScaledRegularCut
public import LeanGeometry.Ilmanen1995.StaticShrinkerSpatialTangents
import LeanGeometry.Ilmanen1995.VagueCurvatureBudget
import all LeanGeometry.Ilmanen1995.ScaledRegularCut
import all LeanGeometry.Ilmanen1995.BlowupAtlasWeakMacroComponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Approximating an annulus of nearly constant area ratio

A strict margin in both the radii and the ratios permits simultaneous transfer
to all radii of the unit annulus. This uses vague convergence, including at
radii whose limiting spheres have positive measure.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E} {a κ b σ δ : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem uniform_ratio_bounds [ProperSpace E]
    {μ : ℕ → Measure E} {ν : Measure E} [ν.Regular]
    [∀ i, IsFiniteMeasureOnCompacts (μ i)] (hv : VagueMeasureTendsto μ atTop ν)
    (ha : 0 < a) (hκ : κ < 1) (hs : σ < δ) (hb : σ ≤ b)
    (hw : ∀ r ∈ Icc (κ*a) (4*a), Real.pi * (b - σ) * r^2 < ν.real (ball p r) ∧
      ν.real (closedBall p r) < Real.pi * (b + σ) * r^2) :
    ∀ᶠ i in atTop, ∀ r ∈ Icc a (2*a),
      Real.pi * (b - δ) * r^2 < (μ i).real (ball p r) ∧
      (μ i).real (closedBall p r) < Real.pi * (b + δ) * r^2 := by
  let l (d t : ℝ) := Real.pi * (b - d) * t^2
  let u (d t : ℝ) := Real.pi * (b + d) * t^2
  have hl (d) : Continuous (l d) := by unfold l; fun_prop
  have hu (d) : Continuous (u d) := by unfold u; fun_prop
  let A : Set (ℝ × ℕ) := {z | l δ z.1 < (μ z.2).real (ball p z.1) ∧
    (μ z.2).real (closedBall p z.1) < u δ z.1}
  have hA : A ∈ (𝓝ˢ (Icc a (2*a))) ×ˢ atTop := by
    apply isCompact_Icc.mem_nhdsSet_prod_of_forall
    intro r hr
    have hr0 := ha.trans_le hr.1
    have h₁ : κ*a < r := (mul_lt_of_lt_one_left ha hκ).trans_le hr.1
    have h₂ : r < 4*a := by linarith only [hr.2, ha]
    have hL : l δ r < l σ r :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith) Real.pi_pos) (sq_pos_of_pos hr0)
    have hU : u σ r < u δ r :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith) Real.pi_pos) (sq_pos_of_pos hr0)
    obtain ⟨v, ⟨hv₁, hv₂⟩, hv₃⟩ := (((hl σ).continuousAt.eventually
      (Ioi_mem_nhds hL)).and ((eventually_gt_nhds h₁).and
      (eventually_lt_nhds h₂)) |>.filter_mono (nhdsWithin_le_nhds (s := Iio r)) |>.and
        (show ∀ᶠ v in 𝓝[<] r, v < r from self_mem_nhdsWithin)).exists
    obtain ⟨w, ⟨hw₁, hw₂⟩, hw₃⟩ := (((hu σ).continuousAt.eventually
      (Iio_mem_nhds hU)).and ((eventually_gt_nhds h₁).and
      (eventually_lt_nhds h₂)) |>.filter_mono (nhdsWithin_le_nhds (s := Ioi r)) |>.and
        (show ∀ᶠ w in 𝓝[>] r, r < w from self_mem_nhdsWithin)).exists
    have hln : 0 ≤ l σ v := mul_nonneg (mul_nonneg Real.pi_nonneg (sub_nonneg.mpr hb))
      (sq_nonneg _)
    have hlow := hv.eventually_lt_measure_open (isOpen_ball (x := p) (ε := v))
      ((ENNReal.ofReal_lt_iff_lt_toReal hln measure_ball_lt_top.ne).mpr
        (hw v (Ioo_subset_Icc_self hv₂)).1)
    have hupp := hv.eventually_measure_compact_lt (isCompact_closedBall p w)
      ((ENNReal.lt_ofReal_iff_toReal_lt (isCompact_closedBall _ _).measure_lt_top.ne).mpr
        (hw w (Ioo_subset_Icc_self hw₂)).2)
    have hn : ∀ᶠ t in 𝓝 r, (v < t ∧ t < w) ∧ l δ t < l σ v ∧ u σ w < u δ t :=
      ((eventually_gt_nhds hv₃).and (eventually_lt_nhds hw₃)).and
        (((hl δ).continuousAt.eventually (Iio_mem_nhds hv₁)).and
          ((hu δ).continuousAt.eventually (Ioi_mem_nhds hw₁)))
    apply (hn.prod_mk (hlow.and hupp)).mono
    rintro ⟨t, i⟩ ⟨⟨⟨hvt, htw⟩, hl', hu'⟩, hli, hui⟩
    have hlr : l σ v < (μ i).real (ball p v) :=
      (ENNReal.ofReal_lt_iff_lt_toReal hln measure_ball_lt_top.ne).mp hli
    have hur : (μ i).real (closedBall p w) < u σ w := ENNReal.toReal_lt_of_lt_ofReal hui
    exact ⟨(hl'.trans hlr).trans_le (measureReal_mono (ball_subset_ball hvt.le)
      measure_ball_lt_top.ne), (measureReal_mono (closedBall_subset_closedBall htw.le)
      (isCompact_closedBall _ _).measure_lt_top.ne).trans_lt (hur.trans hu')⟩
  obtain ⟨D, hD, J, hJ, hsub⟩ := mem_prod_iff.mp hA
  exact mem_of_superset hJ fun i hi r hr ↦ hsub (a := (r, i)) ⟨subset_of_mem_nhdsSet hD hr, hi⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [MeasurableSpace M] [BorelSpace M] {X : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)}

/-- Uniform area ratio control for the zoomed smooth approximations. -/
public theorem eventually_unit_annulus_bounds [W.Regular]
    (hv : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (ha : 0 < a) (hκ : κ < 1) (hs : σ < δ) (hb : σ ≤ b)
    (hw : ∀ r ∈ Icc (κ*a) (4*a),
      Real.pi * (b - σ) * r^2 < (surfaceVarifoldMass W).real (ball p r) ∧
      (surfaceVarifoldMass W).real (closedBall p r) < Real.pi * (b + σ) * r^2) :
    ∀ᶠ i in atTop, ∀ r ∈ Icc (1 : ℝ) 2,
      let Z := (X i).parabolicZoom p ha
      Real.pi * (b - δ) * r^2 < (surfaceVarifoldMass Z.varifold).real (ball 0 r) ∧
      (surfaceVarifoldMass Z.varifold).real (closedBall 0 r) < Real.pi * (b + δ) * r^2 := by
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  let : ∀ i, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (X i).varifold) :=
    fun i ↦ by
      let := (X i).isFiniteMeasureOnCompacts_varifold
      exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  filter_upwards [uniform_ratio_bounds hv.surfaceVarifoldMass ha hκ hs hb hw] with i hi
  intro r hr Z
  obtain ⟨h₁, h₂⟩ := hi (a*r) ⟨le_mul_of_one_le_right ha.le hr.1,
    by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr.2 ha.le⟩
  unfold Z
  rw [ProperImmersedSurfaceSlice.varifold_parabolicZoom, Measure.real, Measure.real,
    surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball _ _ ha,
    surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_closedBall _ _ ha,
    smul_zero, add_zero, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), inv_pow, inv_mul_eq_div, inv_mul_eq_div,
    lt_div_iff₀ (sq_pos_of_pos ha), div_lt_iff₀ (sq_pos_of_pos ha)]
  exact ⟨(by ring : Real.pi * (b-δ) * r^2 * a^2 = _).trans_lt h₁,
    h₂.trans_eq (by ring)⟩

end LeanGeometry.Ilmanen1995

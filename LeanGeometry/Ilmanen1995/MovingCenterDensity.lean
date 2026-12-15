module

public import LeanGeometry.Ilmanen1995.IntegerDensityNeighborhoods
public import LeanGeometry.Ilmanen1995.PlaneSumSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Lower density and local Hausdorff convergence under spatial rescaling -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- Membership of a moving center in the rescaled support. -/
public theorem mem_support_parabolicAreaRescale_iff
    (μ : Measure E) (x z : E) {r : ℝ} (hr : 0 < r) :
    z ∈ (parabolicAreaRescale x r μ).support ↔ x + r • z ∈ μ.support := by
  rw [Metric.nhds_basis_ball.mem_measureSupport,Metric.nhds_basis_ball.mem_measureSupport]
  have h : 0 < ENNReal.ofReal (r⁻¹^2) := by positivity
  constructor
  · intro hs s hsp
    have hl := hs (s/r) (div_pos hsp hr)
    rw [parabolicAreaRescale_ball x z hr,mul_div_cancel₀ _ hr.ne'] at hl
    exact (ENNReal.mul_pos_iff.mp hl).2
  · intro hs s hsp
    rw [parabolicAreaRescale_ball x z hr]
    exact ENNReal.mul_pos_iff.mpr ⟨h,hs _ (mul_pos hr hsp)⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem disk_bound_limit {μ : ℕ → Measure E} {ν : Measure E}
    [ProperSpace E] [IsFiniteMeasureOnCompacts ν]
    [∀ i, IsFiniteMeasureOnCompacts (μ i)] (hv : VagueMeasureTendsto μ atTop ν)
    {z : ℕ → E} {y : E} (hz : Tendsto z atTop (𝓝 y)) {d : ℝ}
    (hl : ∀ r : ℝ, 0 < r → ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 (d*(Real.pi*r^2))) ∧
      ∀ᶠ i in atTop, b i ≤ (μ i).real (Metric.ball (z i) r))
    (R : ℝ) (hR : 0 < R) :
    d ≤ ν.real (Metric.ball y R)/(Real.pi*R^2) := by
  refine (le_div_iff₀ (by positivity)).mpr ?_
  have ht : Tendsto (fun r : ℝ ↦ d*(Real.pi*r^2)) (𝓝[<] R) (𝓝 (d*(Real.pi*R^2))) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuousAt_const.mul
      (continuousAt_const.mul (continuousAt_id.pow _))))
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  let K := Metric.closedBall y ((r+R)/2)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hsub : K ⊆ Metric.ball y R := Metric.closedBall_subset_ball (by linarith [hr.2])
  obtain ⟨b,hb,hbl⟩ := hl r hr.1
  have he : Tendsto (fun i ↦ d*(Real.pi*r^2) - b i) atTop (𝓝 0) := by
    have hh := hb.const_sub (d*(Real.pi*r^2))
    convert hh using 2
    ring
  rw [← one_mul (ν.real _)]
  apply hv.lower_real_open_of_eventual_compact hk Metric.isOpen_ball hsub
    measure_ball_lt_top.ne zero_le_one he
  filter_upwards [hbl,Metric.tendsto_nhds.mp hz ((R-r)/2) (by linarith [hr.2])]
    with i hi hi'
  have hs : Metric.ball (z i) r ⊆ K := by
    intro x hx
    exact Metric.mem_closedBall.mpr (by
      linarith [Metric.mem_ball.mp hx,dist_triangle x (z i) y])
  have h := hi.trans (measureReal_mono hs hk.measure_lt_top.ne)
  linarith

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {θ : E → ℝ} {x : E} {p : ℕ → E} {r : ℕ → ℝ} {ν : Measure E}
    [IsFiniteMeasureOnCompacts ν]

/-- Along a convergent rescaling, a local uniform density lower bound
persists on every disk about a limit of rescaled support points. The
centers of rescaling and the observed support points may both move. -/
public theorem IsWeakStaticSurfaceShrinker.lower_bound_at_moving_centers
    (hW : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hp : Tendsto p atTop (𝓝 x)) (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    (hv : VagueMeasureTendsto (fun i ↦ parabolicAreaRescale (p i) (r i)
      (surfaceVarifoldMass W)) atTop ν)
    {d : ℝ} (hd : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → d ≤ θ y)
    {z : ℕ → E} {y : E} (ht : Tendsto z atTop (𝓝 y))
    (hs : ∀ i, z i ∈ (parabolicAreaRescale (p i) (r i) (surfaceVarifoldMass W)).support) :
    ∀ R : ℝ, 0 < R → d ≤ ν.real (Metric.ball y R)/(Real.pi*R^2) := by
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let (i : ℕ) : IsFiniteMeasureOnCompacts (parabolicAreaRescale (p i) (r i) μ) :=
    isFiniteMeasureOnCompacts_parabolicAreaRescale _ (hr i) _
  let q (i : ℕ) := p i + r i • z i
  have hq : Tendsto q atTop (𝓝 x) := by simpa [q] using hp.add (hz.smul ht)
  have hqs (i : ℕ) : q i ∈ μ.support :=
    (mem_support_parabolicAreaRescale_iff _ _ _ (hr i)).mp (hs i)
  apply disk_bound_limit hv ht
  intro s hs
  let k (i : ℕ) := Real.exp (((‖q i‖+1)/2)*(r i*s))
  have hk : Tendsto k atTop (𝓝 1) := by
    simpa [k] using (((hq.norm.add_const 1).div_const 2).mul (hz.mul_const s)).rexp
  refine ⟨fun i ↦ d*(Real.pi*s^2) / k i,?_,?_⟩
  · have h := (tendsto_const_nhds (x := d*(Real.pi*s^2))).div hk one_ne_zero
    rw [div_one] at h
    exact h
  have h0 : Tendsto (fun i ↦ r i*s) atTop (𝓝 0) := by simpa using hz.mul_const s
  filter_upwards [hq.eventually hd,h0.eventually_lt_const zero_lt_one] with i hi hi'
  have hr' := hr i
  have hki : 0 < k i := Real.exp_pos _
  have h := (hi (hqs i)).trans (hW.density_le_corrected_ratio (hθ _ (hqs i)).2.1
    ⟨mul_pos hr' hs,hi'⟩)
  rw [measureReal_def,parabolicAreaRescale_ball _ _ hr',ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  change _ ≤ (r i)⁻¹ ^ 2 * μ.real (Metric.ball (q i) (r i*s))
  rw [div_le_iff₀ hki]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Real.pi*s^2)).trans_eq ?_
  change k i * (μ.real (Metric.ball (q i) (r i*s))/(Real.pi*(r i*s)^2)) * _ = _
  field_simp

/-- The limiting support is precisely the local Hausdorff limit of the
rescaled supports. The positive integer bound precludes lost components. -/
public theorem IsWeakStaticSurfaceShrinker.tendstoLocallyHausdorff_spatial
    (hW : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hp : Tendsto p atTop (𝓝 x)) (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    (hv : VagueMeasureTendsto (fun i ↦ parabolicAreaRescale (p i) (r i)
      (surfaceVarifoldMass W)) atTop ν) :
    TendstoLocallyHausdorff (fun i ↦ (parabolicAreaRescale (p i) (r i)
      (surfaceVarifoldMass W)).support) ν.support := by
  apply hv.tendstoLocallyHausdorff
  intro φ hφ z hs y ht
  have h1 : ∀ᶠ u in 𝓝 x, u ∈ (surfaceVarifoldMass W).support → 1 ≤ θ u := by
    apply Eventually.of_forall
    intro u hu
    obtain ⟨n,hn,he⟩ := (hθ u hu).1
    rw [he]
    exact_mod_cast hn
  have h := hW.lower_bound_at_moving_centers hθ (hp.comp hφ) (r := r ∘ φ)
    (fun i ↦ hr _) (hz.comp hφ) (hv.comp hφ) h1 ht hs
  rw [Metric.nhds_basis_ball.mem_measureSupport]
  intro R hR
  by_contra! hn
  have he : ν (Metric.ball y R) = 0 := nonpos_iff_eq_zero.mp hn
  have hl := h R hR
  rw [measureReal_def,he,ENNReal.toReal_zero,zero_div] at hl
  exact zero_lt_one.not_ge hl

/-- The complete limiting support inherits the lower density bound
about every center, even at points of intersection. -/
public theorem IsWeakStaticSurfaceShrinker.lower_bound_on_spatial_limit
    (hW : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hp : Tendsto p atTop (𝓝 x)) (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    (hv : VagueMeasureTendsto (fun i ↦ parabolicAreaRescale (p i) (r i)
      (surfaceVarifoldMass W)) atTop ν)
    {d : ℝ} (hd : ∀ᶠ u in 𝓝 x, u ∈ (surfaceVarifoldMass W).support → d ≤ θ u) :
    ∀ y ∈ ν.support, ∀ R : ℝ, 0 < R →
      d ≤ ν.real (Metric.ball y R)/(Real.pi*R^2) := by
  intro y hy
  obtain ⟨s,_,hs,h0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose φ hφ z hz' hsup using fun j ↦
    (eventually_ge_atTop j |>.and (hv.eventually_support_meets_ball hy (hs j))).exists
  have hφ' : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have ht : Tendsto z atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.mpr (tendsto_const_nhds.squeeze h0
      (fun _ ↦ dist_nonneg) (fun j ↦ (Metric.mem_ball.mp (hz' j)).le))
  exact hW.lower_bound_at_moving_centers hθ (hp.comp hφ') (r := r ∘ φ)
    (fun i ↦ hr _) (hz.comp hφ') (hv.comp hφ') hd ht hsup

end LeanGeometry.Ilmanen1995

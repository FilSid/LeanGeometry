module

public import LeanGeometry.Ilmanen1995.MovingCenterDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Uniform area ratios and disks in moving-center limits -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
  {θ : E → ℝ} {x : E}

/-- Upper density control is uniform jointly in the ambient center and
in the small radius, with no condition on their relative rates. -/
public theorem IsWeakStaticSurfaceShrinker.eventually_ratio_lt
    (h : IsWeakStaticSurfaceShrinker W) {d b : ℝ}
    (hd : Tendsto (fun r : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball x r) /
      (Real.pi*r^2)) (𝓝[>] 0) (𝓝 d)) (hb : d < b) :
    ∀ᶠ z in 𝓝 x ×ˢ 𝓝[>] (0:ℝ), (surfaceVarifoldMass W).real (Metric.ball z.1 z.2) /
      (Real.pi*z.2^2) < b := by
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have ht : Tendsto (fun s : ℝ ↦ Real.exp (((‖x‖+1)/2)*s)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul ((‖x‖+1)/2)).rexp
  obtain ⟨r,hr,hb'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
    ((ht.mul hd).eventually_lt_const (by rwa [one_mul] : 1 * d < b))).exists
  let s (y : E) := r - dist y x
  have hs : Continuous s := continuous_const.sub (continuous_id.dist continuous_const)
  have hsx : s x = r := by simp [s]
  let f (y : E) := Real.exp (((‖y‖+1)/2)*s y) *
    (μ.real (Metric.ball x r)/(Real.pi*(s y)^2))
  have hf : ContinuousAt f x := by
    have hn : Real.pi * (s x)^2 ≠ 0 := by rw [hsx]; exact (mul_pos Real.pi_pos (sq_pos_of_pos hr.1)).ne'
    exact (((continuous_norm.add continuous_const).div_const _ |>.mul hs).rexp.continuousAt).mul
      (continuousAt_const.div (continuousAt_const.mul (hs.continuousAt.pow _)) hn)
  have hfb : f x < b := by unfold f; rw [hsx]; exact hb'
  have ht' : Tendsto (fun z : E × ℝ ↦ s z.1 - z.2) (𝓝 x ×ˢ 𝓝[>] (0:ℝ)) (𝓝 r) := by
    simpa only [hsx, sub_zero,comp_apply] using
      (((hs.continuousAt (x := x)).tendsto.comp tendsto_fst).sub
        (tendsto_snd.mono_right (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)))
  filter_upwards [ht'.eventually (lt_mem_nhds hr.1),
    tendsto_snd.eventually (eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi (0:ℝ)))),
    tendsto_fst.eventually (hs.continuousAt.eventually (isOpen_Ioo.mem_nhds (hsx.symm ▸ hr))),
    tendsto_fst.eventually (hf.eventually (gt_mem_nhds hfb))] with ⟨y,t⟩ hyt ht hy hfy
  have ht' : 0 < t := ht
  have hts : t < s y := sub_pos.mp hyt
  have hsy : s y ∈ Ioo (0:ℝ) 1 := hy
  apply lt_of_le_of_lt ((le_mul_of_one_le_left (div_nonneg measureReal_nonneg (by positivity) :
    0 ≤ μ.real (Metric.ball y t) / (Real.pi*t^2)) (Real.one_le_exp_iff.mpr (by positivity :
      0 ≤ ((‖y‖+1)/2)*t))).trans
      (h.corrected_ratio_mono y ⟨ht',hts.trans hsy.2⟩ hsy hts.le))
  have hsub : Metric.ball y (s y) ⊆ Metric.ball x r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    exact (dist_triangle z y x).trans_lt (lt_sub_iff_add_lt.mp hz)
  refine lt_of_le_of_lt ?_ (show f y < b from hfy)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (measureReal_mono hsub measure_ball_lt_top.ne) (by positivity)) (Real.exp_pos _).le

/-- At a relative density minimum the ratios tend to the density
jointly in the support point and the positive radius. -/
public theorem IsWeakStaticSurfaceShrinker.tendsto_ratio_of_local_min
    (h : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y) :
    Tendsto (fun z : E × ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball z.1 z.2) /
      (Real.pi*z.2^2)) (𝓝[(surfaceVarifoldMass W).support] x ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (θ x)) := by
  let μ := surfaceVarifoldMass W
  let l := 𝓝[μ.support] x ×ˢ 𝓝[>] (0:ℝ)
  have h1 : Tendsto Prod.fst l (𝓝 x) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have h2 : Tendsto Prod.snd l (𝓝 (0:ℝ)) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun z : E × ℝ ↦ Real.exp (((‖z.1‖+1)/2)*z.2)) l (𝓝 1) := by
    simpa using (((h1.norm.add_const 1).div_const 2).mul h2).rexp
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_,fun b hb ↦
    (h1.prodMk tendsto_snd).eventually (h.eventually_ratio_lt (hθ x hx).2.1 hb)⟩
  have ht' := (tendsto_const_nhds (x := θ x)).div ht one_ne_zero
  rw [div_one] at ht'
  filter_upwards [ht'.eventually_const_lt hb,h1.eventually hmin,
    tendsto_fst.eventually (eventually_mem_set.mpr (self_mem_nhdsWithin (s := μ.support))),
    tendsto_snd.eventually (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one))]
    with ⟨y,r⟩ hbr hmy hy hr
  exact hbr.trans_le ((div_le_iff₀' (Real.exp_pos _)).mpr
    ((hmy hy).trans (h.density_le_corrected_ratio (hθ y hy).2.1 hr)))

omit [FiniteDimensional ℝ E] in
private theorem real_ball_rescale_eq (μ : Measure E) (p y : E)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (parabolicAreaRescale p r μ).real (Metric.ball y R) =
      (Real.pi*R^2) * (μ.real (Metric.ball (p + r • y) (r*R)) / (Real.pi*(r*R)^2)) := by
  rw [measureReal_def,parabolicAreaRescale_ball _ _ hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), measureReal_def]
  field_simp

variable {p : ℕ → E} {r : ℕ → ℝ}

/-- Moving the origin of the rescaled measure preserves the limiting disk
mass at a relative minimum, even for centers many radii away from it. -/
public theorem IsWeakStaticSurfaceShrinker.tendsto_ball_of_local_min
    (h : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y)
    (hs : ∀ i, p i ∈ (surfaceVarifoldMass W).support) (hp : Tendsto p atTop (𝓝 x))
    (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0)) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun j ↦ (parabolicAreaRescale (p j) (r j) (surfaceVarifoldMass W)).real
      (Metric.ball 0 R)) atTop (𝓝 ((Real.pi*R^2)*θ x)) := by
  have hp' := tendsto_nhdsWithin_iff.mpr ⟨hp,Eventually.of_forall hs⟩
  have ht : Tendsto (fun i ↦ r i*R) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using hz.mul_const R,Eventually.of_forall fun i ↦ mul_pos (hr i) hR⟩
  apply (((h.tendsto_ratio_of_local_min hθ hx hmin).comp
    (hp'.prodMk ht)).const_mul (Real.pi*R^2)).congr'
  filter_upwards with i
  rw [real_ball_rescale_eq _ _ _ (hr i) hR,smul_zero,add_zero]
  rfl

/-- An upper bound on every ball in every moving-center limit. The
rescaling centers may lie off the support. -/
public theorem IsWeakStaticSurfaceShrinker.ball_le_of_moving_limit
    (h : IsWeakStaticSurfaceShrinker W) {d : ℝ}
    (hd : Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball x s) /
      (Real.pi*s^2)) (𝓝[>] 0) (𝓝 d))
    (hp : Tendsto p atTop (𝓝 x)) (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    {ν : Measure E} [ν.Regular]
    (hv : VagueMeasureTendsto (fun j ↦ parabolicAreaRescale (p j) (r j)
      (surfaceVarifoldMass W)) atTop ν) (y : E) {R : ℝ} (hR : 0 < R) :
    ν (Metric.ball y R) ≤ ENNReal.ofReal ((Real.pi*R^2)*d) := by
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have ht : Tendsto (fun i ↦ r i*R) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using hz.mul_const R,Eventually.of_forall fun i ↦ mul_pos (hr i) hR⟩
  have hq : Tendsto (fun i ↦ p i + r i • y) atTop (𝓝 x) := by
    simpa using hp.add (hz.smul (tendsto_const_nhds (x := y)))
  have hb : Tendsto (fun b ↦ ENNReal.ofReal ((Real.pi*R^2)*b)) (𝓝[>] d)
      (𝓝 (ENNReal.ofReal ((Real.pi*R^2)*d))) :=
    ENNReal.tendsto_ofReal ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _)
  refine ge_of_tendsto hb ?_
  filter_upwards [self_mem_nhdsWithin] with b hdb
  apply measure_open_le_of_vague_tendsto hv Metric.isOpen_ball
  filter_upwards [(hq.prodMk ht).eventually (h.eventually_ratio_lt hd hdb)] with i hi
  let : IsFiniteMeasureOnCompacts (parabolicAreaRescale (p i) (r i) μ) :=
    isFiniteMeasureOnCompacts_parabolicAreaRescale _ (hr i) _
  change parabolicAreaRescale (p i) (r i) μ (Metric.ball y R) ≤ _
  rw [← ofReal_measureReal measure_ball_lt_top.ne,real_ball_rescale_eq _ _ _ (hr i) hR]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hi.le (by positivity))

/-- In a moving-center limit at a relative density minimum, every
support-centered ball has exactly the model area. -/
public theorem IsWeakStaticSurfaceShrinker.ball_eq_of_moving_limit
    (h : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y)
    (hp : Tendsto p atTop (𝓝 x)) (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    {ν : Measure E} [ν.Regular]
    (hv : VagueMeasureTendsto (fun j ↦ parabolicAreaRescale (p j) (r j)
      (surfaceVarifoldMass W)) atTop ν) {y : E} (hy : y ∈ ν.support) {R : ℝ} (hR : 0 < R) :
    ν (Metric.ball y R) = ENNReal.ofReal ((Real.pi*R^2)*θ x) := by
  refine le_antisymm (h.ball_le_of_moving_limit (hθ x hx).2.1 hp hr hz hv y hR) ?_
  have hl := h.lower_bound_on_spatial_limit hθ hp hr hz hv hmin y hy R hR
  have hh := (le_div_iff₀' (by positivity)).mp hl
  exact (ENNReal.ofReal_le_ofReal hh).trans_eq (ofReal_measureReal measure_ball_lt_top.ne)

end LeanGeometry.Ilmanen1995

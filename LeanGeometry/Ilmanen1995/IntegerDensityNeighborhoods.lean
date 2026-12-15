module

public import LeanGeometry.Ilmanen1995.IntegralPlaneEvolution
public import LeanGeometry.Ilmanen1995.LocalHausdorffConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Upper semicontinuity and neighborhoods of constant integer density -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- No exceptional radii are needed for the corrected open-ball ratio. -/
public theorem IsWeakStaticSurfaceShrinker.corrected_ratio_mono
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (h : IsWeakStaticSurfaceShrinker W) (x : E) :
    MonotoneOn (fun r : ℝ ↦ Real.exp (((‖x‖+1)/2)*r) *
      ((surfaceVarifoldMass W).real (Metric.ball x r) / (Real.pi*r^2))) (Ioo 0 1) := by
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let F (r : ℝ) := ENNReal.ofReal (Real.exp (((‖x‖+1)/2)*r) / r^2) * μ (Metric.ball x r)
  have he (r : ℝ) :
      Real.exp (((‖x‖+1)/2)*r) * (μ.real (Metric.ball x r)/(Real.pi*r^2)) =
        (F r).toReal / Real.pi := by
    rw [show F r = _ from rfl,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
      measureReal_def]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  intro r hr s hs hrs
  change Real.exp _ * (μ.real _ / _) ≤ Real.exp _ * (μ.real _ / _)
  rw [he,he]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    (monotoneOn_weakStaticShrinker_ball_area_ratio W h x 1 hr hs hrs)) Real.pi_pos.le

/-- A density lower bound becomes a finite-scale lower mass estimate
at any center, using the static shrinker correction. -/
public theorem IsWeakStaticSurfaceShrinker.density_le_corrected_ratio
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (h : IsWeakStaticSurfaceShrinker W)
    {x : E} {d : ℝ} (hd : Tendsto (fun r : ℝ ↦ (surfaceVarifoldMass W).real
      (Metric.ball x r) / (Real.pi*r^2)) (𝓝[>] 0) (𝓝 d))
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    d ≤ Real.exp (((‖x‖+1)/2)*r) * ((surfaceVarifoldMass W).real
      (Metric.ball x r) / (Real.pi*r^2)) := by
  have ht : Tendsto (fun s : ℝ ↦ Real.exp (((‖x‖+1)/2)*s)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul ((‖x‖+1)/2)).rexp
  simpa only [one_mul] using le_of_tendsto (ht.mul hd)
    (show ∀ᶠ s in 𝓝[>] (0:ℝ), _ from
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT hr.1)).mono fun _ hs ↦
        h.corrected_ratio_mono x ⟨hs.1,hs.2.trans hr.2⟩ hr hs.2.le)

/-- Upper semicontinuity holds for the actual ball density at every
ambient point, including concentration points and off the support. -/
public theorem IsWeakStaticSurfaceShrinker.upperSemicontinuous_density
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (h : IsWeakStaticSurfaceShrinker W)
    {θ : E → ℝ} (hd : ∀ x, Tendsto (fun r : ℝ ↦ (surfaceVarifoldMass W).real
      (Metric.ball x r) / (Real.pi*r^2)) (𝓝[>] 0) (𝓝 (θ x))) :
    UpperSemicontinuous θ := by
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  intro x b hb
  have ht : Tendsto (fun s : ℝ ↦ Real.exp (((‖x‖+1)/2)*s)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul ((‖x‖+1)/2)).rexp
  obtain ⟨r,hr,hb'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
    ((ht.mul (hd x)).eventually_lt_const (by rwa [one_mul] : 1 * θ x < b))).exists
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
  filter_upwards [hs.continuousAt.eventually (isOpen_Ioo.mem_nhds (hsx.symm ▸ hr)),
    hf.eventually (gt_mem_nhds hfb)] with y hy hfy
  apply lt_of_le_of_lt (h.density_le_corrected_ratio (hd y) hy)
  have hsub : Metric.ball y (s y) ⊆ Metric.ball x r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    exact (dist_triangle z y x).trans_lt (lt_sub_iff_add_lt.mp hz)
  refine lt_of_le_of_lt ?_ (show f y < b from hfy)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (measureReal_mono hsub measure_ball_lt_top.ne) (by positivity)) (Real.exp_pos _).le

/-- Integer values prevent any upward jump above the central density at
all sufficiently close support points. -/
public theorem HasIntegralPlaneTangents.eventually_le
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ}
    (h : HasIntegralPlaneTangents W θ) (hu : UpperSemicontinuous θ)
    {x : E} (hx : x ∈ (surfaceVarifoldMass W).support) :
    ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ y ≤ θ x := by
  obtain ⟨n,_,he⟩ := (h x hx).1
  filter_upwards [hu x _ (lt_add_one (θ x))] with y hy
  intro hy'
  obtain ⟨m,_,hm⟩ := (h y hy').1
  rw [hm,he] at hy ⊢
  exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast hy : m < n+1)

/-- Every point of density one lies in a relatively open set of such
points. This statement is independent of whether any given parameter
surface is embedded. -/
public theorem HasIntegralPlaneTangents.eventually_one
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ}
    (h : HasIntegralPlaneTangents W θ) (hu : UpperSemicontinuous θ)
    {x : E} (hx : x ∈ (surfaceVarifoldMass W).support) (he : θ x = 1) :
    ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ y = 1 := by
  filter_upwards [h.eventually_le hu hx] with y hy
  intro hm
  refine le_antisymm ((hy hm).trans_eq he) ?_
  obtain ⟨n,hn,hn'⟩ := (h y hm).1
  rw [hn']
  exact_mod_cast hn

/-- Neighborhoods of constant density form a relatively dense open
subset of the support. This uses only the density, without a prior
decomposition of the support into sheets. -/
public theorem HasIntegralPlaneTangents.exists_locally_constant_density
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ}
    (h : HasIntegralPlaneTangents W θ) (hu : UpperSemicontinuous θ)
    {x : E} (hx : x ∈ (surfaceVarifoldMass W).support) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Metric.ball x r ∩ (surfaceVarifoldMass W).support, ∀ᶠ z in 𝓝 y,
      z ∈ (surfaceVarifoldMass W).support → θ z = θ y := by
  classical
  let A := Metric.ball x r ∩ (surfaceVarifoldMass W).support
  let p (n : ℕ) := ∃ y ∈ A, θ y = n
  have hp : ∃ n, p n := by
    obtain ⟨n,_,hn⟩ := (h x hx).1
    exact ⟨n,x,⟨Metric.mem_ball_self hr,hx⟩,hn⟩
  obtain ⟨y,hy,he⟩ := Nat.find_spec hp
  refine ⟨y,hy,?_⟩
  filter_upwards [h.eventually_le hu hy.2,Metric.isOpen_ball.mem_nhds hy.1] with z hz hz'
  intro hm
  refine le_antisymm (hz hm) ?_
  obtain ⟨m,_,hf⟩ := (h z hm).1
  rw [he,hf]
  exact_mod_cast Nat.find_min' hp (show p m from ⟨z,⟨hz',hm⟩,hf⟩)

end LeanGeometry.Ilmanen1995

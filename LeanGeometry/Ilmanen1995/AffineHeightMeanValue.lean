module

public import LeanGeometry.Ilmanen1995.MovingBallRatios
public import LeanGeometry.Ilmanen1995.SurfaceHeightCutoff
import all LeanGeometry.Ilmanen1995.AffineHeightMonotonicity
import all LeanGeometry.Ilmanen1995.HeightRadialDerivative
import all LeanGeometry.Ilmanen1995.HeightCutoffMass
import all LeanGeometry.Ilmanen1995.SurfaceHeightCutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mean-value estimates from the weak shrinker equation -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]

open SurfaceHeight in
/-- A small-scale affine mean-value inequality from the weak static
shrinker equation. The bound on the function is required only on the
support inside the test disk. Here `d` is area divided by radius squared,
without the factor of π. -/
public theorem IsWeakStaticSurfaceShrinker.affine_mean_value
    (h : IsWeakStaticSurfaceShrinker W)
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v,w⟫_ℝ)
    {y : E} {R A D : ℝ} (hA : 0 ≤ A)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y R → u x ∈ Icc 0 A)
    (hd : ∀ r ∈ Ioc (0:ℝ) R, (surfaceVarifoldMass W).real (Metric.ball y r) ≤ D*r^2)
    (hR : 0 < R) {d : ℝ}
    (hden : Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / s^2)
      (𝓝[>] 0) (𝓝 d)) :
    d/3 * u y ≤ (∫ x, surfaceHeightCutoff y R x * u x ∂surfaceVarifoldMass W)/R^2 +
      (‖y‖+R)/2 * (A + R*‖v‖) * D * R := by
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have ht := tendsto_height hden hu.continuous
  have hz : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := ht.add (hz.const_mul ((‖y‖+R)/2 * (A + R*‖v‖) * D))
  rw [mul_zero,add_zero] at hl
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hh := radial_monotone h hu hdu hA ha hd ⟨hr.1,hr.2.le⟩ ⟨hR,le_rfl⟩ hr.2.le
  simp only [radial_eq hu.continuous hR ha,radial_eq hu.continuous hr.1
    (fun z hz hz' ↦ ha z hz (Metric.ball_subset_ball hr.2.le hz'))] at hh
  exact hh

namespace SurfaceHeight

/-- A disk with density between a central lower value and a common
upper mass bound. The factor 3 comes from the profile integral. -/
private structure Disk (W : Measure (SurfaceVarifoldPoint E)) (c δ H : ℝ)
    (y : E) (R : ℝ) : Prop where
  mem : y ∈ (surfaceVarifoldMass W).support
  radius : 0 < R
  coeff : 0 < c
  slack : δ ∈ Icc (0:ℝ) 1
  drift : ‖y‖ + R ≤ H
  lower : ∃ d : ℝ, 3*c ≤ d ∧
    Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball y s) / s^2)
      (𝓝[>] 0) (𝓝 d)
  upper : ∀ s ∈ Ioc (0:ℝ) R, (surfaceVarifoldMass W).real (Metric.ball y s) ≤ (3+δ)*c*s^2

private noncomputable def average (μ : Measure E) (c : ℝ) (y : E) (R : ℝ) (u : E → ℝ) : ℝ :=
  (∫ x, surfaceHeightCutoff y R x * u x ∂μ) / R^2 / c

variable {c δ H R : ℝ} {y : E}

omit [BorelSpace E] [IsFiniteMeasureOnCompacts W] in
private theorem Disk.subdisk (b : Disk W c δ H y R) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    Disk W c δ H y r :=
  ⟨b.mem,hr,b.coeff,b.slack,(by linarith [b.drift]),b.lower,fun _ hs ↦
    b.upper _ ⟨hs.1,hs.2.trans hrR⟩⟩

private theorem Disk.lower_average (b : Disk W c δ H y R)
    (h : IsWeakStaticSurfaceShrinker W)
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v,w⟫_ℝ)
    {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y R → u x ∈ Icc 0 A) :
    u y ≤ average (surfaceVarifoldMass W) c y R u + 2*H*(A+R*‖v‖)*R := by
  obtain ⟨d,hd,hd'⟩ := b.lower
  have hy := (ha y b.mem (Metric.mem_ball_self b.radius)).1
  have hc := b.coeff
  have hR := b.radius
  have hH := (add_nonneg (norm_nonneg _) hR.le).trans b.drift
  have hm := h.affine_mean_value hu hdu hA ha b.upper hR hd'
  have hh := (mul_le_mul_of_nonneg_right (by linarith : c ≤ d/3) hy).trans hm
  have hb : (‖y‖+R)/2 * (A+R*‖v‖) * ((3+δ)*c) * R ≤
      c * (2*H*(A+R*‖v‖)*R) := by
    have h0 := b.slack.1
    calc
      _ ≤ H/2 * (A+R*‖v‖) * ((3+1)*c) * R := by
        have h1 := b.drift
        have h2 := b.slack.2
        gcongr
      _ = _ := by ring
  unfold average
  rw [← sub_le_iff_le_add,le_div_iff₀' hc]
  linarith only [hb,hh]

private theorem Disk.sub_average_le (b : Disk W c δ H y R)
    (h : IsWeakStaticSurfaceShrinker W)
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v,w⟫_ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y R → |u x| ≤ B) :
    u y - average (surfaceVarifoldMass W) c y R u ≤ δ*B + 2*H*(2*B+R*‖v‖)*R := by
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let f := surfaceHeightCutoff y R
  let g (z : E) := B + u z
  have hg : ContDiff ℝ 1 g := contDiff_const.add hu
  have hd (z w : E) : fderiv ℝ g z w = ⟪v,w⟫_ℝ := by
    unfold g
    rw [fderiv_const_add,hdu]
  have hbound (z : E) (hz : z ∈ μ.support) (hz' : z ∈ Metric.ball y R) : g z ∈ Icc 0 (2*B) := by
    obtain ⟨h1,h2⟩ := abs_le.mp (ha z hz hz')
    unfold g
    constructor <;> linarith
  have hh := b.lower_average h hg hd (by positivity : 0 ≤ 2*B) hbound
  have hi := cutoff_integ μ y b.radius
  have hj := cutoff_integ_mul μ hu.continuous y b.radius
  have he : average μ c y R g = (∫ z, f z ∂μ)/R^2/c * B + average μ c y R u := by
    unfold average g f
    simp_rw [mul_add]
    rw [integral_add (hi.mul_const _) hj,integral_mul_const]
    ring
  have hh' : (∫ z, f z ∂μ)/R^2/c ≤ 1 + δ := by
    rw [div_le_iff₀ b.coeff,div_le_iff₀ (sq_pos_of_pos b.radius)]
    apply (cutoff_mass_le b.radius b.upper).trans
    linarith only [mul_nonneg (mul_nonneg b.slack.1 b.coeff.le) (sq_nonneg R)]
  change B + u y ≤ average μ c y R g + _ at hh
  rw [he] at hh
  change u y - average μ c y R u ≤ _
  linarith only [hh,mul_le_mul_of_nonneg_right hh' hB]

private theorem Disk.abs_sub_average_le (b : Disk W c δ H y R)
    (h : IsWeakStaticSurfaceShrinker W)
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v,w⟫_ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y R → |u x| ≤ B) :
    |u y - average (surfaceVarifoldMass W) c y R u| ≤ δ*B + 2*H*(2*B+R*‖v‖)*R := by
  apply abs_sub_le_iff.mpr
  refine ⟨b.sub_average_le h hu hdu hB ha,?_⟩
  have hd (z w : E) : fderiv ℝ (fun x ↦ -u x) z w = ⟪-v,w⟫_ℝ := by
    rw [fderiv_fun_neg,neg_apply,hdu,inner_neg_left]
  have hh := b.sub_average_le h hu.neg hd hB (fun x hx hy ↦ by simpa using ha x hx hy)
  simp only [average,mul_neg,integral_neg,neg_div,norm_neg] at hh
  unfold average
  linarith only [hh]

end SurfaceHeight

end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.Ilmanen1995.AffineHeightMeanValue
import all LeanGeometry.Ilmanen1995.AffineHeightMeanValue
import all LeanGeometry.Ilmanen1995.HeightAverageTaylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Decay of the height in an almost normal direction -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

namespace SurfaceHeight

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
variable {c δ H r : ℝ} {y : E}

private theorem Disk.affine_remainder (b : Disk W c δ H y r)
    (h : IsWeakStaticSurfaceShrinker W)
    {u : E → ℝ} {v : E} (hu : ContDiff ℝ 1 u)
    (hdu : ∀ z w, fderiv ℝ u z w = ⟪v,w⟫_ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r → |u x| ≤ B)
    {z : E} (bz : Disk W c δ H z (r/2)) (hz : ‖z-y‖ ≤ r/2) :
    |u z - u y - ⟪tilt (surfaceVarifoldMass W) c y (r/2) u,z-y⟫_ℝ| ≤
      2*δ*B + 4*H*(2*B+(r/2)*‖v‖)*(r/2) + 432*B*(‖z-y‖/(r/2))^2 := by
  have hr := b.radius
  have h1 := (b.subdisk (half_pos hr) (half_le_self hr.le)).abs_sub_average_le h hu hdu hB
    (fun x hx hx' ↦ ha _ hx (Metric.ball_subset_ball (half_le_self hr.le) hx'))
  have h2 := bz.abs_sub_average_le h hu hdu hB (fun x hx hx' ↦ ha _ hx (by
    rw [Metric.mem_ball,dist_eq_norm] at hx' ⊢
    linarith [norm_sub_le_norm_sub_add_norm_sub x z y]))
  have b' : Disk W c δ H y (2*(r/2)) := by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  have ht := b'.average_remainder hu.continuous hB
    (fun _ hx hx' ↦ ha _ hx (by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at hx')) hz
  rcases abs_le.mp h1 with ⟨h1l,h1u⟩
  rcases abs_le.mp h2 with ⟨h2l,h2u⟩
  rcases abs_le.mp ht with ⟨htl,htu⟩
  apply abs_le.mpr
  constructor <;> linarith only [h1l,h1u,h2l,h2u,htl,htu]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem contraction
    {s b : ℝ} (hs : 0 < s) (hs' : s ≤ 1/8192)
    (hδ : δ ≤ s^3/32) (hb : 0 < b) (hb' : b ≤ 1) (hdr : H*r ≤ s^3*b/32)
    {z v : E} (hz : ‖z-y‖ ≤ s^2*r) (hv : ‖v‖ ≤ 2) (hr : 0 < r) (hH : 0 ≤ H) :
    2*δ*(b*r) + 4*H*(2*(b*r)+(r/2)*‖v‖)*(r/2) + 432*(b*r)*(‖z-y‖/(r/2))^2 ≤
      (s*b)*(s^2*r) := by
  have h1 : 2*δ*(b*r) ≤ 2*(s^3/32)*(b*r) := by gcongr
  have h2 : 4*H*(2*(b*r)+(r/2)*‖v‖)*(r/2) ≤ 6*r*(s^3*b/32) := by
    calc
      _ ≤ 4*H*(2*(1*r)+(r/2)*2)*(r/2) := by gcongr
      _ = 6*r*(H*r) := by ring
      _ ≤ _ := by gcongr
  have hz' : ‖z-y‖/(r/2) ≤ 2*s^2 := (div_le_iff₀ (half_pos hr)).mpr
    (hz.trans_eq (by ring))
  have h3 : 432*(b*r)*(‖z-y‖/(r/2))^2 ≤ 1728*(b*r)*s^3*(1/8192) := by
    calc
      _ ≤ 432*(b*r)*(2*s^2)^2 := by gcongr
      _ = 1728*(b*r)*s^3*s := by ring
      _ ≤ _ := by gcongr
  linarith only [h1,h2,h3,mul_pos (pow_pos hs 3) (mul_pos hb hr)]

private theorem small_scale {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/8192) :
    s^2 ≤ 1/2 :=
  (sq_le_sq₀ hs.le (by norm_num)).mpr hs' |>.trans (by norm_num)

private theorem improve
    (h : IsWeakStaticSurfaceShrinker W)
    (h0 : Disk W c δ H y r)
    (hw : ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ Metric.ball y r → Disk W c δ H z r)
    {s b : ℝ} (hs : 0 < s) (hs' : s ≤ 1/8192)
    (hδ : δ ≤ s^3/32) (hb : 0 < b) (hb' : b ≤ 1) (hdr : H*r ≤ s^3*b/32)
    {v : E} (hv : ‖v‖ ≤ 2)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r →
      |⟪v,x-y⟫_ℝ| ≤ b*r) :
    ∃ w : E, ‖v-w‖ ≤ 32*b ∧ ∀ x ∈ (surfaceVarifoldMass W).support,
      x ∈ Metric.ball y (s^2*r) → |⟪w,x-y⟫_ℝ| ≤ (s*b)*(s^2*r) := by
  let u (x : E) := ⟪v,x-y⟫_ℝ
  have hu : ContDiff ℝ 1 u := (innerSL ℝ v).contDiff.comp (contDiff_id.sub contDiff_const)
  have hdu (z w : E) : fderiv ℝ u z w = ⟪v,w⟫_ℝ := by
    have hh := (innerSL ℝ v).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
    rw [show fderiv ℝ u z = _ from hh.fderiv]
    rfl
  have hr := h0.radius
  have hH := (add_nonneg (norm_nonneg _) hr.le).trans h0.drift
  let a := tilt (surfaceVarifoldMass W) c y (r/2) u
  refine ⟨v-a,?_,?_⟩
  · rw [sub_sub_cancel]
    have h' := h0.subdisk (half_pos hr) (half_le_self hr.le)
    apply (h'.norm_tilt_le (u := u) (mul_nonneg hb.le hr.le) (fun x hx hx' ↦
      ha x hx (Metric.ball_subset_ball (half_le_self hr.le) hx'))).trans
    exact le_of_eq (by field_simp; ring)
  intro z hz hz'
  rw [Metric.mem_ball,dist_eq_norm] at hz'
  have hz2 : ‖z-y‖ ≤ r/2 :=
    hz'.le.trans ((mul_le_mul_of_nonneg_right (small_scale hs hs') hr.le).trans_eq (by ring))
  have hzr := hw z hz (by rw [Metric.mem_ball,dist_eq_norm]; exact hz2.trans_lt (half_lt_self hr))
  have lt := h0.affine_remainder h hu hdu (mul_nonneg hb.le hr.le) ha
    (hzr.subdisk (half_pos hr) (half_le_self hr.le)) hz2
  rw [inner_sub_left]
  simpa only [u,sub_self,inner_zero_right,sub_zero] using
    lt.trans (contraction hs hs' hδ hb hb' hdr hz'.le hv hr hH)

end SurfaceHeight

end LeanGeometry.Ilmanen1995

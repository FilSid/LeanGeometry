module

import LeanGeometry.Ilmanen1995.FrameGraphNormalCurvature
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenFrameGraphNormalCurvature

open LeanGeometry.Ilmanen1995
open Function MeasureTheory Set
open scoped InnerProductSpace
local notation "P" => ℝ × ℝ
local notation "e₁" => ((1, 0) : P)

assert_no_sorry chartMaxNormalCurvature
assert_no_sorry chartMaxNormalCurvature_spec
assert_no_sorry chartMaxNormalCurvature_nonneg
assert_no_sorry norm_chartNormalHessian_self_le
assert_no_sorry chartMaxNormalCurvature_comp
assert_no_sorry injective_fderiv_frameGraphParam
assert_no_sorry norm_fderiv_fderiv_le_four_mul_chartMaxNormalCurvature
assert_no_sorry chartMaxNormalCurvature_horizontal
assert_no_sorry exists_frameGraphParam_first_eq_chartMaxNormalCurvature
assert_no_sorry isClassicalShrinkerGraphOn_and_curvature_of_frame_change
assert_no_sorry norm_fderiv_fderiv_le_eight_mul_of_curvature_doubling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OrthonormalBasis (Fin 3) ℝ E)

/-- Take the actual quantitative patch, discard its patch-specific Hessian constant,
and bound the original Hessian by curvature in a principal frame on the same surface.
The shrinker equation holds on the transformed open domain. -/
private theorem quantitativePatchPrincipalFrameClient [MeasurableSpace E]
    {Z : Measure (SurfaceVarifoldPoint E)} {p : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpatch : HasUnitSmoothShrinkerGraphAt Z (Metric.ball p r₀) p)
    (hTan : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass Z).support p Q →
        ∀ v : E, ⟪Q.val v, e 2⟫_ℝ = 0) :
    ∃ (ρ : ℝ) (u : P → ℝ) (b : OrthonormalBasis (Fin 3) ℝ E) (A : P →L[ℝ] P)
        (z : P) (g : P → ℝ),
      let Ω := Metric.ball (frameCoord e p) ρ
      0 < ρ ∧ Bijective A ∧ z ∈ A ⁻¹' Ω ∧ frameGraphParam b g z = p ∧
      frameGraphParam b g = frameGraphParam e u ∘ A ∧
      IsClassicalShrinkerGraphOn g (A ⁻¹' Ω) ∧ fderiv ℝ g z = 0 ∧
      fderiv ℝ (fderiv ℝ g) z e₁ e₁ = chartMaxNormalCurvature (frameGraphParam b g) z ∧
      ∀ w ∈ A ⁻¹' Ω, ‖fderiv ℝ (fderiv ℝ u) (A w)‖ ≤
        4 * chartMaxNormalCurvature (frameGraphParam b g) w := by
  obtain ⟨ρ, _, u, hρ, _, _, _, hp, hz, hclass, hs, _⟩ :=
    quantitativeGraph_of_unitSmoothShrinkerGraphAt hr₀ e hpatch hTan
  have hu := hclass.1.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
  obtain ⟨b, A, z, g, hA, hAz, _, heq, _, hg, h11, hk⟩ :=
    exists_frameGraphParam_first_eq_chartMaxNormalCurvature e hu hz
  obtain ⟨hclass', hcurv⟩ := isClassicalShrinkerGraphOn_and_curvature_of_frame_change e
    Metric.isOpen_ball hclass hA heq
  refine ⟨ρ, u, b, A, z, g, hρ, hA, ?_, ?_, heq, hclass', hg, h11.trans hk.symm, ?_⟩
  · rw [mem_preimage, hAz]
    exact Metric.mem_ball_self hρ
  · rw [heq, comp_apply, hAz, hp]
  · intro w hw
    rw [hcurv w hw]
    exact norm_fderiv_fderiv_le_four_mul_chartMaxNormalCurvature e
      (hclass.1.contDiffAt (Metric.isOpen_ball.mem_nhds hw)) (hs (A w) hw)

/-- On a ball with the slope and curvature hypotheses, supply the Hessian premise
of the quantitative estimates with `C_hess = 8 * k(z)` and `r₀ = 1`. -/
private theorem curvatureDoublingHeightClient {g : P → ℝ} {z : P} {R : ℝ}
    (hclass : IsClassicalShrinkerGraphOn g (Metric.ball z R)) (hz : fderiv ℝ g z = 0)
    (hs : ∀ y ∈ Metric.ball z R, ‖fderiv ℝ g y‖ ≤ quantitativeCGrad)
    (hk : ∀ y ∈ Metric.ball z R, chartMaxNormalCurvature (frameGraphParam e g) y ≤
      2 * chartMaxNormalCurvature (frameGraphParam e g) z)
    (hp : 0 < chartMaxNormalCurvature (frameGraphParam e g) z)
    (hR : R ≤ quantitativeSigmaOfHess (8 * chartMaxNormalCurvature (frameGraphParam e g) z)) :
    ∀ y ∈ Metric.ball z R,
      ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ 8 * chartMaxNormalCurvature (frameGraphParam e g) z ∧
      |g y - g z| ≤ 4 * chartMaxNormalCurvature (frameGraphParam e g) z * ‖y - z‖ ^ 2 := by
  have hh := norm_fderiv_fderiv_le_eight_mul_of_curvature_doubling e Metric.isOpen_ball
    hclass.1 hs hk
  have hb := quantitativeGraph_gradient_and_height_bounds (r₀ := 1) zero_lt_one
    (mul_pos (by norm_num : (0 : ℝ) < 8) hp) (by simpa only [mul_one] using hR) hclass.1 hz
    (by simpa only [div_one] using hh)
  intro y hy
  refine ⟨hh y hy, (hb y hy).2.2.2.trans_eq ?_⟩
  ring

assert_no_sorry quantitativePatchPrincipalFrameClient
assert_no_sorry curvatureDoublingHeightClient
end LeanGeometryTests.IlmanenFrameGraphNormalCurvature

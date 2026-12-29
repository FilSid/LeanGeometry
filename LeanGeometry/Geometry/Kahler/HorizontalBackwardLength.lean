module

public import LeanGeometry.Geometry.Kahler.GradientLength
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-! # Length of a radial gradient trajectory

When the squared gradient equals twice the potential, the potential grows
at rate two and the speed at rate one. Exponential time thus controls the
whole distance between two points of the trajectory, including for times
going to negative infinity.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {γ : ℝ → X} {U : Set ℝ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem potential_deriv (hw : IsPositiveForm w) (p : FunR)
    (hγ : hw.IsGradientCurveOn p γ U) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s ↦ p (γ s)) (hw.gradientSq p (γ t)) t := by
  let e := achart V (γ t)
  have hx : γ t ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have h := ((smooth_in_chart p e hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t ((hγ t ht).2 e hx)
  rw [← hw.chartGradient_pairing p e hz, ← hw.gradientSq_apply p e hz, e.val.left_inv hx] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [(hγ t ht).1.eventually (e.val.open_source.eventually_mem hx)] with s hs
  exact congrArg p (e.val.left_inv hs).symm

/-- The potential is homogeneous of degree two along its own gradient. -/
theorem IsPositiveForm.potential_eq_exp_mul_of_gradientSq (hw : IsPositiveForm w) (p : FunR)
    (hp : ∀ x, hw.gradientSq p x = 2 * p x)
    (hU : IsOpen U) (hI : OrdConnected U) (h₀ : 0 ∈ U)
    (hγ : hw.IsGradientCurveOn p γ U) {t : ℝ} (ht : t ∈ U) :
    p (γ t) = Real.exp (2 * t) * p (γ 0) := by
  have hd (s : ℝ) (hs : s ∈ U) :
      HasDerivAt (fun u ↦ Real.exp (-(2 * u)) * p (γ u)) 0 s := by
    convert (((hasDerivAt_id' s).const_mul 2).neg.exp).mul (potential_deriv hw p hγ hs) using 1
    rw [hp]
    ring
  have he := hU.is_const_of_deriv_eq_zero hI.convex.isPreconnected
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hd s hs).deriv) ht h₀
  rw [mul_zero, neg_zero, Real.exp_zero, one_mul, Real.exp_neg] at he
  exact (inv_mul_eq_iff_eq_mul₀ (Real.exp_pos _).ne').mp he

/-- Distances are bounded by the speed at time zero times the difference
of exponential times. -/
theorem IsPositiveForm.edist_le_exp_sub_of_gradientSq [T3Space X]
    (hw : IsPositiveForm w) (p : FunR)
    (g : ContMDiffRiemannianMetric J ∞ E (TangentSpace J : X → Type _))
    (hg : g.inner = realMetricAt w) (hp : ∀ x, hw.gradientSq p x = 2 * p x)
    (hU : IsOpen U) (hI : OrdConnected U) (h₀ : 0 ∈ U)
    (hγ : hw.IsGradientCurveOn p γ U) {s t : ℝ} (hs : s ∈ U) (ht : t ∈ U) (hst : s ≤ t) :
    letI : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : EMetricSpace X := EMetricSpace.ofRiemannianMetric J X
    edist (γ s) (γ t) ≤ ENNReal.ofReal ((Real.exp t - Real.exp s) * √(2 * p (γ 0))) := by
  let : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
  have hi := hI.out hs ht
  have hC : ContMDiffOn 𝓘(ℝ) J 1 γ (Icc s t) := by
    intro r hr
    exact (hw.contMDiffAt_of_gradient_trajectory p (hγ r (hi hr)).1
      ((hU.eventually_mem (hi hr)).mono fun u hu ↦ (hγ u hu).2)).contMDiffWithinAt
  refine (riemannianEDist_le_pathELength hC rfl rfl hst).trans ?_
  let k := √(2 * p (γ 0))
  have he : Real.exp t - Real.exp s = ∫ x in Icc s t, Real.exp x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst, integral_exp]
  have hi' : IntegrableOn (fun r ↦ Real.exp r * k) (Icc s t) :=
    (Real.continuous_exp.mul continuous_const).continuousOn.integrableOn_Icc
  have hn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Icc s t)] fun r ↦ Real.exp r * k :=
    Eventually.of_forall fun r ↦ mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  rw [pathELength_eq_lintegral_mfderiv_Icc, he, ← integral_mul_const,
    ofReal_integral_eq_lintegral_ofReal hi' hn]
  refine setLIntegral_mono' measurableSet_Icc fun r hr ↦ ?_
  obtain ⟨hc,hd⟩ := hγ r (hi hr)
  rw [hw.eNorm_mfderiv_of_gradient_trajectory g hg p hc hd, hp,
    hw.potential_eq_exp_mul_of_gradientSq p hp hU hI h₀ hγ (hi hr),
    show 2 * (Real.exp (2 * r) * p (γ 0)) = (Real.exp r)^2 * (2 * p (γ 0)) by
      rw [two_mul r, Real.exp_add]; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

end LeanGeometry.Kahler

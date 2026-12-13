module

public import LeanGeometry.Ilmanen1995.WeakShrinkerRadialMonotonicity
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Finite area density of the spatial mass of a weak static shrinker -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The spatial mass of a weak static surface shrinker has a finite
nonnegative two-dimensional density at every center, defined using the
open ball and the flat disk area `π r²`. -/
public theorem exists_finite_weakStaticShrinker_areaDensity
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) (y : E) :
    ∃ θ : ℝ, 0 ≤ θ ∧ Tendsto
      (fun r : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball y r) / (Real.pi * r^2))
      (𝓝[>] (0 : ℝ)) (𝓝 θ) := by
  let μ := surfaceVarifoldMass W
  let k := (‖y‖ + (1 : ℝ))/2
  let F (r : ℝ) := ENNReal.ofReal (Real.exp (k*r) / r^2) * μ (Metric.ball y r)
  let f (r : ℝ) := (F r).toReal
  let ℓ := sInf (f '' Ioo (0 : ℝ) 1)
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  have hFin (r : ℝ) : F r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top (isCompact_closedBall y r).measure_lt_top.ne
        (measure_mono Metric.ball_subset_closedBall))
  have hMonoF : MonotoneOn F (Ioo 0 1) :=
    monotoneOn_weakStaticShrinker_ball_area_ratio W hW y 1
  have hMono : MonotoneOn f (Ioo 0 1) :=
    fun r hr s hs hrs ↦ ENNReal.toReal_mono (hFin s) (hMonoF hr hs hrs)
  have hNonempty : (Ioo (0 : ℝ) 1).Nonempty := nonempty_Ioo.mpr zero_lt_one
  have hLower : ∀ z ∈ f '' Ioo (0 : ℝ) 1, 0 ≤ z := by
    rintro _ ⟨r, _, rfl⟩
    exact ENNReal.toReal_nonneg
  have hℓ₀ : 0 ≤ ℓ := le_csInf (hNonempty.image _) hLower
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 ℓ) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_right hNonempty hMono ⟨0, hLower⟩
  have hDenC : Continuous (fun r : ℝ ↦ Real.pi * Real.exp (k*r)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hDen : Tendsto (fun r : ℝ ↦ Real.pi * Real.exp (k*r)) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
    have h : Tendsto (fun r : ℝ ↦ Real.pi * Real.exp (k*r)) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.pi * Real.exp (k * 0))) := hDenC.continuousAt.continuousWithinAt
    simpa only [mul_zero, Real.exp_zero, mul_one] using h
  refine ⟨ℓ / Real.pi, div_nonneg hℓ₀ Real.pi_pos.le, ?_⟩
  apply (hlim.div hDen Real.pi_ne_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr₀ : 0 < r := hr
  change (F r).toReal / (Real.pi * Real.exp (k*r)) = μ.real (Metric.ball y r) / (Real.pi * r^2)
  rw [show (F r).toReal = (Real.exp (k*r) / r^2) * μ.real (Metric.ball y r) by
    unfold F
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.exp (k*r) / r^2)]
    rfl]
  field_simp [hr₀.ne', Real.pi_ne_zero, (Real.exp_pos _).ne']

end LeanGeometry.Ilmanen1995

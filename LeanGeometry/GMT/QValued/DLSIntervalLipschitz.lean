module

public import LeanGeometry.GMT.QValued.DLSIntervalSobolev
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # From a Lipschitz interval representative to weak distance probes

In the setting of DLS Definition 0.5 and Proposition 1.2, the Lipschitz
constant of a path bounds every scalar distance derivative. The proof
uses only the path on the closed interval.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

/-- For a real absolutely continuous function, the classical derivative
is a distributional derivative on the open interval. -/
theorem hasWeakIntervalDeriv_of_absolutelyContinuousOnInterval {a b : ℝ} {u : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) : HasWeakIntervalDeriv u (deriv u) a b := by
  intro φ hφ hs ht
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hφ (by simp)
  have h := hu.integral_mul_deriv_eq_deriv_mul hC.lipschitzOnWith.absolutelyContinuousOnInterval
  have ha : φ a = 0 := image_eq_zero_of_notMem_tsupport fun hx => lt_irrefl _ (ht hx).1
  have hb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun hx => lt_irrefl _ (ht hx).2
  simpa only [ha, hb, mul_zero, sub_self, zero_sub] using h

variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ} {a b K : ℝ}

/-- A common constant majorizes all weak scalar derivatives for every
exponent, including 1 and ∞. No extension outside the interval is needed. -/
theorem interval_bound_of_dist_le_lp (p : ℝ≥0∞) (hab : a < b) (hK : 0 ≤ K)
    (f : ℝ → Sym E Q)
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, matchingDist (f x) (f y) ≤ K * |x - y|) :
    IsIntervalSobolevBound a b p f (fun _ => K) := by
  refine ⟨memLp_const _, .of_forall (fun _ => hK), fun T => ?_⟩
  let u (x : ℝ) := matchingDist (f x) T
  have hu : LipschitzOnWith (⟨K, hK⟩ : ℝ≥0) u (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq x y]
    exact (dist_dist_dist_le_left (f x) (f y) T).trans (hf x hx y hy)
  have hac : AbsolutelyContinuousOnInterval u a b := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨K, hK⟩)
    rwa [uIcc_of_le hab.le]
  have hd : ∀ᵐ x ∂volume.restrict (Icc a b), ‖deriv u x‖ ≤ K := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) hu
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hu.continuousOn.norm
  refine ⟨MemLp.of_bound (hu.continuousOn.aestronglyMeasurable measurableSet_Icc) C ?_,
    deriv u, MemLp.of_bound (measurable_deriv u).aestronglyMeasurable K hd,
    hasWeakIntervalDeriv_of_absolutelyContinuousOnInterval hac, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hC (mem_image_of_mem _ hx)
  · simpa only [Real.norm_eq_abs] using hd

/-- The Dirichlet exponent of the interval Lipschitz bound. -/
theorem interval_bound_of_dist_le (hab : a < b) (hK : 0 ≤ K) (f : ℝ → Sym E Q)
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, matchingDist (f x) (f y) ≤ K * |x - y|) :
    IsIntervalSobolevBound a b 2 f (fun _ => K) :=
  interval_bound_of_dist_le_lp 2 hab hK f hf

end LeanGeometry.QValued

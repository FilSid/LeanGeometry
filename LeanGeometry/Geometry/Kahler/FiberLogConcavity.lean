module

public import LeanGeometry.Geometry.Kahler.FiberVariation
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Concavity of log fiber mass from the weighted variance

Differentiate the moment centered at the mean at a fixed time. Its value
vanishes at that time, so the correction from differentiating the
normalizing mass disappears. This only needs one scalar variance bound
on each transported fiber.
-/

public section
namespace LeanGeometry.Kahler

open Set MeasureTheory Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- If the derivative of the scalar has integral at least twice its
variance times mass, the transported mass is log-concave. The scalar
may absorb a constant shift, for example the vertical dimension times
the shrinker scale. -/
theorem concaveOn_log_fiber_mass (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
    (ρ S R : ℝ → X → ℝ) (hρ : Continuous (Function.uncurry ρ))
    (hS : Continuous (Function.uncurry S)) (hR : Continuous (Function.uncurry R))
    (hp : ∀ t x, 0 < ρ t x)
    (hd : ∀ t x, HasDerivAt (fun s ↦ ρ s x) (-2 * S t x * ρ t x) t)
    (hs : ∀ t x, HasDerivAt (fun s ↦ S s x) (R t x) t)
    (hv : ∀ t > 0, let m := (∫ x, S t x * ρ t x ∂μ) / (∫ x, ρ t x ∂μ)
      2 * (∫ x, (S t x - m) ^ 2 * ρ t x ∂μ) ≤ ∫ x, R t x * ρ t x ∂μ) :
    ConcaveOn ℝ (Ici 0) (fun t ↦ Real.log (∫ x, ρ t x ∂μ)) := by
  let Z (s : ℝ) := ∫ x, ρ s x ∂μ
  let N (s : ℝ) := ∫ x, S s x * ρ s x ∂μ
  let m (s : ℝ) := N s / Z s
  let D (s : ℝ) := (∫ x, R s x * ρ s x ∂μ) - 2 * (∫ x, (S s x - m s) ^ 2 * ρ s x ∂μ)
  have hi (t : ℝ) : Integrable (ρ t) μ :=
    (show Continuous (ρ t) from hρ.comp (continuous_const.prodMk continuous_id)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz (t : ℝ) : 0 < Z t := by
    rw [show Z t = ∫ x, ρ t x ∂μ from rfl,
      integral_pos_iff_support_of_nonneg (fun x ↦ (hp t x).le) (hi t)]
    have he : Function.support (ρ t) = univ := Set.eq_univ_of_forall fun x ↦ (hp t x).ne'
    rw [he]
    exact Measure.measure_univ_pos.mpr (NeZero.ne μ)
  have hZ (t : ℝ) : HasDerivAt Z (-2 * N t) t :=
    (hasDerivAt_fiber_moments μ ρ S R hρ hS hR hd hs t (m t)).1
  have hlog (t : ℝ) : HasDerivAt (fun s ↦ Real.log (Z s)) (-2 * m t) t := by
    simpa only [m,mul_div_assoc] using (hZ t).log (hz t).ne'
  have hm (t : ℝ) : HasDerivAt m (D t / Z t) t := by
    let C (s : ℝ) := ∫ x, (S s x - m t) * ρ s x ∂μ
    have he (s : ℝ) : C s = N s - m t * Z s := by
      have hρs : Continuous (ρ s) := hρ.comp (continuous_const.prodMk continuous_id)
      have hSs : Continuous (S s) := hS.comp (continuous_const.prodMk continuous_id)
      have hN : Integrable (fun x ↦ S s x * ρ s x) μ :=
        (hSs.mul hρs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp only [C,N,Z,sub_mul,integral_sub hN ((hi s).const_mul _),integral_const_mul]
    have hzero : C t = 0 := by rw [he,show m t = N t / Z t from rfl,div_mul_cancel₀ _ (hz t).ne',sub_self]
    have hC : HasDerivAt C (D t) t := by
      have h := (hasDerivAt_fiber_moments μ ρ S R hρ hS hR hd hs t (m t)).2
      change HasDerivAt C (D t - 2 * m t * C t) t at h
      rwa [hzero,mul_zero,sub_zero] at h
    have heq : m = fun s ↦ C s / Z s + m t := by
      funext s
      rw [he,sub_div,mul_div_cancel_right₀ _ (hz s).ne',sub_add_cancel]
    have h := ((hC.div (hZ t) (hz t).ne').add_const (m t))
    rw [hzero,zero_mul,sub_zero, sq, mul_div_mul_right _ _ (hz t).ne'] at h
    exact heq.symm ▸ h
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := fun t ↦ -2 * m t) (f'' := fun t ↦ -2 * (D t / Z t))
    (fun t _ ↦ (hlog t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hlog t).hasDerivWithinAt)
    (fun t _ ↦ ((hm t).const_mul (-2)).hasDerivWithinAt) ?_
  intro t ht
  rw [interior_Ici] at ht
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr (hv t ht)) (hz t).le)

end LeanGeometry.Kahler

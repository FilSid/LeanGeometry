module

public import LeanGeometry.Ilmanen1995.LocalGaussianChart
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gaussian dissipation along material particles

The unnormalized Gaussian absorbs the velocity cross term using the Gram
density derivative alone. No spatial integration by parts is needed.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Huisken1990 MeasureTheory Set
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem particle_gaussian_velocity_bound (x v : E) {τ : ℝ} (hτ : 0 < τ) :
    0 - ⟪x,v⟫_ℝ / (2 * τ) - ‖x‖ ^ 2 / (4 * τ ^ 2) - ‖v‖ ^ 2 ≤ -(‖v‖ ^ 2 / 2) := by
  have h := sq_nonneg ‖x + τ • v‖
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hτ, mul_pow] at h
  field_simp
  nlinarith only [h, sq_nonneg (τ * ‖v‖)]

/-- For one material particle, the decay of the unnormalized Gaussian times
its area density controls half its weighted kinetic energy. -/
public theorem particle_gaussian_dissipation {a b T : ℝ} (hab : a ≤ b) (hb : b < T)
    {X V : ℝ → E} {J : ℝ → ℝ} (hX : ∀ t ∈ Icc a b, HasDerivAt X (V t) t)
    (hJ : ∀ t ∈ Icc a b, HasDerivAt J (-(‖V t‖ ^ 2) * J t) t)
    (hJ₀ : ∀ t ∈ Icc a b, 0 ≤ J t) (hV : ContinuousOn V (Icc a b)) :
    let Q (u : ℝ) := backwardGaussian 0 T (X u) u * J u
    IntegrableOn (fun u ↦ Q u * ‖V u‖ ^ 2 / 2) (Ioc a b) ∧
      Q b + (∫ u in Ioc a b, Q u * ‖V u‖ ^ 2 / 2) ≤ Q a := by
  intro Q
  let D (t : ℝ) := Q t * (0 - ⟪X t,V t⟫_ℝ / (2 * (T - t)) -
    ‖X t‖ ^ 2 / (4 * (T - t) ^ 2) - ‖V t‖ ^ 2)
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt Q (D t) t := by
    simpa only [Nat.cast_zero, zero_div] using hasDerivAt_backwardGaussian_mul_area 0
      (ht.2.trans_lt hb) (hX t ht) (hJ t ht)
  have hQ : ContinuousOn Q (Icc a b) :=
    fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  have hInt : IntegrableOn (fun u ↦ Q u * ‖V u‖ ^ 2 / 2) (Icc a b) :=
    ((hQ.mul (hV.norm.pow 2)).div_const 2).integrableOn_Icc
  refine ⟨hInt.mono_set Ioc_subset_Icc_self, ?_⟩
  have hle (t : ℝ) (ht : t ∈ Ioo a b) : Q t * ‖V t‖ ^ 2 / 2 ≤ -D t := by
    have hq : 0 ≤ Q t := mul_nonneg (backwardGaussian_pos 0 (ht.2.trans hb) _).le
      (hJ₀ t (Ioo_subset_Icc_self ht))
    have h := mul_le_mul_of_nonneg_left
      (particle_gaussian_velocity_bound (X t) (V t) (sub_pos.mpr (ht.2.trans hb))) hq
    rw [mul_neg, ← mul_div_assoc] at h
    exact le_neg.mpr h
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab hQ.fun_neg
    (fun t ht ↦ (hd t (Ioo_subset_Icc_self ht)).neg.hasDerivWithinAt) hInt hle
  rw [intervalIntegral.integral_of_le hab] at h
  linarith only [h]

/-- The particle estimate for the actual Gram area in a smooth vector
mean curvature flow chart, including both time endpoints. -/
public theorem chart_particle_gaussian_dissipation {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ E]
    {k : ℕ} {F : ℝ × X → E} {I : Set ℝ} {U : Set X} {a b T : ℝ}
    (e : Fin k → X) (y : E) (hI : IsOpen I) (hU : IsOpen U)
    (hab : a ≤ b) (hb : b < T) (hSub : Icc a b ⊆ I)
    (hF : ContDiffOn ℝ 2 F (I ×ˢ U))
    (hFrame : ∀ z ∈ I ×ˢ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F z (0, e i)))
    (hFlow : ∀ z ∈ Icc a b ×ˢ U, fderiv ℝ F z (1, 0) =
      chartMeanCurvatureVector (fun w ↦ F (z.1, w)) e z.2)
    {x : X} (hx : x ∈ U) :
    let Q (u : ℝ) := backwardGaussian 0 T (F (u,x) - y) u * Real.sqrt (chartMetric F e (u,x)).det
    let V (u : ℝ) := fderiv ℝ F (u,x) (1,0)
    IntegrableOn (fun u ↦ Q u * ‖V u‖ ^ 2 / 2) (Ioc a b) ∧
      Q b + (∫ u in Ioc a b, Q u * ‖V u‖ ^ 2 / 2) ≤ Q a := by
  intro Q V
  have hFx (t : ℝ) (ht : t ∈ Icc a b) : ContDiffAt ℝ 2 F (t, x) :=
    (hF (t, x) ⟨hSub ht, hx⟩).contDiffAt ((hI.prod hU).mem_nhds ⟨hSub ht, hx⟩)
  refine particle_gaussian_dissipation (X := fun u ↦ F (u, x) - y) (V := V)
    (J := fun u ↦ Real.sqrt (chartMetric F e (u,x)).det) hab hb ?_ ?_
    (fun _ _ ↦ Real.sqrt_nonneg _) ?_
  · intro t ht
    have hLine : HasDerivAt (fun r : ℝ ↦ (r, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (((hFx t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      t hLine).sub_const y
  · intro t ht
    have hFlow' : ∀ᶠ z in 𝓝 x, fderiv ℝ F (t, z) (1, 0) =
        chartMeanCurvatureVector (fun w ↦ F (t, w)) e z :=
      (hU.eventually_mem hx).mono fun z hz ↦ hFlow (t, z) ⟨ht, hz⟩
    dsimp only [V]
    rw [hFlow'.self_of_nhds]
    exact hasDerivAt_chartArea_of_vector_mcf e (hFx t ht) (hFrame (t, x) ⟨hSub ht, hx⟩) hFlow'
  · intro t ht
    have hCont : ContinuousAt (fun z ↦ fderiv ℝ F z (1, 0)) (t, x) :=
      ((hFx t ht).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact (hCont.comp (f := fun r ↦ (r, x))
      (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt

end LeanGeometry.Ilmanen1995

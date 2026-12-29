module

public import LeanGeometry.Analysis.RescaledPotentialGrowthMoments
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanGeometry.Geometry.Kahler.FiberDensity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A Laplace integral bound from the variance inequality

At rate v = exp(−t), the derivative of the logarithmic mass is v times
the mean of the potential. Its second derivative is nonpositive by the
weighted variance bound. A positive limiting coefficient gives a finite
asymptote and therefore bounds the normalized mass at time zero.
-/

public section
namespace LeanGeometry
open Filter MeasureTheory Real Set Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : X → ℝ}

/-- Differentiate any moment of a nonnegative potential with finite
Laplace transform at every positive rate. -/
theorem hasDerivAt_laplace_moment (hg : Measurable G) (hn : ∀ x, 0 ≤ G x)
    (hi : ∀ v : ℝ, 0 < v → Integrable (fun x ↦ exp (-v * G x)) μ)
    (k : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u ↦ ∫ x, G x ^ k * exp (-u * G x) ∂μ)
      (-(∫ x, G x ^ (k + 1) * exp (-v * G x) ∂μ)) v := by
  let A (n : ℕ) (u : ℝ) (x : X) := G x ^ n * exp (-u * G x)
  have hm (n : ℕ) (u : ℝ) : Measurable (A n u) :=
    (hg.pow_const n).mul (hg.const_mul (-u)).exp
  have hI (n : ℕ) (u : ℝ) (hu : 0 < u) : Integrable (A n u) μ :=
    integrable_pow_mul_exp_neg_of_half hu hg hn (hi _ (by positivity)) n
  have hb (x : X) (u : ℝ) (hu : u ∈ Ioi (v / 2)) :
      ‖-A (k+1) u x‖ ≤ A (k+1) (v/2) x := by
    have h := hn x
    unfold A
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (le_of_lt hu)) h)) (by positivity)
  have hd (x : X) (u : ℝ) (_ : u ∈ Ioi (v / 2)) :
      HasDerivAt (fun t ↦ A k t x) (-A (k+1) u x) u := by
    unfold A
    convert (((hasDerivAt_id' u).neg.mul_const (G x)).exp.const_mul (G x ^ k)) using 1
    simp only [Pi.neg_apply]
    ring
  rw [← integral_neg]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := A k) (F' := fun u x ↦ -A (k+1) u x) (Ioi_mem_nhds (half_lt_self hv))
    (.of_forall fun u ↦ (hm k u).aestronglyMeasurable) (hI k _ hv)
    (hm (k+1) v).neg.aestronglyMeasurable (ae_of_all _ hb)
    (hI (k+1) (v/2) (by positivity)) (ae_of_all _ hd)).2

private theorem laplace_mass_pos {L : ℝ} {d : ℕ}
    (hi : ∀ v : ℝ, 0 < v → Integrable (fun x ↦ exp (-v * G x)) μ)
    (hL : 0 < L)
    (hl : Tendsto (fun v : ℝ ↦ v ^ d * ∫ x, exp (-v * G x) ∂μ) (𝓝[>] 0) (𝓝 L))
    (v : ℝ) (hv : 0 < v) :
    0 < ∫ x, exp (-v * G x) ∂μ := by
  have he (u : ℝ) (hu : 0 < u) : (0 < ∫ x, exp (-u * G x) ∂μ) ↔ 0 < μ univ := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (exp_pos _).le) (hi u hu)]
    have hs : Function.support (fun x ↦ exp (-u * G x)) = univ :=
      eq_univ_iff_forall.mpr fun _ ↦ (exp_pos _).ne'
    rw [hs]
  obtain ⟨u,hu,h⟩ := (eventually_mem_nhdsWithin.and (hl.eventually_const_lt hL)).exists
  have hu' : 0 < u := hu
  exact (he v hv).mpr ((he u hu').mp (pos_of_mul_pos_right h (pow_nonneg hu'.le d)))

private theorem laplace_chain {Z M : ℝ → ℝ} (hd : ∀ v : ℝ, 0 < v → HasDerivAt Z (-M v) v)
    (t : ℝ) : HasDerivAt (fun s ↦ Z (exp (-s))) (exp (-t) * M (exp (-t))) t := by
  have he : HasDerivAt (fun x : ℝ ↦ exp (-x)) (-exp (-t)) t := by
    simpa only [Pi.neg_apply, mul_neg, mul_one] using (hasDerivAt_id' t).neg.exp
  have h := (hd _ (exp_pos (-t))).comp t he
  rw [neg_mul_neg, mul_comm] at h
  exact h

private theorem concave_log_laplace {Z M N : ℝ → ℝ} {d : ℕ}
    (hZ : ∀ v : ℝ, 0 < v → 0 < Z v)
    (hZ' : ∀ v : ℝ, 0 < v → HasDerivAt Z (-M v) v)
    (hM' : ∀ v : ℝ, 0 < v → HasDerivAt M (-N v) v)
    (hvar : ∀ v : ℝ, 0 < v → v * (Z v * N v - M v ^ 2) ≤ Z v * M v) :
    ConcaveOn ℝ (Ici 0) (fun t ↦ log (Z (exp (-t))) - d * t) := by
  let V (t : ℝ) := exp (-t)
  let D (t : ℝ) := V t * M (V t) / Z (V t) - d
  let B (v : ℝ) := v * (v * (Z v * N v - M v ^ 2) - Z v * M v) / Z v ^ 2
  have hp (t : ℝ) : 0 < Z (V t) := hZ _ (exp_pos _)
  have hf (t : ℝ) :
      HasDerivAt (fun t ↦ log (Z (exp (-t))) - d * t) (D t) t := by
    have ht := ((laplace_chain hZ' t).log (hp t).ne').sub ((hasDerivAt_id' t).const_mul (d : ℝ))
    rw [mul_one] at ht
    exact ht
  have hd (t : ℝ) : HasDerivAt D (B (V t)) t := by
    have hv : HasDerivAt V (-V t) t := by
      unfold V
      simpa only [Pi.neg_apply, mul_neg, mul_one] using (hasDerivAt_id' t).neg.exp
    have he := ((hv.mul (laplace_chain hM' t)).div (laplace_chain hZ' t) (hp t).ne').sub_const
      (d : ℝ)
    convert he using 1
    simp only [B, V, Pi.mul_apply]
    ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _) (f' := D) (f'' := fun t ↦ B (V t))
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) (fun t _ ↦ (hf t).hasDerivWithinAt)
    (fun t _ ↦ (hd t).hasDerivWithinAt) ?_
  intro t _
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    (sub_nonpos.mpr (hvar _ (exp_pos _)))) (sq_nonneg _)

private theorem laplace_bound_of_concave {Z : ℝ → ℝ} {L : ℝ} {d : ℕ}
    (hZ : ∀ v : ℝ, 0 < v → 0 < Z v) (hL : 0 < L)
    (hl : Tendsto (fun v : ℝ ↦ v ^ d * Z v) (𝓝[>] 0) (𝓝 L))
    (hc : ConcaveOn ℝ (Ici 0) (fun t ↦ log (Z (exp (-t))) - d * t)) :
    Z 1 ≤ L := by
  let H (t : ℝ) := log (Z (exp (-t))) - d * t
  have he : Tendsto (fun t : ℝ ↦ exp (-t)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero,
      .of_forall fun t ↦ exp_pos (-t)⟩
  have hlim : Tendsto H atTop (𝓝 (log L)) := by
    refine ((hl.comp he).log hL.ne').congr ?_
    intro t
    simp only [Function.comp_apply, log_mul (pow_ne_zero d (exp_pos _).ne')
      (hZ _ (exp_pos _)).ne', log_pow, log_exp, H]
    ring
  obtain ⟨b,hb⟩ := (hlim.comp tendsto_natCast_atTop_atTop).bddBelow_range
  have hm := Kahler.monotoneOn_of_concaveOn_of_nat_lower_bound (b := b) hc
    (fun n ↦ hb ⟨n,rfl⟩)
  have h : H 0 ≤ log L := ge_of_tendsto hlim ((eventually_ge_atTop 0).mono
    fun _ ht ↦ hm (mem_Ici.mpr le_rfl) ht ht)
  rw [show H 0 = log (Z 1) by simp only [H, neg_zero, exp_zero, mul_zero, sub_zero]] at h
  exact (log_le_log_iff (hZ 1 one_pos) hL).mp h

/-- A weighted variance inequality plus a strictly positive leading
coefficient controls the Laplace integral at rate one. -/
theorem rescaled_potential_laplace_le {d : ℕ} {L : ℝ} (hg : Measurable G)
    (hn : ∀ x, 0 ≤ G x) (hi : ∀ v : ℝ, 0 < v → Integrable (fun x ↦ exp (-v * G x)) μ)
    (hL : 0 < L)
    (hl : Tendsto (fun v : ℝ ↦ v ^ d * ∫ x, exp (-v * G x) ∂μ) (𝓝[>] 0) (𝓝 L))
    (hvar : ∀ v : ℝ, 0 < v → v * ((∫ x, exp (-v * G x) ∂μ) *
        (∫ x, G x ^ 2 * exp (-v * G x) ∂μ) - (∫ x, G x * exp (-v * G x) ∂μ) ^ 2) ≤
        (∫ x, exp (-v * G x) ∂μ) * ∫ x, G x * exp (-v * G x) ∂μ) :
    (∫ x, exp (-G x) ∂μ) ≤ L := by
  have hz := laplace_mass_pos hi hL hl
  have h₀ (v : ℝ) (hv : 0 < v) := hasDerivAt_laplace_moment hg hn hi 0 hv
  have h₁ (v : ℝ) (hv : 0 < v) := hasDerivAt_laplace_moment hg hn hi 1 hv
  simp only [pow_zero, one_mul, zero_add, pow_one] at h₀
  simp only [pow_one, one_add_one_eq_two] at h₁
  have hc := concave_log_laplace (d := d) hz h₀ h₁ hvar
  simpa only [neg_one_mul] using laplace_bound_of_concave hz hL hl hc

end LeanGeometry

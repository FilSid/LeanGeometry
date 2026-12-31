module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import LeanGeometry.Analysis.PotentialMoments
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Energy of the second potential from the harmonic difference

Xu–Zhang §4 tests the equation for φ − f by θ_R exp(−aφ). The cutoff error
vanishes as R increases. Monotone convergence first in R and then as a
decreases to zero gives the full energy of φ from its sublevel energies.
-/

public section
namespace LeanGeometry
open Filter MeasureTheory Real Set
open scoped ContDiff Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Both passages to the limit use this argument. The first family can
have an initially unknown integral at the limit. -/
private theorem energy_limit {u v : ℕ → X → ℝ} {U V : X → ℝ}
    (hu : ∀ j, Integrable (u j) μ) (hv : ∀ j, Integrable (v j) μ) (hV : Integrable V μ)
    (hn : ∀ j x, 0 ≤ u j x)
    (hm : ∀ x, Monotone (fun j ↦ u j x) ∧ Monotone (fun j ↦ v j x))
    (ht : ∀ x, Tendsto (fun j ↦ u j x) atTop (𝓝 (U x)) ∧
      Tendsto (fun j ↦ v j x) atTop (𝓝 (V x)))
    (herr : Tendsto (fun j ↦ (∫ x, u j x ∂μ) - 2 * ∫ x, v j x ∂μ) atTop (𝓝 0)) :
    Integrable U μ ∧ (∫ x, U x ∂μ) = 2 * ∫ x, V x ∂μ := by
  have h₁ := integral_tendsto_of_tendsto_of_monotone hv hV
    (.of_forall fun x ↦ (hm x).2) (.of_forall fun x ↦ (ht x).2)
  have h₂ : Tendsto (fun j ↦ ∫ x, u j x ∂μ) atTop (𝓝 (2 * ∫ x, V x ∂μ)) := by
    simpa only [sub_add_cancel, zero_add] using herr.add (h₁.const_mul 2)
  have h₃ := lintegral_tendsto_of_tendsto_of_monotone
    (fun j ↦ (hu j).1.aemeasurable.ennreal_ofReal)
    (.of_forall fun x _ _ h ↦ ENNReal.ofReal_le_ofReal ((hm x).1 h))
    (.of_forall fun x ↦ ENNReal.tendsto_ofReal (ht x).1)
  have he := tendsto_nhds_unique h₃ ((ENNReal.tendsto_ofReal h₂).congr fun j ↦
    ofReal_integral_eq_lintegral_ofReal (hu j) (.of_forall (hn j)))
  have hU : Integrable U μ := by
    have hnU : 0 ≤ᵐ[μ] U := .of_forall fun x ↦
      ge_of_tendsto (ht x).1 (.of_forall fun j ↦ hn j x)
    exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun j ↦ (hu j).1)
      (.of_forall fun x ↦ (ht x).1),
      (hasFiniteIntegral_iff_ofReal hnU).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hU, tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone hu hU
    (.of_forall fun x ↦ (hm x).1) (.of_forall fun x ↦ (ht x).1)) h₂⟩

variable {f φ G H : X → ℝ} {n : ℝ}

private theorem exp_weight_integrable (hp : Measurable φ) (hφ : ∀ x, 0 ≤ φ x)
    (hi : Integrable f μ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x ↦ exp (-a * φ x) * f x) μ := by
  refine hi.bdd_mul (c := 1) (measurable_const.mul hp).exp.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (hφ x)

private theorem error_tendsto {η : ℕ → ℝ → ℝ} {M : ℝ}
    (hm : Measurable f) (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ j, ContDiff ℝ ∞ (η j))
    (hb : ∀ j t, 0 ≤ t → |deriv (η j) t| ≤ M)
    (hz : ∀ t, 0 ≤ t → ∀ᶠ j in atTop, deriv (η j) t = 0)
    {e D : X → ℝ} (he : Measurable e) (he' : ∀ x, |e x| ≤ 1) (hi : Integrable D μ) :
    let E := fun j x ↦ deriv (η j) (f x) * e x * D x
    (∀ j, Integrable (E j) μ) ∧ Tendsto (fun j ↦ ∫ x, E j x ∂μ) atTop (𝓝 0) := by
  intro E
  have hM (j : ℕ) (x : X) : ‖deriv (η j) (f x) * e x‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (he' x)).trans (hb j _ (hf x))
  have hE (j : ℕ) : Integrable (E j) μ :=
    hi.bdd_mul
      ((((hs j).continuous_deriv (by simp)).measurable.comp hm).mul he).aestronglyMeasurable
      (.of_forall (hM j))
  refine ⟨hE, ?_⟩
  rw [← integral_zero X ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ M * ‖D x‖)
    (fun j ↦ (hE j).1) (hi.norm.const_mul M)
    (fun j ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · unfold E
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM j x) (norm_nonneg _)
  · apply tendsto_const_nhds.congr'
    filter_upwards [hz _ (hf x)] with j hj
    unfold E
    rw [hj, zero_mul, zero_mul]

/-- Fix a > 0 and let the radius increase. For fixed a, the integrable
majorant for the error only uses f and G. -/
private theorem weighted_energy_limit (hm : Measurable f) (hp : Measurable φ)
    (hf : ∀ x, 0 ≤ f x) (hφ : ∀ x, 0 ≤ φ x) (hH : ∀ x, 0 ≤ H x)
    (hi : Integrable f μ) (hG : Integrable G μ)
    (hloc : ∀ R : ℝ, IntegrableOn H {x | f x < R} μ)
    {a : ℝ} (ha : 0 < a)
    (htest : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∃ b, ∀ t, b ≤ t → η t = 0) →
      (∫ x, deriv η (f x) * exp (-a * φ x) * (2 * f x - G x) -
        a * (η (f x) * exp (-a * φ x) * (H x - 2 * f x)) ∂μ) = 0) :
    Integrable (fun x ↦ exp (-a * φ x) * H x) μ ∧
    (∫ x, exp (-a * φ x) * H x ∂μ) = 2 * ∫ x, exp (-a * φ x) * f x ∂μ := by
  obtain ⟨η, M, -, hη, hη'⟩ := exists_smooth_potential_cutoffs
  let e := fun x ↦ exp (-a * φ x)
  let w := fun j x ↦ η j (f x) * e x
  let E := fun j x ↦ deriv (η j) (f x) * e x * (2 * f x - G x)
  have he : Measurable e := (measurable_const.mul hp).exp
  have he' (x : X) : |e x| ≤ 1 := by
    unfold e
    rw [abs_of_pos (exp_pos _), exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (hφ x)
  have hw (j : ℕ) : Measurable (w j) :=
    (((hη j).1.continuous.measurable.comp hm).mul he)
  have hnn (j : ℕ) (x : X) : 0 ≤ w j x :=
    mul_nonneg ((hη j).2.2 _ (hf x)).1.1 (exp_pos _).le
  have hb (j : ℕ) (x : X) : ‖w j x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn j x)]
    exact (mul_le_of_le_one_left (exp_pos _).le ((hη j).2.2 _ (hf x)).1.2).trans
      ((le_abs_self _).trans (he' x))
  have hv (j : ℕ) : Integrable (fun x ↦ w j x * f x) μ :=
    hi.bdd_mul (hw j).aestronglyMeasurable (.of_forall (hb j))
  have hu (j : ℕ) : Integrable (fun x ↦ w j x * H x) μ := by
    obtain ⟨b, hzero⟩ := (hη j).2.1
    have hs : MeasurableSet {x | f x < b} := measurableSet_lt hm measurable_const
    have hi' := (integrable_indicator_iff hs).mpr (hloc b)
    apply (hi'.bdd_mul (hw j).aestronglyMeasurable (.of_forall (hb j))).congr
    refine .of_forall fun x ↦ ?_
    change w j x * {x | f x < b}.indicator H x = w j x * H x
    by_cases hx : f x < b
    · rw [indicator_of_mem (show x ∈ {x | f x < b} from hx)]
    · unfold w
      rw [hzero _ (le_of_not_gt hx), zero_mul, zero_mul, zero_mul]
  have hD : Integrable (fun x ↦ 2 * f x - G x) μ := (hi.const_mul 2).sub hG
  obtain ⟨hE, ht⟩ := error_tendsto (η := η) (M := M) hm hf (fun j ↦ (hη j).1)
    (fun j t h ↦ ((hη j).2.2 t h).2) (fun t h ↦ ((hη' t h).2.mono fun _ h' ↦ h'.2))
    he he' hD
  have heq (j : ℕ) : a * (∫ x, w j x * H x ∂μ) =
      2 * a * (∫ x, w j x * f x ∂μ) + ∫ x, E j x ∂μ := by
    have h : (∫ x, E j x - a * (w j x * H x - 2 * (w j x * f x)) ∂μ) = 0 := by
      refine Eq.trans (integral_congr_ae ?_) (htest (η j) (hη j).1 (hη j).2.1)
      filter_upwards with x
      unfold E w e
      ring
    have hsub : Integrable (fun x ↦ w j x * H x - 2 * (w j x * f x)) μ :=
      (hu j).sub ((hv j).const_mul 2)
    rw [integral_sub (hE j) (hsub.const_mul a),
      integral_const_mul, integral_sub (hu j) ((hv j).const_mul 2), integral_const_mul] at h
    change (∫ x, E j x ∂μ) - a * ((∫ x, w j x * H x ∂μ) - 2 * ∫ x, w j x * f x ∂μ) = 0 at h
    linarith only [h]
  refine energy_limit hu hv (exp_weight_integrable hp hφ hi ha)
    (fun j x ↦ mul_nonneg (hnn j x) (hH x)) (fun x ↦ ?_) (fun x ↦ ?_) ?_
  · have hw' : Monotone (fun j ↦ w j x) := fun _ _ h ↦
      mul_le_mul_of_nonneg_right ((hη' _ (hf x)).1 h) (exp_pos _).le
    exact ⟨fun _ _ h ↦ mul_le_mul_of_nonneg_right (hw' h) (hH x),
      fun _ _ h ↦ mul_le_mul_of_nonneg_right (hw' h) (hf x)⟩
  · constructor <;> apply tendsto_const_nhds.congr' <;>
      filter_upwards [(hη' _ (hf x)).2] with j hj <;> simp only [w, e, hj.1, one_mul]
  · have ht' := ht.div_const a
    rw [zero_div] at ht'
    apply ht'.congr
    intro j
    apply (div_eq_iff ha.ne').mpr
    change (∫ x, E j x ∂μ) = _
    linarith only [heq j]

/-- From the harmonic difference equation tested against η(f) exp(−aφ),
the energy H of φ has integral twice the first moment of f. Only the energy
G of f must be globally integrable at the outset. -/
theorem integral_energy_of_exponential_tests (hm : Measurable f) (hp : Measurable φ)
    (hf : ∀ x, 0 ≤ f x) (hφ : ∀ x, 0 ≤ φ x) (hH : ∀ x, 0 ≤ H x)
    (hi : Integrable f μ) (hmean : (∫ x, f x ∂μ) = n * μ.real univ)
    (hG : Integrable G μ) (hloc : ∀ R : ℝ, IntegrableOn H {x | f x < R} μ)
    (htest : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∃ b, ∀ t, b ≤ t → η t = 0) →
      ∀ a : ℝ, 0 < a →
      (∫ x, deriv η (f x) * exp (-a * φ x) * (2 * f x - G x) -
        a * (η (f x) * exp (-a * φ x) * (H x - 2 * f x)) ∂μ) = 0) :
    Integrable H μ ∧ (∫ x, H x ∂μ) = 2 * n * μ.real univ := by
  let a := fun j : ℕ ↦ (j + 1 : ℝ)⁻¹
  have ha (j : ℕ) : 0 < a j := inv_pos.mpr (add_pos_of_nonneg_of_pos
    (Nat.cast_nonneg _) zero_lt_one)
  have hanti : Antitone a := fun _ _ h ↦ inv_anti₀
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    (add_le_add_left (Nat.cast_le.mpr h) _)
  have ht : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  let w := fun j x ↦ exp (-a j * φ x)
  have hw (x : X) : Monotone (fun j ↦ w j x) := fun _ _ h ↦
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hanti h)) (hφ x))
  have ht' (x : X) (r : ℝ) : Tendsto (fun j ↦ w j x * r) atTop (𝓝 r) := by
    simpa only [w, neg_zero, zero_mul, exp_zero, one_mul] using
      ((ht.neg.mul_const (φ x)).rexp.mul_const r)
  have h (j : ℕ) := weighted_energy_limit hm hp hf hφ hH hi hG hloc (ha j)
    (fun η hs hb ↦ htest η hs hb _ (ha j))
  rw [mul_assoc, ← hmean]
  refine energy_limit (fun j ↦ (h j).1) (fun j ↦ exp_weight_integrable hp hφ hi (ha j)) hi
    (fun _ x ↦ mul_nonneg (exp_pos _).le (hH x))
    (fun x ↦ ⟨fun _ _ h ↦ mul_le_mul_of_nonneg_right (hw x h) (hH x),
      fun _ _ h ↦ mul_le_mul_of_nonneg_right (hw x h) (hf x)⟩)
    (fun x ↦ ⟨ht' x _, ht' x _⟩) ?_
  exact tendsto_const_nhds.congr fun j ↦ (sub_eq_zero.mpr (h j).2).symm

/-- With mixed gradient pairing 2f, the squared gradient of the
difference is H + G − 4f. Its integral is squeezed between zero and zero. -/
theorem integral_energy_sub_eq_zero (hi : Integrable f μ)
    (hmean : (∫ x, f x ∂μ) = n * μ.real univ)
    (hG : Integrable G μ ∧ (∫ x, G x ∂μ) ≤ 2 * n * μ.real univ)
    (hH : Integrable H μ ∧ (∫ x, H x ∂μ) = 2 * n * μ.real univ)
    (hn : ∀ x, 0 ≤ H x + G x - 4 * f x) :
    Integrable (fun x ↦ H x + G x - 4 * f x) μ ∧ (∫ x, H x + G x - 4 * f x ∂μ) = 0 := by
  refine ⟨(hH.1.add hG.1).sub (hi.const_mul 4), le_antisymm ?_ (integral_nonneg hn)⟩
  rw [integral_sub (hH.1.fun_add hG.1) (hi.const_mul 4), integral_add hH.1 hG.1,
    integral_const_mul, hmean, hH.2]
  linarith only [hG.2]

end LeanGeometry

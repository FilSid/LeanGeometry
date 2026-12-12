module

public import LeanGeometry.GMT.QValued.DLSBoundaryDirichlet
import TauCeti.Analysis.Sobolev.W1p.Truncation
import Mathlib.MeasureTheory.Function.LpOrder

/-! # Automatic boundedness of the scalar trace

For the scalar trace used in De Lellis–Spadaro, *Q-valued functions
revisited*, Definition 0.7 at finite exponents, existence of traces in mean
on a bounded domain already gives the norm estimate. A sequence with
unbounded trace norms and sufficiently small Sobolev norms would have
a common Sobolev majorant whose trace dominates all of them.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set Metric TauCeti
open scoped Topology ENNReal

variable {m : ℕ} {Ω : Opens (Source m)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Scalar trace existence with the exponent recorded on both sides. -/
@[expose] def ScalarTraceExistsAt (Ω : Opens (Source m)) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ w : W1p volume Ω p, ∃ u : Source m → ℝ, MemLp u p (dlsBoundaryMeasure Ω) ∧
    HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) u

/-- The mean trace relation on Sobolev and boundary Lᵖ classes is homogeneous. -/
theorem dls_scalar_trace_smul (c : ℝ) {w : W1p volume Ω p}
    {a : Lp ℝ p (dlsBoundaryMeasure Ω)}
    (ha : HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) a) :
    HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL (c • w)) (c • a : Lp ℝ p _) := by
  rw [map_smul]
  refine HasMeanTrace.congr ?_ (Lp.coeFn_smul c (W1p.valueL w)).symm (Lp.coeFn_smul c a).symm
  filter_upwards [ha] with y hy
  have h := hy.const_mul |c|
  rw [mul_zero] at h
  simpa only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,average_const_mul] using h

private theorem scalar_trace_dominated (hΩ : IsBounded (Ω : Set (Source m)))
    {u v : W1p volume Ω p} {a b : Lp ℝ p (dlsBoundaryMeasure Ω)}
    (ha : HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL u) a)
    (hb : HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL v) b)
    (huv : |W1p.valueL u| ≤ W1p.valueL v) : ‖a‖ ≤ ‖b‖ := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Source m))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hi (w : W1p volume Ω p) : IntegrableOn (W1p.valueL w) (Ω : Set (Source m)) :=
    (Lp.memLp _).integrable Fact.out
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(ha.ballAverage (dls_ae_frontier Ω) (hi u)).2,
    (hb.ballAverage (dls_ae_frontier Ω) (hi v)).2] with y hy hy'
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  apply le_of_tendsto_of_tendsto' hy.abs hy'
  intro r
  rw [setAverage_eq,setAverage_eq,smul_eq_mul,smul_eq_mul,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae ((hi u).mono_set inter_subset_right).abs
    ((hi v).mono_set inter_subset_right)
  apply ae_restrict_of_ae_restrict_of_subset inter_subset_right
  filter_upwards [(Lp.coeFn_le _ _).mpr huv,Lp.coeFn_abs (W1p.valueL u)] with x hx he
  exact he.symm.trans_le hx

private theorem exists_sobolev_modulus (Ω : Opens (Source m)) (hp : p ≠ ∞) :
    ∃ A : W1p volume Ω p → W1p volume Ω p, Continuous A ∧ A 0 = 0 ∧
      ∀ u, W1p.valueL (A u) = |W1p.valueL u| := by
  let A (u : W1p volume Ω p) := W1p.posPart hp u + W1p.posPart hp (-u)
  have hc := W1p.continuous_posPart (mu := volume) (Omega := Ω) (p := p) hp
  have hA (u : W1p volume Ω p) : W1p.valueL (A u) = |W1p.valueL u| := by
    simp only [A,map_add,W1p.valueL_apply,W1p.value_posPart]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (Lp.posPart (W1p.value u)) (Lp.posPart (W1p.value (-u))),
      Lp.coeFn_posPart (W1p.value u),Lp.coeFn_posPart (W1p.value (-u)),
      W1p.value_neg_ae u,Lp.coeFn_abs (W1p.value u)] with x hx h₁ h₂ h₃ h₄
    rw [hx,Pi.add_apply,h₁,h₂,h₃,Pi.neg_apply,h₄]
    exact posPart_add_negPart _
  refine ⟨A,hc.add (hc.comp continuous_neg),?_,hA⟩
  apply W1p.ext_value
  rw [← W1p.valueL_apply,← W1p.valueL_apply,hA,map_zero,abs_zero]

/-- The norm of every scalar Lᵖ trace in mean is controlled by a
single multiple of the W¹,ᵖ norm, independent of the chosen function. -/
theorem dls_scalar_trace_bound_finite (hp : p ≠ ∞) (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExistsAt Ω p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : W1p volume Ω p) (a : Lp ℝ p (dlsBoundaryMeasure Ω)),
      HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) a → ‖a‖ ≤ C * ‖w‖ := by
  obtain ⟨A,hcont,hzero,hA⟩ := exists_sobolev_modulus Ω hp
  by_contra! h
  have hsmall (n : ℕ) : ∃ (w : W1p volume Ω p) (a : Lp ℝ p (dlsBoundaryMeasure Ω)),
      HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) a ∧
      ‖A w‖ ≤ (1/2 : ℝ)^n ∧ ‖a‖ = (n : ℝ) := by
    obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0))
      ((1/2 : ℝ)^n) (by positivity)
    obtain ⟨w,a,ht,hlt⟩ := h (n/δ) (by positivity)
    have ha : 0 < ‖a‖ := lt_of_le_of_lt (by positivity) hlt
    let c := (n : ℝ) / ‖a‖
    have hc : 0 ≤ c := by unfold c; positivity
    refine ⟨c • w,c • a,dls_scalar_trace_smul c ht,?_,?_⟩
    · have hw : ‖c • w‖ < δ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,div_mul_eq_mul_div,div_lt_iff₀ ha]
        rw [div_mul_eq_mul_div,div_lt_iff₀' hδ] at hlt
        exact hlt
      simpa only [hzero,dist_zero_right] using
        (hball (x := c • w) (by rwa [dist_zero_right])).le
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,div_mul_cancel₀ _ ha.ne']
  choose w a ht hs hn using hsmall
  have hsum : Summable (fun n => A (w n)) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hs
  obtain ⟨b,hb,htr⟩ := hex (∑' n, A (w n))
  obtain ⟨n,hlt⟩ := exists_nat_gt ‖hb.toLp b‖
  apply hlt.not_ge
  rw [← hn]
  apply scalar_trace_dominated hΩ (ht n) (htr.congr EventuallyEq.rfl hb.coeFn_toLp.symm)
  rw [← hA]
  exact le_hasSum (W1p.valueL.hasSum hsum.hasSum) n (fun i _ => by
    change 0 ≤ W1p.valueL (A (w i))
    rw [hA]
    exact abs_nonneg _)

/-- Specialization to the exponent of the Dirichlet problem. -/
theorem dls_scalar_trace_bound (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExists Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : W1p volume Ω 2) (a : Lp ℝ 2 (dlsBoundaryMeasure Ω)),
      HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) a → ‖a‖ ≤ C * ‖w‖ :=
  dls_scalar_trace_bound_finite (p := 2) (by simp) hΩ hex

end LeanGeometry.QValued

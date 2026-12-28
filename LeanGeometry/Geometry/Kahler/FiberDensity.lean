module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith

/-! # Rigidity of log-concave densities

In Xu–Zhang §3 the logarithm of a normalized pushforward density is concave
along the soliton flow. We isolate the half-line argument and the passage from
local L¹ convergence to equality of measures. A lower bound at integer times
suffices for monotonicity. This permits a different exceptional null set at
each time, without choosing smooth representatives of the densities.
-/

public section

namespace LeanGeometry.Kahler

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- A negative secant slope of a concave function on the right half-line
would force arbitrarily negative values even on the nonnegative integers. -/
theorem monotoneOn_of_concaveOn_of_nat_lower_bound {h : ℝ → ℝ} {b : ℝ}
    (hc : ConcaveOn ℝ (Ici 0) h) (hb : ∀ n : ℕ, b ≤ h n) :
    MonotoneOn h (Ici 0) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  by_contra! hlt
  let m := (h t - h s) / (t - s)
  have hm : m < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hst)
  obtain ⟨n, hn⟩ := exists_nat_gt (max t (t + (h t - b) / -m))
  obtain ⟨htn, hn'⟩ := max_lt_iff.mp hn
  have hu : h n - h t ≤ m * (n - t) :=
    (div_le_iff₀ (sub_pos.mpr htn)).mp
      (hc.slope_anti_adjacent hs ((show 0 ≤ t from ht).trans htn.le) hst htn)
  have hl := (div_lt_iff₀ (neg_pos.mpr hm)).mp (lt_sub_iff_add_lt'.mpr hn')
  linarith only [hb n, hu, hl]

/-- The calculus implication in Xu–Zhang Lemma 3.3, including the endpoint.
Here `q` denotes the curvature evaluated along the flow. -/
theorem deriv_nonneg_of_curvature {h v q : ℝ → ℝ} {b : ℝ}
    (hv : ∀ t ≥ 0, HasDerivAt h (v t) t)
    (hq : ∀ t > 0, HasDerivAt v (-2 * q t) t)
    (hp : ∀ t > 0, 0 ≤ q t)
    (hb : ∀ t ≥ 0, b ≤ h t) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ v s := by
  have hc : ConcaveOn ℝ (Ici 0) h := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
      (f' := v) (f'' := fun t ↦ -2 * q t) (fun t ht ↦ (hv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hv t (interior_subset ht)).hasDerivWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hq t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hp t ht)
  have hm := monotoneOn_of_concaveOn_of_nat_lower_bound hc fun n ↦ hb n (Nat.cast_nonneg n)
  have ht := lt_add_one s
  have ht' : s + 1 ∈ Ici (0 : ℝ) := hs.trans ht.le
  refine le_trans ?_ (hc.slope_le_of_hasDerivAt hs ht' ht (hv s hs))
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hm hs ht' ht.le)) (sub_nonneg.mpr ht.le)

variable {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [SigmaCompactSpace Y]
  {μ : Measure Y} {ρ : ℝ → Y → ℝ} {g : Y → ℝ}

/-- If a log-concave family dominates its positive local L¹ limit at each
time, all the densities represent the same measure. The reference measure
can have infinite mass. These are the analytic steps at the end of
Xu–Zhang Proposition 3.5. -/
theorem withDensity_eq_of_log_concave_of_tendsto
    (hρ : ∀ s ≥ 0, AEMeasurable (ρ s) μ) (hg : AEMeasurable g μ)
    (hp : ∀ᵐ y ∂μ, 0 < g y)
    (hle : ∀ s ≥ 0, g ≤ᵐ[μ] ρ s)
    (hc : ∀ᵐ y ∂μ, ConcaveOn ℝ (Ici 0) (fun s ↦ Real.log (ρ s y)))
    (hlim : ∀ K : Set Y, IsCompact K →
      Tendsto (fun s ↦ eLpNorm (ρ s - g) 1 (μ.restrict K)) atTop (𝓝 0))
    {s : ℝ} (hs : 0 ≤ s) :
    μ.withDensity (fun y ↦ ENNReal.ofReal (ρ s y)) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (g y)) := by
  have hnat : ∀ᵐ y ∂μ, ∀ n : ℕ, g y ≤ ρ n y :=
    ae_all_iff.mpr fun n ↦ hle n (Nat.cast_nonneg n)
  have hmono : ∀ᵐ y ∂μ, MonotoneOn (fun s ↦ Real.log (ρ s y)) (Ici (0 : ℝ)) := by
    filter_upwards [hp, hnat, hc] with y hy hn hyc
    exact monotoneOn_of_concaveOn_of_nat_lower_bound hyc
      (fun n ↦ Real.log_le_log hy (hn n))
  have he (K : Set Y) (hK : IsCompact K) : ρ s - g =ᵐ[μ.restrict K] 0 := by
    apply (eLpNorm_eq_zero_iff (p := 1) one_ne_zero).mp
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto (hlim K hK)
    filter_upwards [eventually_ge_atTop s] with t ht
    have ht' := hs.trans ht
    apply eLpNorm_mono_ae ((hρ s hs).sub hg).aestronglyMeasurable.restrict
    apply ae_restrict_of_ae
    filter_upwards [hp, hle s hs, hle t ht', hmono] with y hy hys hyt hm
    have hst := (Real.log_le_log_iff (hy.trans_le hys) (hy.trans_le hyt)).mp (hm hs ht' ht)
    rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hys), abs_of_nonneg (sub_nonneg.mpr hyt)]
    exact sub_le_sub hst le_rfl
  have hzero : ρ s - g =ᵐ[μ] 0 := by
    rw [← μ.restrict_univ, ← iUnion_compactCovering Y]
    exact (ae_restrict_iUnion_iff _ _).mpr fun n ↦ he _ (isCompact_compactCovering Y n)
  apply withDensity_congr_ae
  filter_upwards [hzero] with y hy
  exact congrArg ENNReal.ofReal (sub_eq_zero.mp hy)

/-- In the projection formula of Xu–Zhang Lemma 3.6, the product of the
nonzero eigenvalues weights the total-space measure. Equal pushforwards
force every factor to equal one a.e. Only the product needs to be measurable.
Cancellation uses σ-finiteness on the base, allowing infinite total volume. -/
theorem ae_eq_one_of_map_withDensity_prod_eq
    {X Z ι : Type*} [MeasurableSpace X] [MeasurableSpace Z] [Fintype ι]
    {ν : Measure X} {π : X → Z} [SigmaFinite (ν.map π)] {a : X → ι → ℝ}
    (hπ : Measurable π) (ha : Measurable (fun x ↦ ∏ i, a x i))
    (hb : ∀ᵐ x ∂ν, ∀ i, a x i ∈ Icc (0 : ℝ) 1)
    (he : (ν.withDensity (fun x ↦ ENNReal.ofReal (∏ i, a x i))).map π = ν.map π) :
    ∀ᵐ x ∂ν, ∀ i, a x i = 1 := by
  classical
  let p := fun x ↦ ENNReal.ofReal (∏ i, a x i)
  have hp : Measurable p := ha.ennreal_ofReal
  have hsum : ν.withDensity p + ν.withDensity (1 - p) = ν := by
    rw [← withDensity_add_left hp]
    refine (withDensity_congr_ae ?_).trans withDensity_one
    filter_upwards [hb] with x hx
    have hprod : ∏ i, a x i ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ (hx i).1) (fun i _ ↦ (hx i).2)
    exact add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr hprod)
  have hzero : ν.withDensity (1 - p) = 0 := by
    apply (Measure.map_eq_zero_iff hπ.aemeasurable).mp
    apply (Measure.add_right_inj (ν.map π) _ _).mp
    change (ν.withDensity p).map π = ν.map π at he
    rw [add_zero, ← he, ← Measure.map_add _ _ hπ, hsum, he]
  have hz := (withDensity_eq_zero_iff (measurable_one.sub hp).aemeasurable).mp hzero
  filter_upwards [hb, hz] with x hx hx' i
  have hp' : 1 ≤ p x := tsub_eq_zero_iff_le.mp hx'
  have hnonneg := Finset.prod_nonneg (s := Finset.univ) (fun j _ ↦ (hx j).1)
  have hone : (1 : ℝ) ≤ ∏ j, a x j :=
    (ENNReal.ofReal_le_ofReal_iff hnonneg).mp ((ENNReal.ofReal_one).le.trans hp')
  have hm := Finset.prod_anti_set_of_le_one₀ (fun j ↦ (hx j).1) (fun j ↦ (hx j).2)
  refine le_antisymm (hx i).2 (hone.trans ?_)
  simpa only [Finset.prod_singleton] using hm (Finset.subset_univ {i})

end LeanGeometry.Kahler

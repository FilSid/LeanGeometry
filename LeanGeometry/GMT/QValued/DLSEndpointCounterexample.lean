module

public import LeanGeometry.GMT.QValued.DLSIntervalLipschitz
public import Mathlib.Topology.MetricSpace.HolderNorm
import LeanGeometry.GMT.QValued.HirschRetraction
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Noncompactness at the critical Hölder exponent

DLS Proposition 2.11(iii) (p. 25), repeated in Remark 4.7 (p. 60), asserts
compactness into the space of exponent `1 - m / p`. Already for scalar
functions with `m = 1`, `p = 2`, `Q = 1`, uniform convergence may coexist
with a constant nonzero critical Hölder seminorm.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

/-- A ramp of slope `n+1` which stops growing at `1/(n+1)^2`. -/
@[expose] def dlsEndpointRamp (n : ℕ) (x : ℝ) : ℝ :=
  min (((n : ℝ) + 1) * x) ((n : ℝ) + 1)⁻¹

private theorem ramp_lipschitz (n : ℕ) :
    LipschitzWith (⟨(n : ℝ) + 1, by positivity⟩ : ℝ≥0) (dlsEndpointRamp n) := by
  let k : ℝ := (n : ℝ) + 1
  have hk : 0 < k := by unfold k; positivity
  have hlin : LipschitzWith ⟨k, hk.le⟩ (fun x : ℝ => k * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hk]
    exact le_rfl
  have h := hlin.min (LipschitzWith.const k⁻¹)
  rw [max_eq_left (zero_le : (0 : ℝ≥0) ≤ ⟨k,hk.le⟩)] at h
  exact h

private theorem ramp_range (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    dlsEndpointRamp n x ∈ Icc 0 ((n : ℝ) + 1)⁻¹ :=
  ⟨le_min (by positivity) (by positivity), min_le_right _ _⟩

private theorem ramp_corner (n : ℕ) :
    ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹) ^ 2 = ((n : ℝ) + 1)⁻¹ := by
  field_simp

private theorem ramp_flat (n : ℕ) {x : ℝ} (hx : (((n : ℝ) + 1)⁻¹) ^ 2 < x) :
    dlsEndpointRamp n =ᶠ[𝓝 x] (fun _ => ((n : ℝ) + 1)⁻¹) := by
  filter_upwards [lt_mem_nhds hx] with y hy
  exact min_eq_right ((ramp_corner n).symm.le.trans
    (mul_le_mul_of_nonneg_left hy.le (by positivity)))

private theorem ramp_deriv (n : ℕ) :
    deriv (dlsEndpointRamp n) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      (Icc (0 : ℝ) ((((n : ℝ) + 1)⁻¹) ^ 2)).indicator (fun _ => (n : ℝ) + 1) := by
  let k := (n : ℝ) + 1
  let r := k⁻¹ ^ 2
  have hne : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), x ≠ r := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with x hx hxr
  rcases lt_or_gt_of_ne hxr with h | h
  · have hlin : dlsEndpointRamp n =ᶠ[𝓝 x] fun y => k * y := by
      filter_upwards [gt_mem_nhds h] with y hy
      exact min_eq_left ((mul_le_mul_of_nonneg_left hy.le (show 0 ≤ k by unfold k; positivity)).trans
        (ramp_corner n).le)
    rw [hlin.deriv_eq, ((hasDerivAt_id' x).const_mul k).deriv, mul_one,
      indicator_of_mem (show x ∈ Icc 0 r from ⟨hx.1, h.le⟩)]
  · rw [(ramp_flat n h).deriv_eq, deriv_const',
      indicator_of_notMem (show x ∉ Icc 0 r from fun hx' => h.not_ge hx'.2)]

/-- The scalar weak derivative controls every distance probe of the
singleton-valued map. Its squared integral is exactly one. -/
theorem dls_endpoint_ramp_sobolev (n : ℕ) :
    Continuous (dlsEndpointRamp n) ∧
    MemLp (dlsEndpointRamp n) 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
    (∫ x in Icc (0 : ℝ) 1, (dlsEndpointRamp n x) ^ 2) ≤ 1 ∧
    HasWeakIntervalDeriv (dlsEndpointRamp n) (deriv (dlsEndpointRamp n)) 0 1 ∧
    IsIntervalSobolevBound 0 1 2 (fun x => Sym.replicate 1 (dlsEndpointRamp n x))
      (deriv (dlsEndpointRamp n)) ∧
    (∫ x in Icc (0 : ℝ) 1, (deriv (dlsEndpointRamp n) x) ^ 2) = 1 := by
  let k := (n : ℝ) + 1
  have hk1 : 1 ≤ k := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hk : 0 < k := zero_lt_one.trans_le hk1
  let r := k⁻¹ ^ 2
  have hr : 0 ≤ r := sq_nonneg _
  have hr1 : r ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hk1)
  let B := (Icc 0 r).indicator (fun _ => k)
  have hB : MemLp B 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    (memLp_const k).indicator measurableSet_Icc.nullMeasurableSet
  have hB0 (x : ℝ) : 0 ≤ B x := indicator_nonneg (fun _ _ => hk.le) _
  have hlip := ramp_lipschitz n
  have hbound : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), ‖dlsEndpointRamp n x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    obtain ⟨h₁,h₂⟩ := ramp_range n hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg h₁]
    exact h₂.trans (inv_le_one_of_one_le₀ hk1)
  refine ⟨hlip.continuous, MemLp.of_bound hlip.continuous.aestronglyMeasurable 1 hbound, ?_,
    hasWeakIntervalDeriv_of_absolutelyContinuousOnInterval
      hlip.lipschitzOnWith.absolutelyContinuousOnInterval, ?_, ?_⟩
  · calc
      _ ≤ ∫ _x in Icc (0 : ℝ) 1, (1 : ℝ) := by
        apply integral_mono_ae (hlip.continuous.pow 2).continuousOn.integrableOn_Icc
          (integrable_const _)
        filter_upwards [hbound] with x hx
        simpa only [Real.norm_eq_abs, sq_abs, Pi.pow_apply] using pow_le_one₀ (n := 2) (norm_nonneg _) hx
      _ = _ := by simp [Real.volume_real_Icc]
  · let F (x : ℝ) := Sym.replicate 1 (dlsEndpointRamp n x)
    have hF (x y : ℝ) : matchingDist (F x) (F y) ≤ k * dist x y := by
      unfold F
      rw [matchingDist_one_replicate]
      exact hlip.dist_le_mul _ _
    refine ⟨hB.ae_eq (ramp_deriv n).symm, ?_, fun T => ?_⟩
    · filter_upwards [ramp_deriv n] with x hx
      exact (hB0 x).trans_eq hx.symm
    let u (x : ℝ) := matchingDist (F x) T
    have hu : LipschitzWith ⟨k, hk.le⟩ u :=
      LipschitzWith.of_dist_le_mul fun x y =>
        (dist_dist_dist_le_left (F x) (F y) T).trans (hF x y)
    have hd : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), ‖deriv u x‖ ≤ B x := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      by_cases h : x ≤ r
      · rw [show B x = k from indicator_of_mem (show x ∈ Icc 0 r from ⟨hx.1,h⟩) _]
        exact norm_deriv_le_of_lipschitz hu
      · have hconst : u =ᶠ[𝓝 x] (fun _ => matchingDist (Sym.replicate 1 k⁻¹) T) := by
          filter_upwards [ramp_flat n (lt_of_not_ge h)] with y hy
          exact congrArg (fun z => matchingDist (Sym.replicate 1 z) T) hy
        rw [hconst.deriv_eq, deriv_const', norm_zero]
        exact hB0 _
    have hK := interval_bound_of_dist_le zero_lt_one hk.le F (fun x _ y _ => by
      simpa only [Real.dist_eq] using hF x y)
    refine ⟨(hK.2.2 T).1, deriv u,
      hB.mono' (measurable_deriv u).aestronglyMeasurable hd,
      hasWeakIntervalDeriv_of_absolutelyContinuousOnInterval
        hu.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
    filter_upwards [hd, ramp_deriv n] with x hx he
    rw [he, ← Real.norm_eq_abs]
    exact hx
  · have hsq : (fun x => deriv (dlsEndpointRamp n) x ^ 2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        (Icc 0 r).indicator (fun _ => k ^ 2) := by
      filter_upwards [ramp_deriv n] with x hx
      change deriv (dlsEndpointRamp n) x = B x at hx
      rw [hx]
      by_cases hx' : x ∈ Icc 0 r <;> simp [B, hx']
    rw [integral_congr_ae hsq, setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (Icc_subset_Icc le_rfl hr1),
      setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left hr, smul_eq_mul]
    unfold r
    field_simp

/-- The continuous representatives converge uniformly on the whole interval. -/
theorem dls_endpoint_ramp_uniform :
    TendstoUniformlyOn dlsEndpointRamp (fun _ => 0) atTop (Icc (0 : ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hε)] with n hn
  intro x hx
  obtain ⟨h₀,h₁⟩ := ramp_range n hx.1
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg h₀]
  exact h₁.trans_lt (by simpa only [one_div] using hn)

private theorem ramp_sqrt_bound (n : ℕ) (x y : Icc (0 : ℝ) 1) :
    dist (dlsEndpointRamp n x) (dlsEndpointRamp n y) ≤ Real.sqrt (dist x y) := by
  let k := (n : ℝ) + 1
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨hx₀,hx₁⟩ := ramp_range n x.property.1
  obtain ⟨hy₀,hy₁⟩ := ramp_range n y.property.1
  have h₁ : dist (dlsEndpointRamp n x) (dlsEndpointRamp n y) ≤ k⁻¹ := by
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hy₀).trans hx₁, (sub_le_self _ hx₀).trans hy₁⟩
  have h₂ : dist (dlsEndpointRamp n x) (dlsEndpointRamp n y) ≤ k * dist x y :=
    (ramp_lipschitz n).dist_le_mul _ _
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact (mul_le_mul h₁ h₂ dist_nonneg (inv_nonneg.mpr hk.le)).trans_eq
    (inv_mul_cancel_left₀ hk.ne' _)

/-- The critical seminorm equals one for every index. The witness pair
is the left endpoint and the corner of the ramp. -/
theorem dls_endpoint_ramp_holder (n : ℕ) :
    eHolderNorm (1 / 2) (fun x : Icc (0 : ℝ) 1 => dlsEndpointRamp n x) = 1 := by
  have he : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  apply le_antisymm
  · have h : HolderWith 1 (1 / 2) (fun x : Icc (0 : ℝ) 1 => dlsEndpointRamp n x) := by
      intro x y
      rw [edist_dist, ENNReal.coe_one, one_mul, edist_dist, he,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← Real.sqrt_eq_rpow]
      exact ENNReal.ofReal_le_ofReal (ramp_sqrt_bound n x y)
    simpa only [ENNReal.coe_one] using h.eHolderNorm_le
  · let k := (n : ℝ) + 1
    have hk1 : 1 ≤ k := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hk : 0 < k := zero_lt_one.trans_le hk1
    have hi : 0 < k⁻¹ := inv_pos.mpr hk
    let x : Icc (0 : ℝ) 1 :=
      ⟨k⁻¹ ^ 2, sq_nonneg _, pow_le_one₀ hi.le (inv_le_one_of_one_le₀ hk1)⟩
    let y : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    have hx : dlsEndpointRamp n x = k⁻¹ := min_eq_right (ramp_corner n).ge
    have hy : dlsEndpointRamp n y = 0 := by
      change min (k * 0) k⁻¹ = 0
      rw [mul_zero, min_eq_left hi.le]
    have hd : dist x y = k⁻¹ ^ 2 := by
      change dist (k⁻¹ ^ 2) (0 : ℝ) = _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    unfold eHolderNorm
    refine le_iInf fun C => le_iInf fun h => ?_
    have hh := h.dist_le x y
    rw [hx, hy, hd, he, ← Real.sqrt_eq_rpow, Real.sqrt_sq hi.le,
      Real.dist_eq, sub_zero, abs_of_pos hi] at hh
    rw [ENNReal.one_le_coe_iff, ← NNReal.coe_le_coe, NNReal.coe_one]
    exact le_of_mul_le_mul_right ((one_mul _).le.trans hh) hi

/-- The seminorm on the open interval agrees with the one computed using
endpoints, by continuity on the closed square. -/
theorem dls_endpoint_ramp_holder_open (n : ℕ) :
    eHolderNorm (1 / 2) (fun x : Ioo (0 : ℝ) 1 => dlsEndpointRamp n x) = 1 := by
  rw [← dls_endpoint_ramp_holder n]
  have he : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  apply le_antisymm
  · unfold eHolderNorm
    refine le_iInf fun C => le_iInf fun h => ?_
    have hc : HolderOnWith C (1 / 2) (dlsEndpointRamp n) (Icc (0 : ℝ) 1) :=
      HolderWith.restrict_iff.mp h
    exact (hc.mono Ioo_subset_Icc_self).holderWith.eHolderNorm_le
  · refine le_iInf fun C => le_iInf fun h => ?_
    have hf := (ramp_lipschitz n).continuous
    have hclosed : IsClosed {p : ℝ × ℝ |
        dist (dlsEndpointRamp n p.1) (dlsEndpointRamp n p.2) ≤
          (C : ℝ) * Real.sqrt (dist p.1 p.2)} :=
      isClosed_le ((hf.comp continuous_fst).dist (hf.comp continuous_snd))
        (continuous_const.mul (continuous_fst.dist continuous_snd).sqrt)
    have hc : HolderWith C (1 / 2) (fun x : Icc (0 : ℝ) 1 => dlsEndpointRamp n x) := by
      intro x y
      rw [edist_dist, edist_dist, he, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity),
        ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
      apply ENNReal.ofReal_le_ofReal
      have hp : ((x : ℝ), (y : ℝ)) ∈ closure (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
        rw [closure_prod_eq, closure_Ioo zero_ne_one]
        exact ⟨x.property, y.property⟩
      refine closure_minimal ?_ hclosed hp
      intro p hmem
      have hdist := h.dist_le ⟨p.1,hmem.1⟩ ⟨p.2,hmem.2⟩
      rw [he, ← Real.sqrt_eq_rpow] at hdist
      exact hdist
    exact hc.eHolderNorm_le

private theorem ramp_no_subsequence {s : Set ℝ} (hs : s ⊆ Icc (0 : ℝ) 1)
    (hnorm : ∀ n, eHolderNorm (1 / 2) (fun x : s => dlsEndpointRamp n x) = 1)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ¬ ∃ g : ℝ → ℝ, TendstoUniformlyOn (dlsEndpointRamp ∘ φ) g atTop s ∧
      Tendsto (fun n => eHolderNorm (1 / 2)
        (fun x : s => dlsEndpointRamp (φ n) x - g x)) atTop (𝓝 0) := by
  rintro ⟨g, hg, hsemi⟩
  have hz : ∀ x ∈ s, g x = 0 := fun x hx =>
    tendsto_nhds_unique (hg.tendsto_at hx)
      ((dls_endpoint_ramp_uniform.tendsto_at (hs hx)).comp hφ.tendsto_atTop)
  obtain ⟨n, hn⟩ := (hsemi.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).exists
  have he : (fun x : s => dlsEndpointRamp (φ n) x - g x) =
      (fun x : s => dlsEndpointRamp (φ n) x) := by
    funext x
    rw [hz _ x.property, sub_zero]
  rw [he, hnorm] at hn
  exact lt_irrefl _ hn

/-- No subsequence converges in the critical Hölder topology, expressed by
uniform convergence together with convergence of the difference seminorm. -/
theorem dls_endpoint_no_subsequence (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ¬ ∃ g : ℝ → ℝ, TendstoUniformlyOn (dlsEndpointRamp ∘ φ) g atTop (Icc (0 : ℝ) 1) ∧
      Tendsto (fun n => eHolderNorm (1 / 2)
        (fun x : Icc (0 : ℝ) 1 => dlsEndpointRamp (φ n) x - g x)) atTop (𝓝 0) :=
  ramp_no_subsequence (Subset.refl _) dls_endpoint_ramp_holder φ hφ

/-- Noncompactness also holds on the open domain in Proposition 2.11(iii). -/
theorem dls_endpoint_no_subsequence_open (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ¬ ∃ g : ℝ → ℝ, TendstoUniformlyOn (dlsEndpointRamp ∘ φ) g atTop (Ioo (0 : ℝ) 1) ∧
      Tendsto (fun n => eHolderNorm (1 / 2)
        (fun x : Ioo (0 : ℝ) 1 => dlsEndpointRamp (φ n) x - g x)) atTop (𝓝 0) :=
  ramp_no_subsequence Ioo_subset_Icc_self dls_endpoint_ramp_holder_open φ hφ

end LeanGeometry.QValued

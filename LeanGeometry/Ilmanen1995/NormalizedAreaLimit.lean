module

public import LeanGeometry.Ilmanen1995.WeakAreaBlowup
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Constant normalized mass and negative-time dilation -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform perturbation of a compactly supported continuous test, with
explicit control by the mass of a common compact window. -/
public theorem integral_sub_abs_le_of_continuous_compact_control
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    {K : Set E} (hK : IsCompact K) (hfs : support f ⊆ K) (hgs : support g ⊆ K)
    {μ : Measure E} {C : ℝ≥0} (hMass : μ K ≤ C) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ x ∈ K, |f x - g x| ≤ ε) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ ε * C := by
  have hKμ := hMass.trans_lt ENNReal.coe_lt_top
  have hz (p : E → ℝ) (hp : support p ⊆ K) (x : E) (hx : x ∉ K) : p x = 0 :=
    notMem_support.mp (fun hm ↦ hx (hp hm))
  have hint (p : E → ℝ) (hp : Continuous p) (hS : support p ⊆ K) : Integrable p μ :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero
      (hp.continuousOn.integrableOn_of_subset_isCompact hK hK.isClosed.measurableSet Subset.rfl hKμ.ne)
      (hz p hS)
  rw [← integral_sub (hint f hf hfs) (hint g hg hgs),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (fun x hx ↦ by simp [hz f hfs x hx,hz g hgs x hx])]
  exact (norm_setIntegral_le_of_norm_le_const hKμ
    (fun x hx ↦ (Real.norm_eq_abs _).symm ▸ hclose x hx)).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.coe_ne_top hMass) hε)

/-- Smooth compactly supported signed tests determine vague convergence if
the source and limit masses are uniformly bounded on each compact set.
The support of the smooth approximation stays in that of the original test. -/
public theorem vagueMeasureTendsto_of_smooth_tests_of_eventually_compact_mass
    [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι}
    {μi : ι → Measure E} {μ : Measure E}
    (hMass : ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0,
      (∀ᶠ i in l, μi i K ≤ C) ∧ μ K ≤ C)
    (hSmooth : ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ x, f x ∂(μi i)) l (𝓝 (∫ x, f x ∂μ))) :
    VagueMeasureTendsto μi l μ := by
  intro f hf hfS
  let K := tsupport f
  obtain ⟨C,hC,hLim⟩ := hMass K hfS
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (3 * ((C : ℝ)+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨g,hg,hfg,hgS⟩ := hf.exists_contDiff_approx (⊤ : ℕ∞)
    (ε := fun _ ↦ δ) continuous_const (fun _ ↦ hδ)
  have hgs : support g ⊆ K := hgS.trans (subset_tsupport _)
  have hgK : HasCompactSupport g :=
    hfS.of_isClosed_subset isClosed_closure (closure_minimal hgs isClosed_closure)
  have hConv := hSmooth g (hg.of_le (by norm_num)) hgK
  have hclose (x : E) (_ : x ∈ K) : |f x - g x| ≤ δ := by
    rw [← Real.dist_eq,dist_comm]
    exact (hfg x).le
  have hNum : δ * (C : ℝ) ≤ ε/3 := by
    have h : δ * (3*((C : ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h,hδ.le]
  have hLimit := integral_sub_abs_le_of_continuous_compact_control hf hg.continuous
    hfS (subset_tsupport f) hgs hLim hδ.le hclose
  filter_upwards [hC,Metric.tendsto_nhds.mp hConv (ε/3) (by positivity)] with i hi hMid
  have hSource := integral_sub_abs_le_of_continuous_compact_control hf hg.continuous
    hfS (subset_tsupport f) hgs hi hδ.le hclose
  rw [Real.dist_eq] at hMid ⊢
  calc
    |(∫ x, f x ∂(μi i)) - (∫ x, f x ∂μ)| ≤
        |(∫ x, f x ∂(μi i)) - (∫ x, g x ∂(μi i))| +
        |(∫ x, g x ∂(μi i)) - (∫ x, g x ∂μ)| +
        |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| := by
      let u := ∫ x, f x ∂(μi i)
      let v := ∫ x, g x ∂(μi i)
      let w := ∫ x, g x ∂μ
      let z := ∫ x, f x ∂μ
      change |u-z| ≤ |u-v|+|v-w|+|z-w|
      rw [show u-z = (u-v)+(v-w)+(w-z) by ring, abs_sub_comm z w]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

/-- The area at a negative time after spatial normalization to the unit
shrinker time. The weight is the two-dimensional Jacobian. -/
@[expose] public noncomputable def normalizedNegativeArea (μ : ℝ → Measure E) (t : ℝ) :
    Measure E :=
  parabolicAreaRescale 0 (Real.sqrt (-t)) (μ t)

omit [BorelSpace E] in
@[simp] public theorem normalizedNegativeArea_neg_one (μ : ℝ → Measure E) :
    normalizedNegativeArea μ (-1) = μ (-1) := by
  simp only [normalizedNegativeArea, neg_neg, Real.sqrt_one, parabolicAreaRescale_zero, inv_one,
    dilateAreaMeasure, one_pow, ENNReal.ofReal_one, one_smul]
  exact Measure.map_id

/-- Small oscillation on each signed smooth compactly supported test gives
the same normalized limit at an arbitrary sequence of observation times.
The time sequence need not be monotone. -/
public theorem vagueMeasureTendsto_normalizedNegativeArea_moving
    [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι}
    (μi : ι → ℝ → Measure E) (t : ι → ℝ) {ν : Measure E}
    (hRef : VagueMeasureTendsto (fun i ↦ μi i (-1)) l ν)
    (hMass : ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0,
      (∀ᶠ i in l, normalizedNegativeArea (μi i) (t i) K ≤ C) ∧ ν K ≤ C)
    (hOsc : ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Tendsto (fun i ↦ (∫ x, f x ∂(normalizedNegativeArea (μi i) (t i))) -
        (∫ x, f x ∂(μi i (-1)))) l (𝓝 0)) :
    VagueMeasureTendsto (fun i ↦ normalizedNegativeArea (μi i) (t i)) l ν := by
  refine vagueMeasureTendsto_of_smooth_tests_of_eventually_compact_mass hMass ?_
  intro f hf hfs
  simpa only [sub_add_cancel,zero_add] using (hOsc f hf hfs).add (hRef f hf.continuous hfs)

/-- If normalized slices converge to the same reference measure, the
original negative slices are its exact parabolic dilations. -/
public theorem eq_dilateAreaMeasure_of_normalizedNegativeArea_limit
    [LocallyCompactSpace E] {ι : Type*} {l : Filter ι} [l.NeBot]
    (μi : ι → ℝ → Measure E) (ν : ℝ → Measure E)
    (hRegular : ∀ t < 0, (ν t).Regular)
    (hOriginal : ∀ t < 0, VagueMeasureTendsto (fun i ↦ μi i t) l (ν t))
    (hNormalized : ∀ t < 0, VagueMeasureTendsto
      (fun i ↦ normalizedNegativeArea (μi i) t) l (ν (-1))) :
    ∀ t < 0, ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)) := by
  intro t ht
  let a := Real.sqrt (-t)
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  let : (ν t).Regular := hRegular t ht
  let : (ν (-1)).Regular := hRegular _ (by norm_num)
  let : (parabolicAreaRescale 0 a (ν t)).Regular := regular_parabolicAreaRescale 0 ha (ν t)
  have h := ((hOriginal t ht).parabolicAreaRescale 0 ha).unique (hNormalized t ht)
  rw [parabolicAreaRescale_zero] at h
  rw [← h, dilateAreaMeasure_dilateAreaMeasure, mul_inv_cancel₀ ha.ne']
  simp [dilateAreaMeasure]

end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.Ilmanen1995.MonotoneTimeExtraction
public import LeanGeometry.Ilmanen1995.VagueCompactness
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import LeanGeometry.Ilmanen1995.SmoothSquaredTests
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Sequential vague convergence across a time interval -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set TopologicalSpace
open scoped CompactlySupported ContDiff ENNReal NNReal Topology

private theorem abs_integral_le_of_support_subset_of_mass_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {K : Set X} {C : ℝ≥0}
    (hMass : μ K ≤ C) {f : X → ℝ} (hf : support f ⊆ K)
    {δ : ℝ} (hδ : 0 ≤ δ) (hBound : ∀ x ∈ K, |f x| ≤ δ) :
    |∫ x, f x ∂μ| ≤ δ * C := by
  have hfinite : μ K < ⊤ := hMass.trans_lt ENNReal.coe_lt_top
  have hz (x : X) (hx : x ∉ K) : f x = 0 := notMem_support.mp (fun hn ↦ hx (hf hn))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact (norm_setIntegral_le_of_norm_le_const hfinite
    (fun x hx ↦ (Real.norm_eq_abs _).symm ▸ hBound x hx)).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.coe_ne_top hMass) hδ)

private theorem integral_dist_le_of_support_subset_of_mass_le
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {K : Set X} {C : ℝ≥0}
    (hMass : μ K ≤ C) (f g : C_c(X, ℝ)) (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ K)
    {δ : ℝ} (hδ : 0 ≤ δ) (hBound : ∀ x ∈ K, |f x - g x| ≤ δ) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ δ * C := by
  rw [Real.dist_eq, ← integral_sub' f.integrable g.integrable]
  apply abs_integral_le_of_support_subset_of_mass_le μ hMass _ hδ hBound
  intro x hx
  by_contra h
  have h₁ : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h' ↦ h (hf h'))
  have h₂ : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h' ↦ h (hg h'))
  exact (mem_support.mp hx) (by simp [h₁, h₂])

/-- One subsequence converges vaguely at every time of an increasing real
time parametrization. The input is a family of squares of continuous compact
tests that approximate all nonnegative compact tests inside common compact
supports. Uniform compact-set masses and a common upper time slope for each
of the chosen tests suffice. The limit measures are regular. -/
public theorem exists_vague_subseq_on_clock_of_squared_tests
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MetrizableSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (K : CompactExhaustion X) (ψ : ℕ → ℕ → C_c(X, ℝ))
    (hSupport : ∀ j m, tsupport (ψ j m) ⊆ K j)
    (hApprox : ∀ (f : C_c(X, ℝ)) j, (∀ x, 0 ≤ f x) → tsupport f ⊆ K j →
      ∀ δ > 0, ∃ m, ∀ x ∈ K j, |f x - ψ j m x ^ 2| ≤ δ)
    (τ : ℝ → ℝ) (hτ : Monotone τ) (μ : ℕ → ℝ → Measure X)
    (hMass : ∀ t ∈ range τ, ∀ (S : Set X), IsCompact S → ∃ C : ℝ≥0, ∀ n, μ n t S ≤ C)
    (L : ℕ → ℕ → ℝ)
    (hSlope : ∀ n j m (a b : ℝ), a ∈ range τ → b ∈ range τ → a ≤ b →
      (∫ x, ψ j m x ^ 2 ∂(μ n b)) - (∫ x, ψ j m x ^ 2 ∂(μ n a)) ≤ L j m * (b - a)) :
    ∃ (ν : ℝ → Measure X) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ t ∈ range τ, (ν t).Regular ∧ VagueMeasureTendsto (fun n ↦ μ (φ n) t) atTop (ν t) := by
  classical
  let w (j m : ℕ) : C_c(X, ℝ) := ψ j m * ψ j m
  have hw (j m : ℕ) (x : X) : w j m x = ψ j m x ^ 2 := by
    simp only [w, CompactlySupportedContinuousMap.mul_apply, pow_two]
  have hwS (j m : ℕ) : tsupport (w j m) ⊆ K j := by
    simpa only [tsupport, funext (hw j m), support_pow _ (by decide : 2 ≠ 0)] using hSupport j m
  choose B hB using fun (j : ℕ) (u : ℝ) ↦ hMass (τ u) (mem_range_self u) (K j) (K.isCompact j)
  let obs (n : ℕ) (i : ℕ × ℕ) (u : ℝ) := ∫ x, w i.1 i.2 x ∂(μ n (τ u))
  let corrected (n : ℕ) (i : ℕ × ℕ) (u : ℝ) := L i.1 i.2 * τ u - obs n i u
  have hMono (n : ℕ) (i : ℕ × ℕ) : Monotone (corrected n i) := by
    intro a b hab
    have hh := hSlope n i.1 i.2 (τ a) (τ b) (mem_range_self a) (mem_range_self b) (hτ hab)
    simp only [← hw, mul_sub] at hh
    dsimp [corrected, obs]
    linarith
  let D (i : ℕ × ℕ) := ‖(w i.1 i.2).toBoundedContinuousFunction‖₊
  have hObs (n : ℕ) (i : ℕ × ℕ) (u : ℝ) : |obs n i u| ≤ (D i : ℝ) * B i.1 u :=
    abs_integral_le_of_support_subset_of_mass_le _ (hB i.1 u n)
      ((subset_tsupport _).trans (hwS i.1 i.2)) (D i).property
      (fun x _ ↦ by exact (w i.1 i.2).toBoundedContinuousFunction.norm_coe_le_norm x)
  let C (i : ℕ × ℕ) (u : ℝ) : ℝ≥0 :=
    ⟨|L i.1 i.2 * τ u|, abs_nonneg _⟩ + D i * B i.1 u
  have hC (n : ℕ) (i : ℕ × ℕ) (u : ℝ) : |corrected n i u| ≤ C i u := by
    exact (abs_sub _ _).trans (add_le_add le_rfl (hObs n i u))
  obtain ⟨g, φ, hφ, -, hg⟩ := exists_tendsto_subseq_monotone_observables corrected hMono C hC
  have hTests (i : ℕ × ℕ) (u : ℝ) :
      Tendsto (fun n ↦ obs (φ n) i u) atTop (𝓝 (L i.1 i.2 * τ u - g i u)) := by
    simpa only [corrected, sub_sub_cancel] using
      (tendsto_const_nhds (x := L i.1 i.2 * τ u)).sub (hg i u)
  have hSlices (t : range τ) :=
    exists_vague_subseq_of_uniform_compact_mass (fun n ↦ μ (φ n) t)
      (fun S hS ↦ (hMass t t.property S hS).imp fun C hC ↦ fun n ↦ hC (φ n))
  choose N σ hσ hNreg hN using hSlices
  let ν (t : ℝ) : Measure X := if ht : t ∈ range τ then N ⟨t, ht⟩ else 0
  refine ⟨ν, φ, hφ, ?_⟩
  intro t ht
  let T : range τ := ⟨t, ht⟩
  have hν : ν t = N T := by simp only [ν, dite_eq_left ht, T]
  rw [hν]
  let : (N T).Regular := hNreg T
  let (n : ℕ) : IsFiniteMeasureOnCompacts (μ n t) :=
    ⟨fun S hs ↦ let ⟨C, hC⟩ := hMass t ht S hs; (hC n).trans_lt ENNReal.coe_lt_top⟩
  refine ⟨hNreg T, ?_⟩
  obtain ⟨u, hu⟩ := ht
  have hSquareLimit (j m : ℕ) :
      Tendsto (fun n ↦ ∫ x, w j m x ∂(μ (φ n) t)) atTop (𝓝 (∫ x, w j m x ∂(N T))) := by
    have h₁ : Tendsto (fun n ↦ ∫ x, w j m x ∂(μ (φ n) t)) atTop
        (𝓝 (L j m * τ u - g (j,m) u)) := by simpa only [obs, hu] using hTests (j,m) u
    have h₂ : Tendsto (fun n ↦ ∫ x, w j m x ∂(μ (φ (σ T n)) t)) atTop
        (𝓝 (∫ x, w j m x ∂(N T))) := hN T _ (w j m).continuous (w j m).hasCompactSupport
    rw [← tendsto_nhds_unique (h₁.comp (hσ T).tendsto_atTop) h₂]
    exact h₁
  have hNonneg (f : C_c(X, ℝ)) (hf : ∀ x, 0 ≤ f x) :
      Tendsto (fun n ↦ ∫ x, f x ∂(μ (φ n) t)) atTop (𝓝 (∫ x, f x ∂(N T))) := by
    obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
    obtain ⟨A, hA⟩ := hMass t T.property (K j) (K.isCompact j)
    let B : ℝ≥0 := max A (N T (K j)).toNNReal
    have hMass1 (n : ℕ) : μ (φ n) t (K j) ≤ B := (hA (φ n)).trans (by exact_mod_cast le_max_left _ _)
    have hMass2 : N T (K j) ≤ B := by
      rw [← ENNReal.coe_toNNReal (K.isCompact j).measure_lt_top.ne]
      exact_mod_cast le_max_right _ _
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let δ := (ε / 4) / ((B : ℝ) + 1)
    have hδ : 0 < δ := div_pos (by positivity) (by positivity)
    have hSmall : δ * (B : ℝ) ≤ ε / 4 := by
      calc
        _ ≤ δ * ((B : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
        _ = _ := div_mul_cancel₀ _ (by positivity)
    obtain ⟨m, hm⟩ := hApprox f j hf hj δ hδ
    have hε₁ : 0 < ε / 4 := by positivity
    filter_upwards [Metric.tendsto_nhds.mp (hSquareLimit j m) _ hε₁] with n hn
    have h1 := integral_dist_le_of_support_subset_of_mass_le _ (hMass1 n) f (w j m)
      hj (hwS j m) hδ.le (fun x hx ↦ by simpa only [hw] using hm x hx)
    have h2 := integral_dist_le_of_support_subset_of_mass_le _ hMass2 f (w j m)
      hj (hwS j m) hδ.le (fun x hx ↦ by simpa only [hw] using hm x hx)
    let a := ∫ x, f x ∂(μ (φ n) t)
    let b := ∫ x, w j m x ∂(μ (φ n) t)
    let c := ∫ x, w j m x ∂(N T)
    let d := ∫ x, f x ∂(N T)
    change dist a d < ε
    have hbcd := dist_triangle b c d
    have habd := dist_triangle a b d
    change dist a b ≤ δ * (B : ℝ) at h1
    change dist b c < ε / 4 at hn
    change dist d c ≤ δ * (B : ℝ) at h2
    rw [dist_comm d c] at h2
    linarith only [hSmall, h1, h2, hn, hbcd, habd, hε]
  intro f hf hfc
  let F : C_c(X, ℝ) := ⟨⟨f,hf⟩,hfc⟩
  let p := F ⊔ 0
  let q := -F ⊔ 0
  have hp (x : X) : 0 ≤ p x := le_max_right _ _
  have hq (x : X) : 0 ≤ q x := le_max_right _ _
  have he (x : X) : p x - q x = f x := by
    change max (f x) 0 - max (-(f x)) 0 = f x
    by_cases hx : 0 ≤ f x
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · have hn : f x ≤ 0 := le_of_not_ge hx
      rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]
  have heInt (ρ : Measure X) [IsFiniteMeasureOnCompacts ρ] :
      (∫ x, p x ∂ρ) - (∫ x, q x ∂ρ) = ∫ x, f x ∂ρ := by
    rw [← integral_sub' p.integrable q.integrable]
    exact integral_congr_ae (ae_of_all _ he)
  simpa only [heInt] using (hNonneg p hp).sub (hNonneg q hq)


/-- On a finite-dimensional real normed space the determining tests can be
chosen directly. Uniform compact-set masses and a common upper time slope
for each squared `C²` compact test yield vague convergence along a single
subsequence at every time in the increasing clock's range. -/
public theorem exists_vague_subseq_on_clock_of_smooth_squaredCutoff_upperSlope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (τ : ℝ → ℝ) (hτ : Monotone τ) (μ : ℕ → ℝ → Measure E)
    (hMass : ∀ t ∈ range τ, ∀ (S : Set E), IsCompact S → ∃ C : ℝ≥0, ∀ n, μ n t S ≤ C)
    (hSlope : ∀ (ψ : C_c(E, ℝ)), ContDiff ℝ 2 ψ → ∃ L : ℝ,
      ∀ n (a b : ℝ), a ∈ range τ → b ∈ range τ → a ≤ b →
        (∫ x, ψ x ^ 2 ∂(μ n b)) - (∫ x, ψ x ^ 2 ∂(μ n a)) ≤ L * (b - a)) :
    ∃ (ν : ℝ → Measure E) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ t ∈ range τ, (ν t).Regular ∧ VagueMeasureTendsto (fun n ↦ μ (φ n) t) atTop (ν t) := by
  let K := CompactExhaustion.choice E
  obtain ⟨ψ, hψ, happrox⟩ := exists_seq_smooth_squared_approx_on_compactExhaustion K
  choose L hL using fun (j m : ℕ) ↦ hSlope (ψ j m) ((hψ j m).1.of_le (by norm_num))
  exact exists_vague_subseq_on_clock_of_squared_tests K ψ (fun j m ↦ (hψ j m).2) happrox
    τ hτ μ hMass L (fun n j m ↦ hL j m n)

/-- Every negative time is covered by the increasing clock
`u ↦ -exp(-u)`. This gives one vaguely convergent subsequence on the whole
open negative half-line, including any jump times of the limit. -/
public theorem exists_vague_subseq_at_all_negative_times_of_smooth_squaredCutoff_upperSlope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ℝ → Measure E)
    (hMass : ∀ t < 0, ∀ (S : Set E), IsCompact S → ∃ C : ℝ≥0, ∀ n, μ n t S ≤ C)
    (hSlope : ∀ (ψ : C_c(E, ℝ)), ContDiff ℝ 2 ψ → ∃ L : ℝ,
      ∀ n (a b : ℝ), a < 0 → b < 0 → a ≤ b →
        (∫ x, ψ x ^ 2 ∂(μ n b)) - (∫ x, ψ x ^ 2 ∂(μ n a)) ≤ L * (b - a)) :
    ∃ (ν : ℝ → Measure E) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ t < 0, (ν t).Regular ∧ VagueMeasureTendsto (fun n ↦ μ (φ n) t) atTop (ν t) := by
  let τ (u : ℝ) := -Real.exp (-u)
  have hτ : Monotone τ := fun _ _ h ↦ neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg h))
  have hτrange : range τ = Iio 0 := by
    ext t
    constructor
    · rintro ⟨u, rfl⟩
      exact neg_lt_zero.mpr (Real.exp_pos _)
    · intro ht
      refine ⟨-Real.log (-t), ?_⟩
      change -Real.exp (-(-Real.log (-t))) = t
      rw [neg_neg, Real.exp_log (neg_pos.mpr ht), neg_neg]
  simpa only [hτrange, mem_Iio] using
    exists_vague_subseq_on_clock_of_smooth_squaredCutoff_upperSlope τ hτ μ
      (by simpa only [hτrange, mem_Iio] using hMass)
      (by simpa only [hτrange, mem_Iio] using hSlope)


/-- A prescribed zoom sequence has one weak area blowup at all negative
times if the source window has the area-ratio bound and the rescaled
squared smooth cutoffs satisfy uniform upper time slope bounds. The
convergent subsequence is of the original rescalings at each negative
time. This is an area-measure compactness assertion. -/
public theorem exists_weakAreaBlowupAt_of_smooth_squaredCutoff_upperSlope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {I : Set ℝ} (μ : ℝ → Measure E) (y : E) {s δ D : ℝ}
    (hδ : 0 < δ) (hwindow : Ioo (s - δ) s ⊆ I)
    (harea : ∀ u ∈ I, ∀ x : E, ∀ r > 0,
      μ u (Metric.ball x r) ≤ ENNReal.ofReal (D * Real.pi * r ^ 2))
    (scales : ℕ → ℝ) (hpos : ∀ j, 0 < scales j) (hzero : Tendsto scales atTop (𝓝 0))
    (hSlope : ∀ (ψ : C_c(E, ℝ)), ContDiff ℝ 2 ψ → ∃ L : ℝ≥0,
      ∀ j (a b : ℝ), a < 0 → b < 0 → a ≤ b →
        s + scales j ^ 2 * a ∈ I → s + scales j ^ 2 * b ∈ I →
        (∫ x, ψ x ^ 2 ∂(parabolicAreaFlowRescale y s (scales j) μ b)) -
          (∫ x, ψ x ^ 2 ∂(parabolicAreaFlowRescale y s (scales j) μ a)) ≤ (L : ℝ) * (b - a)) :
    ∃ (ν : ℝ → Measure E) (φ : ℕ → ℕ), StrictMono φ ∧ IsWeakAreaBlowupAt I μ y s ν ∧
      ∀ t < 0, VagueMeasureTendsto
        (fun j ↦ parabolicAreaFlowRescale y s (scales (φ j)) μ t) atTop (ν t) ∧
        ∀ (x : E) (r : ℝ), 0 < r →
          ν t (Metric.ball x r) ≤ ENNReal.ofReal (D * Real.pi * r ^ 2) := by
  let η (j : ℕ) := -(δ / 2) / scales j ^ 2
  let clip (j : ℕ) (t : ℝ) := max t (η j)
  let Q (j : ℕ) (t : ℝ) := parabolicAreaFlowRescale y s (scales j) μ (clip j t)
  have hp (j : ℕ) : 0 < scales j ^ 2 := pow_pos (hpos j) 2
  have hη (j : ℕ) : η j < 0 := div_neg_of_neg_of_pos (by linarith) (hp j)
  have hηeq (j : ℕ) : scales j ^ 2 * η j = -(δ / 2) := by
    dsimp [η]
    rw [mul_comm, div_mul_cancel₀ _ (hp j).ne']
  have hclip (j : ℕ) {t : ℝ} (ht : t < 0) : clip j t < 0 := max_lt ht (hη j)
  have hclipI (j : ℕ) {t : ℝ} (ht : t < 0) : s + scales j ^ 2 * clip j t ∈ I := by
    have hlow := mul_le_mul_of_nonneg_left (le_max_right t (η j)) (hp j).le
    rw [hηeq] at hlow
    change -(δ / 2) ≤ scales j ^ 2 * clip j t at hlow
    exact hwindow ⟨by linarith, add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (hp j) (hclip j ht))⟩
  have hd (j : ℕ) {a b : ℝ} (hab : a ≤ b) : clip j b - clip j a ≤ b - a := by
    dsimp [clip]
    by_cases ha : η j ≤ a
    · rw [max_eq_left ha, max_eq_left (ha.trans hab)]
    · rw [max_eq_right (le_of_not_ge ha)]
      by_cases hb : η j ≤ b
      · rw [max_eq_left hb]
        exact sub_le_sub_left (le_of_not_ge ha) _
      · rw [max_eq_right (le_of_not_ge hb), sub_self]
        exact sub_nonneg.mpr hab
  have hMass (t : ℝ) (ht : t < 0) (K : Set E) (hK : IsCompact K) :
      ∃ C : ℝ≥0, ∀ j, Q j t K ≤ C := by
    obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : E)
    refine ⟨Real.toNNReal (D * Real.pi * R ^ 2), fun j ↦ ?_⟩
    change Q j t K ≤ ENNReal.ofReal (D * Real.pi * R ^ 2)
    apply (measure_mono hKR).trans
    simp only [Q, parabolicAreaFlowRescale, parabolicAreaRescale_ball y 0 (hpos j)]
    calc
      _ ≤ ENNReal.ofReal ((scales j)⁻¹ ^ 2) *
          ENNReal.ofReal (D * Real.pi * (scales j * R) ^ 2) :=
        mul_le_mul_right (harea _ (hclipI j ht) _ _ (mul_pos (hpos j) hR)) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        field_simp [(hpos j).ne']
  have hSlopeQ (ψ : C_c(E, ℝ)) (hψ : ContDiff ℝ 2 ψ) :
      ∃ L : ℝ, ∀ j (a b : ℝ), a < 0 → b < 0 → a ≤ b →
        (∫ x, ψ x ^ 2 ∂(Q j b)) - (∫ x, ψ x ^ 2 ∂(Q j a)) ≤ L * (b - a) := by
    obtain ⟨L, hL⟩ := hSlope ψ hψ
    refine ⟨L, fun j a b ha hb hab ↦ ?_⟩
    have hMono : clip j a ≤ clip j b := max_le_max_right _ hab
    exact (hL j _ _ (hclip j ha) (hclip j hb) hMono (hclipI j ha) (hclipI j hb)).trans
      (mul_le_mul_of_nonneg_left (hd j hab) L.property)
  obtain ⟨ν, φ, hφ, hn⟩ := exists_vague_subseq_at_all_negative_times_of_smooth_squaredCutoff_upperSlope
    Q hMass hSlopeQ
  have hevent (t : ℝ) (ht : t < 0) : ∀ᶠ j in atTop, clip j t = t := by
    filter_upwards [eventually_parabolicTime_mem_Ioo hpos hzero ht (half_pos hδ)] with j hj
    have hh := hj.1
    change s - δ / 2 < s + scales j ^ 2 * t at hh
    have hηle : η j ≤ t := (div_le_iff₀ (hp j)).mpr (by linarith)
    exact max_eq_left hηle
  have hlim (t : ℝ) (ht : t < 0) :
      VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y s (scales (φ j)) μ t)
        atTop (ν t) := by
    intro f hf hc
    have hEq : (fun j ↦ ∫ x, f x ∂(Q (φ j) t)) =ᶠ[atTop]
        fun j ↦ ∫ x, f x ∂(parabolicAreaFlowRescale y s (scales (φ j)) μ t) := by
      filter_upwards [hφ.tendsto_atTop.eventually (hevent t ht)] with j hj
      simp only [Q, hj]
    exact ((hn t ht).2 f hf hc).congr' hEq
  have hb : IsWeakAreaBlowupAt I μ y s ν := by
    refine ⟨scales ∘ φ, fun j ↦ hpos (φ j), hzero.comp hφ.tendsto_atTop, ?_⟩
    intro t ht
    have ht' : t < 0 := ht
    let : (ν t).Regular := (hn t ht').1
    have hTime := (eventually_parabolicTime_mem_Ioo hpos hzero ht' hδ).mono
      (fun _ h ↦ hwindow h)
    exact ⟨(hn t ht').1, inferInstance, hφ.tendsto_atTop.eventually hTime, hlim t ht'⟩
  exact ⟨ν, φ, hφ, hb, fun t ht ↦ ⟨hlim t ht, fun x r hr ↦ hb.area_ratio_le harea ht x hr⟩⟩

end LeanGeometry.Ilmanen1995

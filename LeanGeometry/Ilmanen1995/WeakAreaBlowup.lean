module

public import LeanGeometry.Ilmanen1995.ParabolicMeasure
public import LeanGeometry.Ilmanen1995.VagueConvergence
public import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Tactic.Ring

/-! # Weak blowups of surface area measures

Convergence is tested at every requested time slice using the same sequence
of positive zoom parameters. Brakke compactness and self-similarity are
separate conclusions, and do not enter the definition of the limit. -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
variable {ι : Type*}

/-- Vague convergence of measures, tested by compactly supported continuous
real functions. For locally finite measures on locally compact spaces these
tests are integrable. -/
@[expose] public def VagueMeasureTendsto
    (μ : ι → Measure X) (l : Filter ι) (ν : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun i ↦ ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν))

/-- Composing the indices with a convergent map preserves vague convergence. -/
public theorem VagueMeasureTendsto.comp {κ : Type*}
    {μ : ι → Measure X} {l : Filter ι} {ν : Measure X}
    (h : VagueMeasureTendsto μ l ν) {k : Filter κ} {g : κ → ι}
    (hg : Tendsto g k l) : VagueMeasureTendsto (μ ∘ g) k ν :=
  fun f hf hc ↦ (h f hf hc).comp hg

/-- Locally finite regular measures have unique vague limits. -/
public theorem VagueMeasureTendsto.unique [T2Space X] [LocallyCompactSpace X]
    [BorelSpace X] {μ : ι → Measure X} {l : Filter ι} [l.NeBot] {ν₁ ν₂ : Measure X}
    [ν₁.Regular] [ν₂.Regular]
    (h₁ : VagueMeasureTendsto μ l ν₁) (h₂ : VagueMeasureTendsto μ l ν₂) : ν₁ = ν₂ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact tendsto_nhds_unique (h₁ f f.continuous f.hasCompactSupport)
    (h₂ f f.continuous f.hasCompactSupport)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Translate original time by the base time, then scale time by the square
of the zoom parameter and area by its two-dimensional Jacobian. -/
@[expose] public noncomputable def parabolicAreaFlowRescale
    (y : E) (s scale : ℝ) (μ : ℝ → Measure E) (t : ℝ) : Measure E :=
  parabolicAreaRescale y scale (μ (s + scale ^ 2 * t))

/-- One sequence of zoom parameters converges to a family of
slices on the indicated time set. Each test time must eventually correspond
to a time in the source domain. Regularity and finite mass on compacts
describe the Radon limit slices. -/
@[expose] public def IsWeakAreaBlowupOn (I J : Set ℝ) (μ : ℝ → Measure E)
    (y : E) (s : ℝ) (ν : ℝ → Measure E) : Prop :=
  ∃ scales : ℕ → ℝ, (∀ j, 0 < scales j) ∧ Tendsto scales atTop (𝓝 0) ∧
    ∀ t ∈ J, (ν t).Regular ∧ IsFiniteMeasureOnCompacts (ν t) ∧
      (∀ᶠ j in atTop, s + scales j ^ 2 * t ∈ I) ∧
      VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y s (scales j) μ t) atTop (ν t)

/-- A weak area blowup at a terminal time uses every negative time slice. -/
@[expose] public def IsWeakAreaBlowupAt (I : Set ℝ) (μ : ℝ → Measure E)
    (y : E) (s : ℝ) (ν : ℝ → Measure E) : Prop :=
  IsWeakAreaBlowupOn I (Iio 0) μ y s ν

omit [BorelSpace E] in
/-- A limit over a larger time domain gives the same limit on any subset of
that domain, using the original sequence. -/
public theorem IsWeakAreaBlowupOn.mono_time {I J K : Set ℝ} {μ ν : ℝ → Measure E}
    {y : E} {s : ℝ} (h : IsWeakAreaBlowupOn I J μ y s ν) (hK : K ⊆ J) :
    IsWeakAreaBlowupOn I K μ y s ν := by
  obtain ⟨scales,hpos,hlim,hν⟩ := h
  exact ⟨scales,hpos,hlim,fun t ht ↦ hν t (hK ht)⟩

/-- At every earlier zoom time the rescaled original time eventually lies
in any preterminal window of positive width. -/
public theorem eventually_parabolicTime_mem_Ioo {scales : ℕ → ℝ}
    (hpos : ∀ j, 0 < scales j) (hlim : Tendsto scales atTop (𝓝 0))
    {s t δ : ℝ} (ht : t < 0) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, s + scales j ^ 2 * t ∈ Ioo (s-δ) s := by
  have hconv : Tendsto (fun j ↦ s + scales j ^ 2 * t) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds.add ((hlim.pow 2).mul_const t)
  filter_upwards [hconv.eventually (Ioi_mem_nhds (sub_lt_self s hδ))] with j hj
  exact ⟨hj, add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (pow_pos (hpos j) _) ht)⟩

/-- The spatial pushforward acts on a test by composition and multiplies
its integral by the squared spatial factor. -/
public theorem integral_parabolicAreaRescale (y : E) (scale : ℝ) (μ : Measure E)
    {f : E → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(parabolicAreaRescale y scale μ)) =
      scale⁻¹ ^ 2 * ∫ x, f (scale⁻¹ • (x-y)) ∂μ := by
  have hm : Measurable (fun x : E ↦ scale⁻¹ • (x-y)) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  rw [parabolicAreaRescale, integral_smul_measure,
    integral_map hm.aemeasurable hf.aestronglyMeasurable, ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul]

private noncomputable def parabolicAreaHomeomorph (y : E) (scale : ℝ) (hscale : scale ≠ 0) : E ≃ₜ E :=
  (Homeomorph.addRight (-y)).trans (Homeomorph.smulOfNeZero scale⁻¹ (inv_ne_zero hscale))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem parabolicAreaHomeomorph_apply (y : E) (scale : ℝ) (hscale : scale ≠ 0) :
    (fun x ↦ scale⁻¹ • (x-y)) = parabolicAreaHomeomorph y scale hscale := by
  funext x
  change scale⁻¹ • (x-y) = scale⁻¹ • (x + -y)
  rw [sub_eq_add_neg]

/-- Positive zoom is a proper homeomorphism on the spatial coordinate, so
it preserves local finiteness of the area measure. -/
public theorem isFiniteMeasureOnCompacts_parabolicAreaRescale (y : E)
    {scale : ℝ} (hscale : 0 < scale) (μ : Measure E) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (parabolicAreaRescale y scale μ) := by
  let e := parabolicAreaHomeomorph y scale hscale.ne'
  let : IsFiniteMeasureOnCompacts (μ.map e) := Measure.IsFiniteMeasureOnCompacts.map μ e
  rw [parabolicAreaRescale, parabolicAreaHomeomorph_apply y scale hscale.ne']
  exact IsFiniteMeasureOnCompacts.smul (μ.map e) ENNReal.ofReal_ne_top

/-- A positive zoom transports the Radon regularity of its source slice. -/
public theorem regular_parabolicAreaRescale (y : E) {scale : ℝ} (hscale : 0 < scale)
    (μ : Measure E) [μ.Regular] : (parabolicAreaRescale y scale μ).Regular := by
  let e := parabolicAreaHomeomorph y scale hscale.ne'
  let : (μ.map e).Regular := Measure.Regular.map e
  rw [parabolicAreaRescale, parabolicAreaHomeomorph_apply y scale hscale.ne']
  exact Measure.Regular.smul ENNReal.ofReal_ne_top

/-- At a fixed positive scale the zoom operation is continuous for the
compactly supported test-function convergence used in a blowup. -/
public theorem VagueMeasureTendsto.parabolicAreaRescale {μ : ι → Measure E}
    {l : Filter ι} {ν : Measure E} (h : VagueMeasureTendsto μ l ν)
    (y : E) {scale : ℝ} (hscale : 0 < scale) :
    VagueMeasureTendsto (fun i ↦ parabolicAreaRescale y scale (μ i)) l
      (parabolicAreaRescale y scale ν) := by
  intro f hf hfs
  simp_rw [integral_parabolicAreaRescale _ _ _ hf]
  let e := parabolicAreaHomeomorph y scale hscale.ne'
  simp_rw [show ∀ x, scale⁻¹ • (x-y) = e x from
    congrFun (parabolicAreaHomeomorph_apply y scale hscale.ne')]
  exact (h (f ∘ e) (hf.comp e.continuous) (hfs.comp_homeomorph e)).const_mul _

/-- Rescaling about the origin after zooming about the base point multiplies
the two zoom parameters. -/
public theorem parabolicAreaRescale_zero_comp (y : E) (a b : ℝ) (μ : Measure E) :
    parabolicAreaRescale 0 b (parabolicAreaRescale y a μ) =
      parabolicAreaRescale y (a*b) μ := by
  have ha : Measurable (fun x : E ↦ a⁻¹ • (x-y)) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have hb : Measurable (fun x : E ↦ b⁻¹ • x) := (continuous_const.smul continuous_id).measurable
  have hp : (fun x : E ↦ b⁻¹ • x) ∘ (fun x ↦ a⁻¹ • (x-y)) =
      fun x ↦ (a*b)⁻¹ • (x-y) := by
    funext x
    simp [Function.comp_apply, smul_smul, mul_inv_rev]
  rw [parabolicAreaRescale_zero]
  simp only [dilateAreaMeasure, parabolicAreaRescale,
    Measure.map_smul _ hb.aemeasurable, Measure.map_map hb ha, hp, smul_smul,
    ← ENNReal.ofReal_mul (sq_nonneg b⁻¹), mul_inv_rev, mul_pow]

/-- Spatial and temporal zoom commute with fixed recentering in the same
way as the setwise parabolic rescalings in the paper. -/
public theorem parabolicAreaFlowRescale_zero_comp (y : E) (s a b : ℝ)
    (μ : ℝ → Measure E) (t : ℝ) :
    parabolicAreaFlowRescale 0 0 b (parabolicAreaFlowRescale y s a μ) t =
      parabolicAreaFlowRescale y s (a*b) μ t := by
  simp only [parabolicAreaFlowRescale, zero_add, parabolicAreaRescale_zero_comp]
  rw [mul_pow, mul_assoc]

/-- Zooming a weak blowup again yields a weak blowup of the original
family at the same base point and time. The new limit uses scales
`scales j * b`. Equality with the old limit requires a separate argument. -/
public theorem IsWeakAreaBlowupAt.rescale {I : Set ℝ} {μ ν : ℝ → Measure E}
    {y : E} {s : ℝ} (h : IsWeakAreaBlowupAt I μ y s ν) {b : ℝ} (hb : 0 < b) :
    IsWeakAreaBlowupAt I μ y s (parabolicAreaFlowRescale 0 0 b ν) := by
  obtain ⟨scales,hpositive,hzero,hν⟩ := h
  refine ⟨fun j ↦ scales j*b, fun j ↦ mul_pos (hpositive j) hb,
    by simpa only [zero_mul] using hzero.mul_const b, ?_⟩
  intro t ht
  have htime : b ^ 2 * t ∈ Iio 0 := mul_neg_of_pos_of_neg (pow_pos hb 2) ht
  obtain ⟨hregular,hfinite,hI,hconv⟩ := hν _ htime
  let := hregular
  let := hfinite
  have hfn : IsFiniteMeasureOnCompacts (parabolicAreaFlowRescale 0 0 b ν t) := by
    simpa only [parabolicAreaFlowRescale,zero_add] using
      isFiniteMeasureOnCompacts_parabolicAreaRescale 0 hb (ν (b ^ 2 * t))
  have hreg : (parabolicAreaFlowRescale 0 0 b ν t).Regular := by
    simpa only [parabolicAreaFlowRescale,zero_add] using
      regular_parabolicAreaRescale 0 hb (ν (b ^ 2 * t))
  refine ⟨hreg, hfn, ?_, ?_⟩
  · simpa only [mul_pow,mul_assoc] using hI
  · have hc := hconv.parabolicAreaRescale 0 hb
    simpa only [parabolicAreaFlowRescale, zero_add, parabolicAreaRescale_zero_comp,
      mul_pow, mul_assoc] using hc

/-- Exact role of the open physical ball in the rescaled area measure. -/
public theorem parabolicAreaRescale_ball (y x : E) {scale : ℝ} (hs : 0 < scale)
    (μ : Measure E) (r : ℝ) :
    parabolicAreaRescale y scale μ (Metric.ball x r) =
      ENNReal.ofReal (scale⁻¹ ^ 2) * μ (Metric.ball (y + scale • x) (scale*r)) := by
  rw [parabolicAreaRescale_apply y scale hs μ Metric.isOpen_ball.measurableSet]
  have hDist (z : E) : dist (y + scale • z) (y + scale • x) = scale * dist z x := by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs]
  congr 2
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact Metric.mem_ball.mpr (hDist z ▸ mul_lt_mul_of_pos_left (Metric.mem_ball.mp hz) hs)
  · intro hw
    let z := scale⁻¹ • (w-y)
    have hz : y + scale • z = w := by
      dsimp [z]
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_comm, sub_add_cancel]
    refine ⟨z, Metric.mem_ball.mpr ?_, hz⟩
    apply lt_of_mul_lt_mul_left _ hs.le
    rwa [← hDist, hz]

/-- A uniform quadratic area bound at source times passes to each time
slice of every weak blowup. The bound ranges over all centers since the
physical center of the zoomed ball depends on the sequence index. -/
public theorem IsWeakAreaBlowupOn.area_ratio_le [LocallyCompactSpace E]
    {I J : Set ℝ} {μ ν : ℝ → Measure E} {y : E} {s D : ℝ}
    (h : IsWeakAreaBlowupOn I J μ y s ν)
    (hμ : ∀ u ∈ I, ∀ x : E, ∀ r > 0,
      μ u (Metric.ball x r) ≤ ENNReal.ofReal (D * Real.pi * r^2))
    {t : ℝ} (ht : t ∈ J) (x : E) {r : ℝ} (hr : 0 < r) :
    ν t (Metric.ball x r) ≤ ENNReal.ofReal (D * Real.pi * r^2) := by
  obtain ⟨scales,hpos,_,hν⟩ := h
  obtain ⟨hreg,hfinite,hI,hconv⟩ := hν t ht
  let := hreg
  let := hfinite
  apply measure_open_le_of_vague_tendsto hconv Metric.isOpen_ball
  filter_upwards [hI] with j hj
  rw [parabolicAreaFlowRescale,parabolicAreaRescale_ball y x (hpos j)]
  calc
    _ ≤ ENNReal.ofReal ((scales j)⁻¹ ^ 2) *
        ENNReal.ofReal (D * Real.pi * (scales j*r)^2) :=
      mul_le_mul_right (hμ _ hj _ _ (mul_pos (hpos j) hr)) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp [ne_of_gt (hpos j)]

/-- If the weak blowup is unique at the base point as a family on negative
times, changing its zoom leaves all of its slices invariant. This is a
sufficient uniqueness criterion for self-similarity, separate from
Ilmanen's Brakke-flow proof of self-similarity. -/
public theorem IsWeakAreaBlowupAt.selfSimilar_of_unique
    {I : Set ℝ} {μ ν : ℝ → Measure E} {y : E} {s : ℝ}
    (h : IsWeakAreaBlowupAt I μ y s ν)
    (hUnique : ∀ ω, IsWeakAreaBlowupAt I μ y s ω → ∀ t < 0, ω t = ν t) :
    ∀ t < 0, ∀ b > 0, ν t = parabolicAreaRescale 0 b (ν (b ^ 2 * t)) := by
  intro t ht b hb
  have heq := hUnique _ (h.rescale hb) t ht
  simpa only [parabolicAreaFlowRescale,zero_add] using heq.symm

end LeanGeometry.Ilmanen1995

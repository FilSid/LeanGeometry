module

public import LeanGeometry.Ilmanen1995.GaussianBlowupDensity
public import LeanGeometry.Ilmanen1995.GaussianAreaDensity
public import LeanGeometry.Ilmanen1995.SpatialShrinkerEvolution
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Measurable dilation flow and pointwise density comparison -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A full spatial area density at any negative-time support point
is bounded by the common terminal density, including at concentration
points. -/
public theorem HasGaussianBlowupDensity.density_le
    {m ν : ℝ → Measure E} {y : E} {T d : ℝ}
    (h : HasGaussianBlowupDensity m y T ν d)
    {t : ℝ} (ht : t < 0) (x : E) {C : ℝ} (hC : 0 ≤ C)
    (hArea : ∀ r > 0, ν t (Metric.ball x r) ≤ ENNReal.ofReal (C*r^2))
    {θ : ℝ} (hθ : Tendsto (fun s : ℝ ↦ (ν t).real (Metric.ball x s)/(Real.pi*s^2))
      (𝓝[>] 0) (𝓝 θ)) : θ ≤ d := by
  apply le_of_tendsto (tendsto_surfaceGaussianMass_of_area_density _ x t hC hArea hθ)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ((h.2 t ht).2 x _ (lt_add_of_pos_right t (sq_pos_of_pos hr))).2

/-- The negative-time family of area measures is measurable with
respect to evaluation on arbitrary Borel sets. -/
public theorem HasRectifiableShrinkerEvolution.measurable_area
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ}
    {P : ℝ → E → SurfacePlane E} (h : HasRectifiableShrinkerEvolution W ν θ P) :
    Measurable (fun t : Iio (0:ℝ) ↦ ν t) := by
  let μ := ν (-1)
  have hμ : μ = surfaceVarifoldMass W := by
    have h₁ := (h.2 (-1) (by norm_num)).2.1.symm
    rw [surfaceVarifoldMass_weakShrinkerDilatedVarifold] at h₁
    simpa [dilateAreaMeasure] using h₁
  let : μ.Regular := (h.2 (-1) (by norm_num)).1
  let a (t : Iio (0:ℝ)) := Real.sqrt (-t.val)
  have ha : Continuous a := (continuous_subtype_val.neg).sqrt
  have he (t : Iio (0:ℝ)) : ν t = dilateAreaMeasure (a t) μ := by
    rw [hμ,← surfaceVarifoldMass_weakShrinkerDilatedVarifold]
    exact (h.2 t t.property).2.1.symm
  apply Measure.measurable_of_measurable_coe
  intro U hU
  have hMap (t : Iio (0:ℝ)) := Measure.map_apply (μ := μ)
    (show Measurable (fun x : E ↦ a t • x) from (continuous_const.smul continuous_id).measurable) hU
  simp_rw [he,dilateAreaMeasure,smul_apply,smul_eq_mul,hMap]
  have hG : Measurable (fun z : Iio (0:ℝ) × E ↦ a z.1 • z.2) :=
    ((ha.comp continuous_fst).smul continuous_snd).measurable
  exact ((ha.pow 2).measurable.ennreal_ofReal).mul (measurable_measure_prodMk_left (ν := μ) (hG hU))

/-- Invariance under every further parabolic zoom of the limiting
flow, without a uniqueness hypothesis for blowups of the source. -/
public theorem HasRectifiableShrinkerEvolution.selfSimilar
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ}
    {P : ℝ → E → SurfacePlane E} (h : HasRectifiableShrinkerEvolution W ν θ P)
    {t k : ℝ} (ht : t < 0) (hk : 0 < k) : ν t = parabolicAreaFlowRescale 0 0 k ν t := by
  unfold parabolicAreaFlowRescale
  rw [zero_add,parabolicAreaRescale_zero,← (h.2 t ht).2.1,
    ← (h.2 _ (mul_neg_of_pos_of_neg (sq_pos_of_pos hk) ht)).2.1,
    surfaceVarifoldMass_weakShrinkerDilatedVarifold,surfaceVarifoldMass_weakShrinkerDilatedVarifold,
    dilateAreaMeasure_dilateAreaMeasure,← mul_neg,Real.sqrt_mul (sq_nonneg k),Real.sqrt_sq hk.le,
    inv_mul_cancel_left₀ hk.ne']

end LeanGeometry.Ilmanen1995

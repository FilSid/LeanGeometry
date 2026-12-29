module

public import LeanGeometry.Bridges.Kahler.ConeVolume
public import LeanGeometry.Geometry.Kahler.FiberVarianceField
public import LeanGeometry.Geometry.Kahler.FiberVarianceDivergence
import LeanGeometry.Bridges.Kahler.GradientDivergence
import LeanGeometry.Geometry.Riemannian.Divergence
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Weighted divergence for compactly supported complex fields

The metric is used to apply the real divergence theorem. Multiplying
the field by the ratio of the given volume to the metric volume produces
the weighted complex divergence for the given density.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Integration
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open scoped Manifold ContDiff Topology ComplexOrder

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n

/-- The complex divergence in a distinguished chart at each point. -/
@[expose] noncomputable def fiberDivergenceOn (Ω : PositiveVolume n X)
    (Z : Chart n X → V → V) (x : X) : ℂ :=
  let e := achart V x
  fiberDivergence (Real.log ∘ Ω.density e) (Z e) (e.val x)

namespace IsPositiveForm

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] in
private theorem rotated_smooth {Z : Chart n X → V → V} (hZ : IsSmoothChartField Z) :
    IsSmoothChartField (fun e ↦ (-Complex.I) • Z e) where
  smooth e z hz := contDiffAt_const.smul (hZ.smooth e z hz)
  change e q z hz hx := by rw [Pi.smul_apply, map_smul, hZ.change e q z hz hx, Pi.smul_apply]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] in
private theorem rotated_re (Ω : PositiveVolume n X) {Z : Chart n X → V → V}
    (hZ : IsSmoothChartField Z) (x : X) :
    (fiberDivergenceOn Ω (fun e ↦ (-Complex.I) • Z e) x).re = (fiberDivergenceOn Ω Z x).im := by
  let e := achart V x
  have hz := e.val.map_source (mem_chart_source V x)
  rw [fiberDivergenceOn, fiberDivergenceOn, fiberDivergence_smul _
    ((hZ.smooth e _ hz).differentiableAt (by simp))]
  simp [Complex.mul_re, e]

private theorem weighted_divergence (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    {Z : Chart n X → V → V} (hZ : IsSmoothChartField Z) (x : X) :
    let e := achart V x
    let s := volumeLogRatio Ω hw.volume
    Local.Formula.divergenceG (realMetricOfPositive w hw) (hZ.reweight s).sectionOfField x =
      Real.exp (s x) * (2 * (fiberDivergence (Real.log ∘ Ω.density e) (Z e) (e.val x)).re) := by
  intro e s
  let q := euclideanModelEquiv n
  let z := e.val x
  let L := Real.log ∘ Ω.density e
  let H := Real.log ∘ hw.volume.density e
  let D (y : V) := Real.exp (L y - H y)
  let U := D • Z e
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hz : z ∈ e.val.target := e.val.map_source hx
  have hs (y : V) (hy : y ∈ e.val.target) : s (e.val.symm y) = L y - H y :=
    logDensityDiff_chart Ω hw.volume e hy
  have he : fieldInChart x (hZ.reweight s).sectionOfField =ᶠ[𝓝 (q z)] q ∘ U ∘ q.symm := by
    refine ((hZ.reweight s).sectionOfField_model_germ x hz).trans ?_
    filter_upwards [q.symm.continuous.continuousAt.eventually
      (e.val.open_target.eventually_mem (by rwa [q.symm_apply_apply]))] with y hy
    change q (Real.exp (s (e.val.symm (q.symm y))) • Z e (q.symm y)) = q (D _ • Z e _)
    rw [hs _ hy]
  have hH : (fun y ↦ Real.log (metricMatrix w e y).det.re) =ᶠ[𝓝 z] H :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦
      congrArg Real.log (hw.volume_apply e hy).symm
  have heq : D z = Real.exp (s x) := by
    have h := hs z hz
    rw [show e.val.symm z = x from e.val.left_inv hx] at h
    exact congrArg Real.exp h.symm
  rw [divergenceG_eq_trace_add_log_density, show extChartAt J x x = q z by rfl,
    he.fderiv_eq, he.self_of_nhds, trace_fderiv_conj, Function.comp_apply,
    Function.comp_apply, q.symm_apply_apply, ← heq]
  have hd := q.comp_right_fderiv
    (f := fun y ↦ Real.log (chartDensityOnE (realMetricOfPositive w hw) x y)) (x := z)
  have ht := scaled_fiberDivergence_real ((volume_log_smooth Ω e hz).differentiableAt (by simp))
    ((volume_log_smooth hw.volume e hz).differentiableAt (by simp))
    ((hZ.smooth e z hz).differentiableAt (by simp))
  refine Eq.trans ?_ ht
  change _ + _ = _ + fderiv ℝ H z (U z)
  rw [← hH.fderiv_eq, ← hw.fderiv_log_chartDensityOnE x hz]
  exact congrArg (fun A : V →L[ℝ] ℝ ↦
    LinearMap.trace ℝ V (fderiv ℝ U z).toLinearMap + A (U z)) hd.symm

/-- Smoothness of the real part follows by expressing it via the
Riemannian divergence of the field multiplied by the volume ratio. -/
private theorem smooth_fiberDivergence_re [T2Space X]
    (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    {Z : Chart n X → V → V} (hZ : IsSmoothChartField Z) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ (fun x ↦
      let e := achart V x
      (fiberDivergence (Real.log ∘ Ω.density e) (Z e) (e.val x)).re) := by
  let s := volumeLogRatio Ω hw.volume
  let d := Local.Formula.divergenceG (realMetricOfPositive w hw)
    (hZ.reweight s).sectionOfField
  have hd : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ d := by
    have h : ContMDiff J 𝓘(ℝ) ∞ d := Local.divergence_g_contMDiff _ _
    rwa [realEuclideanModel, ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left] at h
  have h : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ (fun x ↦ Real.exp (-s x) * d x * (2 : ℝ)⁻¹) :=
    ((Real.contDiff_exp.comp_contMDiff s.contMDiff.neg).mul hd).mul contMDiff_const
  refine h.congr ?_
  intro x
  have he := hw.weighted_divergence Ω hZ x
  change d x = Real.exp (s x) * _ at he
  dsimp only
  rw [he, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  ring

/-- Both real components of a smooth field's weighted complex
divergence are smooth. Rotation by −i gives the imaginary component. -/
theorem smooth_fiberDivergence [T2Space X] (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    {Z : Chart n X → V → V} (hZ : IsSmoothChartField Z) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fiberDivergenceOn Ω Z) := by
  have hr : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ (fun x ↦ (fiberDivergenceOn Ω Z x).re) :=
    hw.smooth_fiberDivergence_re Ω hZ
  have hi : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ (fun x ↦ (fiberDivergenceOn Ω Z x).im) :=
    (hw.smooth_fiberDivergence_re Ω (rotated_smooth hZ)).congr fun x ↦ (rotated_re Ω hZ x).symm
  refine ((Complex.ofRealCLM.contDiff.comp_contMDiff hr).add
    ((Complex.I • Complex.ofRealCLM).contDiff.comp_contMDiff hi)).congr fun x ↦ ?_
  change fiberDivergenceOn Ω Z x = ((fiberDivergenceOn Ω Z x).re : ℂ) +
    Complex.I * ((fiberDivergenceOn Ω Z x).im : ℂ)
  rw [mul_comm, Complex.re_add_im]

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem measurable_weight (hw : IsPositiveForm w) (Ω : PositiveVolume n X) :
    Measurable (fun x ↦ ENNReal.ofReal (Real.exp (volumeLogRatio Ω hw.volume x))) :=
  (volumeLogRatio Ω hw.volume).contMDiff.continuous.rexp.measurable.ennreal_ofReal

variable [T2Space X]

theorem measureOfVolume_finite [CompactSpace X] (hw : IsPositiveForm w) (Ω : PositiveVolume n X) :
    IsFiniteMeasure (hw.measureOfVolume Ω) := by
  let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have h := (volumeLogRatio Ω hw.volume).contMDiff.continuous.rexp
  apply isFiniteMeasure_withDensity
  apply (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mpr
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section
variable [SigmaCompactSpace X]

theorem measureOfVolume_isOpenPosMeasure_of_sigmaCompact (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) :
    (hw.measureOfVolume Ω).IsOpenPosMeasure := by
  let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have h : μ ≪ hw.measureOfVolume Ω := by
    apply withDensity_absolutelyContinuous' (hw.measurable_weight Ω).aemeasurable
    exact Eventually.of_forall fun _ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  exact h.isOpenPosMeasure

/-- The real part of the complex divergence integrates to zero in the
volume defining its weight. -/
private theorem integral_fiberDivergence_re_of_support_subset
    (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    {Z : Chart n X → V → V} (hZ : IsSmoothChartField Z)
    {K : Set X} (hK : IsCompact K)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∉ K → Z e z = 0) :
    (∫ x, let e := achart V x
          (fiberDivergence (Real.log ∘ Ω.density e) (Z e) (e.val x)).re
      ∂(hw.measureOfVolume Ω)) = 0 := by
  apply (mul_eq_zero_iff_left (two_ne_zero : (2 : ℝ) ≠ 0)).mp
  rw [← integral_const_mul, measureOfVolume,
    integral_withDensity_eq_integral_toReal_smul (hw.measurable_weight Ω)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  let Y := (hZ.reweight (volumeLogRatio Ω hw.volume)).sectionOfField
  have hY : HasCompactSupport Y := by
    refine HasCompactSupport.of_support_subset_isCompact hK ?_
    intro x hx
    by_contra h
    apply hx
    let e := achart V x
    have he : x ∈ e.val.source := mem_chart_source V x
    have hz := hs e _ (e.val.map_source he) (by rwa [e.val.left_inv he])
    dsimp only [Y]
    rw [IsSmoothChartField.sectionOfField_apply]
    change euclideanModelEquiv n (Real.exp _ • Z e (e.val x)) = 0
    rw [hz, smul_zero, map_zero]
  refine Eq.trans (integral_congr_ae ?_) (Global.integral_divergence_eq_zero_of_hasCompactSupport
    (realMetricOfPositive w hw) Y hY)
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  exact (hw.weighted_divergence Ω hZ x).symm

/-- Compact support of a chart field yields an integrable divergence with zero integral.
Local finiteness suffices for the support estimate. -/
theorem integral_fiberDivergence_of_support_subset (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsLocallyFiniteMeasure (hw.measureOfVolume Ω)]
    {Z : Chart n X → V → V} (hZ : IsSmoothChartField Z)
    {K : Set X} (hK : IsCompact K)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∉ K → Z e z = 0) :
    Integrable (fiberDivergenceOn Ω Z) (hw.measureOfVolume Ω) ∧
      (∫ x, fiberDivergenceOn Ω Z x ∂(hw.measureOfVolume Ω)) = 0 := by
  have hc : HasCompactSupport (fiberDivergenceOn Ω Z) := by
    refine HasCompactSupport.of_support_subset_isCompact hK ?_
    intro x hx
    by_contra hn
    apply hx
    let e := achart V x
    have he : x ∈ e.val.source := mem_chart_source V x
    have hz := e.val.map_source he
    have h : Z e =ᶠ[𝓝 (e.val x)] 0 := by
      filter_upwards [e.val.open_target.eventually_mem hz,
        (e.val.continuousAt_symm hz).eventually (hK.isClosed.isOpen_compl.eventually_mem
          (show e.val.symm (e.val x) ∈ Kᶜ by rwa [e.val.left_inv he]))] with y hy hy'
      exact hs e _ hy hy'
    change fiberDivergence _ (Z e) (e.val x) = 0
    simp [fiberDivergence, wirtinger, h.fderiv_eq (𝕜 := ℝ), h.self_of_nhds]
  have hi := (hw.smooth_fiberDivergence Ω hZ).continuous.integrable_of_hasCompactSupport
    (μ := hw.measureOfVolume Ω) hc
  refine ⟨hi, Complex.ext ?_ ?_⟩
  · exact (integral_re hi).symm.trans
      (hw.integral_fiberDivergence_re_of_support_subset Ω hZ hK hs)
  · refine (integral_im hi).symm.trans ((integral_congr_ae ?_).trans
      (hw.integral_fiberDivergence_re_of_support_subset Ω (rotated_smooth hZ) hK ?_))
    · exact Eventually.of_forall fun x ↦ (rotated_re Ω hZ x).symm
    · intro e z hz hx
      rw [Pi.smul_apply, hs e _ hz hx, smul_zero]

end

variable [CompactSpace X]

theorem measureOfVolume_isOpenPosMeasure (hw : IsPositiveForm w) (Ω : PositiveVolume n X) :
    (hw.measureOfVolume Ω).IsOpenPosMeasure :=
  hw.measureOfVolume_isOpenPosMeasure_of_sigmaCompact Ω

/-- The real part of the complex divergence integrates to zero in the
volume defining its weight. -/
theorem integral_fiberDivergence_re (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    {Z : Chart n X → V → V} (hZ : IsSmoothChartField Z) :
    (∫ x, let e := achart V x
          (fiberDivergence (Real.log ∘ Ω.density e) (Z e) (e.val x)).re
      ∂(hw.measureOfVolume Ω)) = 0 :=
  hw.integral_fiberDivergence_re_of_support_subset Ω hZ isCompact_univ
    (fun _ _ _ hx ↦ (hx trivial).elim)

/-- Complex Stokes formula for the weight of an arbitrary positive volume. -/
theorem integral_fiberDivergence (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    {Z : Chart n X → V → V} (hZ : IsSmoothChartField Z) :
    (∫ x, fiberDivergenceOn Ω Z x ∂(hw.measureOfVolume Ω)) = 0 := by
  let := hw.measureOfVolume_finite Ω
  exact (hw.integral_fiberDivergence_of_support_subset Ω hZ isCompact_univ
    (fun _ _ _ hx ↦ (hx trivial).elim)).2

end IsPositiveForm
end LeanGeometry.Kahler

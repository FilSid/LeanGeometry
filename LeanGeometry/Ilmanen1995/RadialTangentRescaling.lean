module

public import LeanGeometry.Ilmanen1995.MarkedPlaneRescaling
public import LeanGeometry.Ilmanen1995.IntegralFlatTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Stability of spatial tangents and radial alignment under centered zooms -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Null sets in both directions of the centered spatial dilation. -/
public theorem ae_parabolicSurfaceVarifoldRescale_zero_iff
    {V : Measure (SurfaceVarifoldPoint E)} {p : SurfaceVarifoldPoint E → Prop}
    {a : ℝ} (ha : 0 < a) :
    (∀ᵐ q ∂parabolicSurfaceVarifoldRescale 0 a V, p q) ↔
      ∀ᵐ q ∂V, p (a⁻¹ • q.1,q.2) := by
  let f (q : SurfaceVarifoldPoint E) := (a⁻¹ • q.1,q.2)
  have hf : MeasurableEmbedding f :=
    ((Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')).prodCongr
      (Homeomorph.refl (SurfacePlane E))).measurableEmbedding
  simp only [parabolicSurfaceVarifoldRescale,sub_zero]
  change (∀ᵐ q ∂(ENNReal.ofReal (a⁻¹ ^ 2) • V.map f), p q) ↔ _
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)),
    hf.ae_map_iff]

/-- Radial alignment and absence of sphere mass, including at radius zero,
pass to every positive centered zoom. -/
public theorem radial_parabolicSurfaceVarifoldRescale_zero
    {V : Measure (SurfaceVarifoldPoint E)} (hrad : ∀ᵐ q ∂V, q.2.val q.1 = q.1)
    (hs : ∀ R : ℝ, 0 ≤ R → surfaceVarifoldMass V (Metric.sphere 0 R) = 0)
    {a : ℝ} (ha : 0 < a) :
    let U := parabolicSurfaceVarifoldRescale 0 a V
    (∀ᵐ q ∂U, q.2.val q.1 = q.1) ∧
      (∀ R : ℝ, 0 ≤ R → surfaceVarifoldMass U (Metric.sphere 0 R) = 0) := by
  intro U
  constructor
  · apply (ae_parabolicSurfaceVarifoldRescale_zero_iff ha).mpr
    filter_upwards [hrad] with q hq
    exact (map_smul q.2.val _ _).trans (congrArg (a⁻¹ • ·) hq)
  intro R hR
  have h := hs (a*R) (mul_nonneg ha.le hR)
  rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale,parabolicAreaRescale_zero,dilateAreaMeasure,
    smul_apply,smul_eq_mul,Measure.map_apply
      (show Measurable (fun z : E ↦ a⁻¹ • z) from measurable_const.smul measurable_id)
      Metric.isClosed_sphere.measurableSet]
  have hpre : (fun z : E ↦ a⁻¹ • z) ⁻¹' Metric.sphere 0 R = Metric.sphere 0 (a*R) := by
    ext z
    simp [norm_smul,Real.norm_of_nonneg ha.le,← div_eq_inv_mul,div_eq_iff ha.ne',mul_comm R]
  rw [hpre,h,mul_zero]

variable {ι : Type*} {l : Filter ι}

/-- Positive centered zooms of a spatial tangent are spatial tangents
of the same measure at the same point, with rescaled radii. -/
public theorem rescaled_spatial_tangent
    {W V : Measure (SurfaceVarifoldPoint E)}
    {x : E} {r : ι → ℝ} (hr : Tendsto r l (𝓝[>] 0))
    (ht : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r i) W) l V)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i ↦ r i * a) l (𝓝[>] 0) ∧
    VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r i * a) W) l
      (parabolicSurfaceVarifoldRescale 0 a V) := by
  constructor
  · apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (hr.mono_right nhdsWithin_le_nhds).mul_const a
    filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi using mul_pos hi ha
  · simpa only [parabolicSurfaceVarifoldRescale_zero_comp] using
      ht.parabolicSurfaceVarifoldRescale 0 ha

end LeanGeometry.Ilmanen1995

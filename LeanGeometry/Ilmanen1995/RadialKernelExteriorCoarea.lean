module

public import LeanGeometry.Ilmanen1995.RegularBallKernelArclength
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Physical coarea on all radii above the unit cutoff -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)

/-- The common physical-radius coarea kernel with the unit interior
discarded. On each exterior level this is precisely the existing slice. -/
@[expose] public noncomputable def RadialCoareaKernel.exteriorSlice (u : ℝ) : Measure M :=
  if 1 < u then K.slice u else 0

/-- The exterior Jacobian is the radial gradient norm for physical
radius greater than one and vanishes on the other material points. -/
@[expose] public noncomputable def RadialCoareaKernel.exteriorJacobian : M → ℝ≥0∞ :=
  ((fun x ↦ ‖S.position x-y‖) ⁻¹' Ioi 1).indicator
    (fun x ↦ ENNReal.ofReal ‖K.gradient x‖)

/-- The unit-scale smooth coordinate and physical radius have the
same open exterior of radius one. -/
public theorem radialSmoothCoordinate_unit_exterior_eq :
    S.radialSmoothCoordinate y 1 ⁻¹' Ioi 1 = (fun x ↦ ‖S.position x-y‖) ⁻¹' Ioi 1 := by
  ext x
  change 1 < smoothAnnularRadius ((1 : ℝ)⁻¹ • (S.position x-y)) ↔ 1 < ‖S.position x-y‖
  simp only [inv_one,one_smul]
  rw [← not_le,← not_le,smoothAnnularRadius_le_iff _ le_rfl]

/-- Every exterior kernel measure is supported on its literal physical
radius. Non-exterior radii contribute the zero measure. -/
public theorem RadialCoareaKernel.exteriorSlice_support (u : ℝ) :
    (K.exteriorSlice u).restrict ((fun x ↦ ‖S.position x-y‖) ⁻¹' {u}) = K.exteriorSlice u := by
  by_cases hu : 1 < u
  · have hf := S.radialSmoothCoordinate_fiber_eq_materialSphere y zero_lt_one hu
    have hρ : (fun x ↦ ‖S.position x-y‖) ⁻¹' {u} = S.position ⁻¹' Metric.sphere y (1*u) := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,Metric.mem_sphere,dist_eq_norm,one_mul]
    rw [RadialCoareaKernel.exteriorSlice,ite_eq_left hu,hρ,← hf,K.slice_support]
  · simp [RadialCoareaKernel.exteriorSlice,hu]

variable [BorelSpace M]

/-- The unit-scale exterior Jacobian is measurable on the material. -/
public theorem RadialCoareaKernel.measurable_exteriorJacobian :
    Measurable K.exteriorJacobian := by
  have hρ : Continuous (fun x ↦ ‖S.position x-y‖) := (S.proper.continuous.sub continuous_const).norm
  exact K.continuous_gradient.norm.measurable.ennreal_ofReal.indicator (hρ.measurable measurableSet_Ioi)

/-- The exterior Jacobian and exterior slices satisfy the usual
physical coarea identity on the original Gram measure. This gives all
the support and measure data needed by the weighted cutoff coarea. -/
public theorem RadialCoareaKernel.exteriorSlice_coarea
    (w : M → ℝ≥0∞) (hw : Measurable w) :
    Measurable (fun u ↦ ∫⁻ x, w x ∂K.exteriorSlice u) ∧
      (∫⁻ x, w x * K.exteriorJacobian x ∂S.area) =
        ∫⁻ u : ℝ, ∫⁻ x, w x ∂K.exteriorSlice u := by
  let f := S.radialSmoothCoordinate y 1
  let A := f ⁻¹' Ioi 1
  let wA := A.indicator w
  have hf : Continuous f := (contDiff_smoothAnnularRadius (n := 1)).continuous.comp
    (continuous_const.smul (S.proper.continuous.sub continuous_const))
  have hA : MeasurableSet A := hf.measurable measurableSet_Ioi
  have hwA : Measurable wA := hw.indicator hA
  have hFiber (u : ℝ) :
      (∫⁻ x, wA x ∂K.slice u) = ∫⁻ x, w x ∂K.exteriorSlice u := by
    have hs : ∀ᵐ x ∂K.slice u, f x = u := by
      rw [← K.slice_support u]
      exact ae_restrict_mem (hf.measurable (measurableSet_singleton _))
    by_cases hu : 1 < u
    · rw [RadialCoareaKernel.exteriorSlice,ite_eq_left hu]
      apply lintegral_congr_ae
      filter_upwards [hs] with x hx
      apply indicator_of_mem
      change 1 < f x
      rwa [hx]
    · rw [RadialCoareaKernel.exteriorSlice,ite_eq_right hu,lintegral_zero_measure]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hs] with x hx
      exact indicator_of_notMem (show x ∉ A from fun hm ↦ hu (hx ▸ hm)) _
  obtain ⟨hM,hC⟩ := K.coarea wA hwA
  refine ⟨(funext hFiber) ▸ hM,?_⟩
  simp only [inv_one,one_pow,ENNReal.ofReal_one,one_smul] at hC
  calc
    _ = ∫⁻ x, wA x * ENNReal.ofReal ‖K.gradient x‖ ∂S.area := by
      apply lintegral_congr
      intro x
      have hJ : K.exteriorJacobian x = A.indicator (fun x ↦ ENNReal.ofReal ‖K.gradient x‖) x := by
        unfold RadialCoareaKernel.exteriorJacobian A f
        rw [radialSmoothCoordinate_unit_exterior_eq]
      rw [hJ]
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx,show wA x = w x from indicator_of_mem hx w]
      · rw [indicator_of_notMem hx,show wA x = 0 from indicator_of_notMem hx w,mul_zero,zero_mul]
    _ = ∫⁻ u : ℝ, ∫⁻ x, wA x ∂K.slice u := hC
    _ = _ := lintegral_congr hFiber

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

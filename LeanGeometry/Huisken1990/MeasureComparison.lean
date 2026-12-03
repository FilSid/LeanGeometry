module

public import LeanGeometry.Huisken1990.InducedMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Comparing induced areas on the material space

For Huisken's Gaussian integrals (1990, pp. 288–289), both induced measures live
on the same parameter manifold. In each chart the reference Gram density cancels
against the denominator of the area ratio. Equality on the chart cover gives an
equality of measures, so the integral identity also holds across chart boundaries.
-/

namespace LeanGeometry.Huisken1990.MaterialCoordinates

open Set Function MeasureTheory
open scoped ENNReal

variable {m n : ℕ} {P E : Type*} [MeasurableSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (C : MaterialCoordinates m n P) (F R : P → E)
  (hF : ∀ i, ContDiff ℝ 1 (F ∘ C.chart i)) (hR : ∀ i, ContDiff ℝ 1 (R ∘ C.chart i))
  (hpos : ∀ i x, 0 < C.density R i x)

include hF hR hpos

/-- Measurability of the global ratio follows from its chart formula and the
measurable embeddings of the finite cover. -/
public theorem measurable_areaRatio : Measurable (C.areaRatio F R) := by
  have hchart (i) : Measurable (C.areaRatio F R ∘ C.chart i) := by
    have he : C.areaRatio F R ∘ C.chart i = fun x => C.density F i x / C.density R i x :=
      funext (C.areaRatio_chart F R hF hR hpos i)
    rw [he]
    exact (C.density_cont F hF i).measurable.div (C.density_cont R hR i).measurable
  intro s hs
  have he : C.areaRatio F R ⁻¹' s = ⋃ i, C.chart i '' ((C.areaRatio F R ∘ C.chart i) ⁻¹' s) := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,x,rfl⟩ := C.cover p
      exact mem_iUnion.mpr ⟨i,x,hp,rfl⟩
    · intro hp
      obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hp
      exact hx
  rw [he]
  exact MeasurableSet.iUnion fun i => (C.embedding i).measurableSet_image' (hchart i hs)

/-- Current induced area is the reference induced area with the ratio of Gram
volume densities. The current immersion may even be degenerate at some points. -/
public theorem inducedMeasure_eq_withDensity :
    C.inducedMeasure F = (C.inducedMeasure R).withDensity (fun p => ENNReal.ofReal (C.areaRatio F R p)) := by
  have hcover : ⋃ i, range (C.chart i) = univ :=
    eq_univ_iff_forall.mpr fun p => mem_iUnion.mpr (C.cover p)
  have hratio : Measurable (fun p => ENNReal.ofReal (C.areaRatio F R p)) :=
    ENNReal.measurable_ofReal.comp (C.measurable_areaRatio F R hF hR hpos)
  apply (Measure.ext_iff_of_iUnion_eq_univ hcover).mpr
  intro i
  rw [restrict_withDensity (C.embedding i).measurableSet_range,
    C.inducedMeasure_restrict F hF, C.inducedMeasure_restrict R hR]
  ext1 s hs
  have hi := (C.embedding i).measurable
  have hD : Measurable (fun x => ENNReal.ofReal (C.density R i x)) :=
    ENNReal.measurable_ofReal.comp (C.density_cont R hR i).measurable
  have hq : Measurable (fun x => ENNReal.ofReal (C.areaRatio F R (C.chart i x))) := hratio.comp hi
  rw [withDensity_apply _ hs, chartMeasure, chartMeasure, Measure.map_apply hi hs,
    withDensity_apply _ (hi hs), setLIntegral_map hs hratio hi,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      hD hq (hi hs)]
  apply setLIntegral_congr_fun (hi hs)
  intro x _
  simp only [Pi.mul_apply, C.areaRatio_chart F R hF hR hpos, ← ENNReal.ofReal_mul (hpos i x).le,
    mul_div_cancel₀ _ (hpos i x).ne']

/-- Rewrite a global integral against the actual area of a slice against the
fixed reference area. The factor on the right is the material area in AtlasFlow. -/
public theorem integral_inducedMeasure_eq_areaRatio (f : P → ℝ) :
    (∫ p, f p ∂(C.inducedMeasure F)) = ∫ p, C.areaRatio F R p * f p ∂(C.inducedMeasure R) := by
  have hratio : Measurable (fun p => ENNReal.ofReal (C.areaRatio F R p)) :=
    ENNReal.measurable_ofReal.comp (C.measurable_areaRatio F R hF hR hpos)
  rw [C.inducedMeasure_eq_withDensity F R hF hR hpos,
    integral_withDensity_eq_integral_toReal_smul
      hratio
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with p
  obtain ⟨i,x,rfl⟩ := C.cover p
  rw [C.areaRatio_chart F R hF hR hpos]
  have hnonneg : 0 ≤ C.density F i x := Real.sqrt_nonneg _
  simp only [ENNReal.toReal_ofReal (div_nonneg hnonneg (hpos i x).le), smul_eq_mul]

end LeanGeometry.Huisken1990.MaterialCoordinates

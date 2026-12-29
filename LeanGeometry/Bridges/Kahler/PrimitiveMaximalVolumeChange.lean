module

public import LeanGeometry.Geometry.Kahler.ChartRepresentative
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Change of density under a local diffeomorphism -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory
open scoped ENNReal Topology
local notation "E(" n ")" => EuclideanSpace ℂ (Fin n)

private theorem map_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {p : A → B} (hp : AEMeasurable p μ) {r : B → ℝ≥0∞} (hr : Measurable r) :
    (μ.map p).withDensity r = (μ.withDensity (r ∘ p)).map p := by
  ext1 s hs
  rw [withDensity_apply _ hs, Measure.restrict_map_of_aemeasurable hp hs,
    lintegral_map' hr.aemeasurable hp.restrict,
    Measure.map_apply_of_aemeasurable (hp.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply₀ _ (hp.nullMeasurable hs)]
  rfl

/-- Weighted change of variables on an open set. The derivative factor
is kept separate from the target weight. -/
theorem map_withDensity_real_jacobian {n : ℕ} (F : E(n) → E(n)) (U : Set E(n))
    (hU : IsOpen U) (hF : ∀ x ∈ U, DifferentiableAt ℝ F x) (hinj : InjOn F U)
    (ρ : E(n) → ℝ≥0∞) (hρ : Measurable ρ) :
    ((volume.restrict U).withDensity
      (fun x ↦ ENNReal.ofReal |(fderiv ℝ F x).det| * ρ (F x))).map F =
      (volume.restrict (F '' U)).withDensity ρ := by
  let j := fun x ↦ ENNReal.ofReal |(fderiv ℝ F x).det|
  have hf : AEMeasurable F (volume.restrict U) :=
    ContinuousOn.aemeasurable (fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt) hU.measurableSet
  have hjac : AEMeasurable j (volume.restrict U) :=
    aemeasurable_ofReal_abs_det_fderivWithin volume hU.measurableSet
      (fun x hx ↦ (hF x hx).hasFDerivAt.hasFDerivWithinAt)
  have hmap := map_withDensity_abs_det_fderiv_eq_addHaar volume hU.measurableSet.nullMeasurableSet
    (fun x hx ↦ (hF x hx).hasFDerivAt.hasFDerivWithinAt) hinj
  change ((volume.restrict U).withDensity (j * (ρ ∘ F))).map F = _
  rw [withDensity_mul₀ hjac (hρ.comp_aemeasurable hf)]
  rw [← map_density (hf.mono_ac (withDensity_absolutelyContinuous _ _)) hρ, hmap]

end LeanGeometry.Kahler

module

public import LeanGeometry.Geometry.Complex.ReflectionPower
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import LeanGeometry.Geometry.Complex.NormalPowerVolume
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import TauCeti.MeasureTheory.Measure.WithDensity

/-! # Volume under the conjugated normal power

The source and target use the same linear coordinates. The constant relating
their Haar measure to product measure thus appears on both sides of the
change of variables and leaves the multiplicity unchanged.
-/

public section
namespace LeanGeometry.ReflectionCoordinates

open MeasureTheory Complex
open scoped ENNReal

variable {H E : Type*} [Group H] [Finite H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : ContRepresentation ℂ H E} {D : Submodule ℂ E} (B : ReflectionCoordinates ρ D)
    (μ : Measure E) [μ.IsAddHaarMeasure]
local notation "r" => (Nat.card (linearFixingSubgroup ρ D))

/-- Weighting by the real Jacobian and pushing down by the normal power
multiplies any additive Haar measure by the order of the fixing subgroup. -/
theorem map_normalPower_withDensity :
    (μ.withDensity (fun z ↦ ENNReal.ofReal (normSq (fderiv ℂ B.normalPower z).toLinearMap.det))).map
      B.normalPower = (r : ℝ≥0∞) • μ := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : ProperSpace D := FiniteDimensional.proper ℂ D
  let e : E ≃ᵐ ℂ × D := B.e.toHomeomorph.toMeasurableEquiv
  let ν : Measure D := Measure.addHaar
  obtain ⟨c, _, hc⟩ : ∃ c : ℝ≥0∞, 0 < c ∧ μ.map e = c • (volume.prod ν) :=
    B.e.toLinearEquiv.toLinearMap.exists_map_addHaar_eq_smul_addHaar μ
      (volume.prod ν) B.e.surjective
  have hm : Measurable (normalPowerMap (F := D) r) := by
    unfold normalPowerMap
    fun_prop
  have he : e ∘ B.normalPower = normalPowerMap r ∘ e := by
    funext z
    exact B.map_normalPower z
  have hJ (p : ℂ × D) :
      normSq (fderiv ℂ B.normalPower (e.symm p)).toLinearMap.det =
        ‖(r : ℂ) * p.1 ^ (r - 1)‖ ^ 2 := by
    rw [B.det_fderiv_normalPower, normSq_eq_norm_sq]
    change ‖(r : ℂ) * (e (e.symm p)).1 ^ (r - 1)‖ ^ 2 = _
    rw [e.apply_symm_apply]
  apply e.measurableEmbedding.map_injective
  rw [Measure.map_map e.measurable B.contDiff_normalPower.continuous.measurable, he,
    ← Measure.map_map hm e.measurable, e.map_withDensity,
    Measure.map_smul _ e.measurable.aemeasurable, hc, withDensity_smul_measure,
    Measure.map_smul _ hm.aemeasurable]
  simp only [hJ, map_normalPowerMap_withDensity ν Nat.card_pos]
  exact smul_comm _ _ _

/-- Real change of variables with the full multiplicity, including
integrability of the weighted pullback. -/
theorem integral_normalPower {f : E → ℝ} (hf : Integrable f μ) :
    Integrable (fun z ↦ normSq (fderiv ℂ B.normalPower z).toLinearMap.det * f (B.normalPower z)) μ ∧
      (∫ z, normSq (fderiv ℂ B.normalPower z).toLinearMap.det * f (B.normalPower z) ∂μ) =
        (r : ℝ) * ∫ z, f z ∂μ := by
  let J (z : E) := ENNReal.ofReal (normSq (fderiv ℂ B.normalPower z).toLinearMap.det)
  have hJ : Measurable J := by
    simp only [J, B.det_fderiv_normalPower, normSq_eq_norm_sq]
    fun_prop
  have hfin : ∀ᵐ z ∂μ, J z < ∞ := Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hq := B.contDiff_normalPower.continuous.measurable
  have hm : (μ.withDensity J).map B.normalPower = (r : ℝ≥0∞) • μ := B.map_normalPower_withDensity μ
  have hfi : Integrable f ((μ.withDensity J).map B.normalPower) := by
    rw [hm]
    exact hf.smul_measure (ENNReal.natCast_ne_top r)
  have hi := (integrable_withDensity_iff_integrable_smul' hJ hfin).mp (hfi.comp_measurable hq)
  have he := integral_map hq.aemeasurable hfi.aestronglyMeasurable
  rw [integral_withDensity_eq_integral_toReal_smul hJ hfin, hm, integral_smul_measure] at he
  simpa only [Function.comp_apply, J, smul_eq_mul, ENNReal.toReal_ofReal (normSq_nonneg _),
    ENNReal.toReal_natCast] using And.intro hi he.symm

end LeanGeometry.ReflectionCoordinates

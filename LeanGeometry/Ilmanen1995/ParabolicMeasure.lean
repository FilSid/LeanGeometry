module

public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Algebra.Module.Basic

/-! # Area measures under spatial dilations and parabolic zoom -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Two-dimensional mass under dilation about the origin by factor `a`. -/
@[expose] public noncomputable def dilateAreaMeasure (a : ℝ) (μ : Measure E) : Measure E :=
  ENNReal.ofReal (a ^ 2) • μ.map (fun x ↦ a • x)

/-- Spatial mass in coordinates `(x-y)/s` with the surface Jacobian. -/
@[expose] public noncomputable def parabolicAreaRescale (y : E) (s : ℝ) (μ : Measure E) :
    Measure E :=
  ENNReal.ofReal (s⁻¹ ^ 2) • μ.map (fun x ↦ s⁻¹ • (x - y))

public theorem parabolicAreaRescale_zero (s : ℝ) (μ : Measure E) :
    parabolicAreaRescale 0 s μ = dilateAreaMeasure s⁻¹ μ := by
  simp only [parabolicAreaRescale, sub_zero, dilateAreaMeasure]

variable [BorelSpace E]

public theorem dilateAreaMeasure_dilateAreaMeasure (a b : ℝ) (μ : Measure E) :
    dilateAreaMeasure a (dilateAreaMeasure b μ) = dilateAreaMeasure (a * b) μ := by
  have hm (c : ℝ) : Measurable (fun x : E ↦ c • x) :=
    (continuous_const.smul continuous_id).measurable
  simp only [dilateAreaMeasure, Measure.map_smul _ (hm a).aemeasurable,
    Measure.map_map (hm a) (hm b), smul_smul, ← ENNReal.ofReal_mul (sq_nonneg a), mul_pow,
    Function.comp_def]

/-- A zoomed set samples exactly the inverse homothety of the original material image. -/
public theorem parabolicAreaRescale_apply (y : E) (s : ℝ) (hs : 0 < s) (μ : Measure E)
    {A : Set E} (hA : MeasurableSet A) :
    parabolicAreaRescale y s μ A =
      ENNReal.ofReal (s⁻¹ ^ 2) * μ ((fun x ↦ y + s • x) '' A) := by
  have hm : Measurable (fun x : E ↦ s⁻¹ • (x-y)) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  rw [parabolicAreaRescale, smul_apply, smul_eq_mul, Measure.map_apply hm hA]
  congr 2
  ext x
  constructor
  · intro hx
    refine ⟨s⁻¹ • (x-y), hx, ?_⟩
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_comm, sub_add_cancel]
  · rintro ⟨z, hz, rfl⟩
    simpa only [mem_preimage, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

end LeanGeometry.Ilmanen1995

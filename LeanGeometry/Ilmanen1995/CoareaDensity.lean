module

public import LeanGeometry.Huisken1990.ChartIntegration
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Coarea on a regular chart

When the slicing function is the first coordinate, multiplication of the
induced area density by the norm of its induced gradient gives the
one-dimensional density of the slice. This gives a local integration formula
on a measurable region in a regular product chart.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix
open LeanGeometry.Huisken1990 (chartGradient dualTangent surfaceDensity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_dualTangent_zero_mul_sqrt_gram_det {v : Fin 2 → E}
    (hv : LinearIndependent ℝ v) :
    ‖dualTangent v 0‖ * Real.sqrt (Matrix.gram ℝ v).det = ‖v 1‖ := by
  let G := Matrix.gram ℝ v
  have hdet : 0 < G.det := (Matrix.posDef_gram_of_linearIndependent hv).det_pos
  have hdual (j : Fin 2) : ⟪dualTangent v 0, v j⟫_ℝ = if (0 : Fin 2) = j then 1 else 0 := by
    have hm := congrFun (congrFun (G.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet.ne')) 0) j
    simpa only [G, dualTangent, sum_inner, real_inner_smul_left, Matrix.mul_apply, Matrix.gram_apply,
      Matrix.one_apply] using hm
  have hsq : ‖dualTangent v 0‖ ^ 2 = G⁻¹ 0 0 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪dualTangent v 0, ∑ i, G⁻¹ 0 i • v i⟫_ℝ = _
    rw [inner_sum, Fin.sum_univ_two, real_inner_smul_right, real_inner_smul_right, hdual, hdual]
    simp
  have hentry : G⁻¹ 0 0 * G.det = G 1 1 := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    change (G.det⁻¹ * G 1 1) * G.det = G 1 1
    rw [mul_comm G.det⁻¹, mul_assoc, inv_mul_cancel₀ hdet.ne', mul_one]
  have hlen : G 1 1 = ‖v 1‖ ^ 2 := real_inner_self_eq_norm_sq _
  calc
    ‖dualTangent v 0‖ * Real.sqrt G.det =
        Real.sqrt (‖dualTangent v 0‖ ^ 2) * Real.sqrt G.det := by
          rw [Real.sqrt_sq (norm_nonneg _)]
    _ = Real.sqrt (G⁻¹ 0 0 * G.det) := by
          rw [← Real.sqrt_mul (sq_nonneg _), hsq]
    _ = ‖v 1‖ := by rw [hentry, hlen, Real.sqrt_sq (norm_nonneg _)]

/-- In a regular chart for the slicing function, the coarea density is the length
of the image of the second coordinate vector. The derivative conditions express
that the slicing function is the first coordinate in the chosen frame. -/
public theorem norm_chartGradient_mul_sqrt_gram_det
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → E) (f : X → ℝ) (e : Fin 2 → X) (x : X)
    (hv : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i)))
    (hFirst : fderiv ℝ f x (e 0) = 1) (hSecond : fderiv ℝ f x (e 1) = 0) :
    ‖chartGradient F e f x‖ *
      Real.sqrt (Matrix.gram ℝ (fun i ↦ fderiv ℝ F x (e i))).det =
      ‖fderiv ℝ F x (e 1)‖ := by
  rw [chartGradient, Fin.sum_univ_two, hFirst, hSecond, one_smul, zero_smul, add_zero]
  exact norm_dualTangent_zero_mul_sqrt_gram_det hv

/-- Scalar coarea on a regular product chart whose first coordinate is the
slicing function. The inner integral on the right uses the induced length
density of each slice. The integrable weight may be signed. -/
public theorem integral_coarea_regular_chart (F : ℝ × ℝ → E) (U : Set (ℝ × ℝ))
    (hU : MeasurableSet U) (w : ℝ × ℝ → ℝ)
    (hImm : ∀ z ∈ U, LinearIndependent ℝ
      (fun i : Fin 2 ↦ fderiv ℝ F z (![(1, 0), (0, 1)] i)))
    (hw : IntegrableOn (fun z ↦ w z * ‖fderiv ℝ F z (0, 1)‖) U volume) :
    let e : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]
    (∫ z in U, w z * (‖chartGradient F e Prod.fst z‖ *
      Real.sqrt (Matrix.gram ℝ (fun i ↦ fderiv ℝ F z (e i))).det)) =
    ∫ u : ℝ, ∫ s : ℝ, U.indicator (fun z ↦ w z * ‖fderiv ℝ F z (0, 1)‖) (u, s) := by
  dsimp only
  have hEq : (∫ z in U, w z * (‖chartGradient F ![(1, 0), (0, 1)] Prod.fst z‖ *
      Real.sqrt (Matrix.gram ℝ (fun i ↦ fderiv ℝ F z (![(1, 0), (0, 1)] i))).det)) =
      ∫ z in U, w z * ‖fderiv ℝ F z (0, 1)‖ := by
    apply setIntegral_congr_fun hU
    intro z hz
    exact congrArg (w z * ·)
      (norm_chartGradient_mul_sqrt_gram_det F Prod.fst ![(1, 0), (0, 1)] z (hImm z hz)
        (by rw [fderiv_fst]; rfl) (by rw [fderiv_fst]; rfl))
  rw [hEq, ← integral_indicator hU]
  exact integral_prod _ (hw.integrable_indicator hU)

local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ)

/-- The induced area density of a product chart, extended by zero outside its domain. -/
@[expose] public noncomputable def coareaAreaDensity (F : ℝ × ℝ → E) (U : Set (ℝ × ℝ)) :
    (ℝ × ℝ) → ℝ≥0∞ :=
  U.indicator (fun z ↦ ENNReal.ofReal (surfaceDensity F frame z))

/-- The induced length density on the second coordinate, extended by zero outside the chart. -/
@[expose] public noncomputable def coareaSliceDensity (F : ℝ × ℝ → E) (U : Set (ℝ × ℝ)) :
    (ℝ × ℝ) → ℝ≥0∞ :=
  U.indicator (fun z ↦ ENNReal.ofReal ‖fderiv ℝ F z (0, 1)‖)

public theorem measurable_coareaAreaDensity {F : ℝ × ℝ → E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) : Measurable (coareaAreaDensity F U) := by
  classical
  rw [coareaAreaDensity, ← Set.piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hU.measurableSet
  apply ENNReal.continuous_ofReal.comp_continuousOn
  unfold surfaceDensity
  apply Real.continuous_sqrt.comp_continuousOn
  apply continuous_id.matrix_det.comp_continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  have hD (v : ℝ × ℝ) :
      ContinuousOn (fun z ↦ fderiv ℝ F z v) U :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  exact continuousOn_iff_continuous_domRestrict.mp ((hD (frame i)).inner (hD (frame j)))

public theorem measurable_coareaSliceDensity {F : ℝ × ℝ → E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) : Measurable (coareaSliceDensity F U) := by
  classical
  rw [coareaSliceDensity, ← Set.piecewise_eq_indicator]
  apply ContinuousOn.measurable_piecewise _ continuousOn_const hU.measurableSet
  exact ENNReal.continuous_ofReal.comp_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).norm

/-- Nonnegative scalar coarea in a regular product chart, with no integrability
requirement on the weight. The first coordinate is the slicing function. -/
public theorem lintegral_coarea_regular_chart (F : ℝ × ℝ → E) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hImm : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin 2 ↦ fderiv ℝ F z (frame i)))
    (w : (ℝ × ℝ) → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ z, w z * ENNReal.ofReal ‖chartGradient F frame Prod.fst z‖ * coareaAreaDensity F U z) =
      ∫⁻ u : ℝ, ∫⁻ s : ℝ, w (u, s) * coareaSliceDensity F U (u, s) := by
  calc
    _ = ∫⁻ z, w z * coareaSliceDensity F U z := ?_
    _ = _ := lintegral_prod _ (hw.mul (measurable_coareaSliceDensity hU hF)).aemeasurable
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ U
  · rw [coareaAreaDensity, coareaSliceDensity, indicator_of_mem hz, indicator_of_mem hz, mul_assoc,
        ← ENNReal.ofReal_mul (norm_nonneg _)]
    change w z * ENNReal.ofReal (_ *
      Real.sqrt (Matrix.gram ℝ (fun i : Fin 2 ↦ fderiv ℝ F z (frame i))).det) =
      w z * ENNReal.ofReal ‖fderiv ℝ F z (0, 1)‖
    have hGram := norm_chartGradient_mul_sqrt_gram_det F Prod.fst frame z (hImm z hz)
      (by rw [fderiv_fst]; rfl) (by rw [fderiv_fst]; rfl)
    exact congrArg (fun x : ℝ ↦ w z * ENNReal.ofReal x) hGram
  · simp only [coareaAreaDensity, coareaSliceDensity, indicator_of_notMem hz, mul_zero]

end LeanGeometry.Ilmanen1995

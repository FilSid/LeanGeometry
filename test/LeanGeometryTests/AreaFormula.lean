module

import RemovableSingularityLean.FiniteGenus.AreaFormula
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Util.AssertNoSorry

/-! Equal-dimensional multiplicity, including a critical point and overlapping target images. -/

open Set MeasureTheory RemovableSingularityLean.FiniteGenus
open scoped ENNReal NNReal Function

private noncomputable def square (x : ℝ) : ℝ := x ^ 2

private theorem count_square_pos {y : ℝ} (hy : 0 < y) :
    Measure.count (square ⁻¹' {y}) = 2 := by
  have hfiber : square ⁻¹' {y} = {Real.sqrt y, -Real.sqrt y} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, square, mem_insert_iff,
      ← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt hy.le]
  have h := Real.sqrt_pos.2 hy
  have hne : Real.sqrt y ≠ -Real.sqrt y := ne_of_gt ((neg_neg_of_pos h).trans h)
  rw [hfiber, Measure.count_apply ((finite_singleton _).insert _).measurableSet, encard_pair hne]
  norm_num

private theorem count_square_zero : Measure.count (square ⁻¹' {0}) = 1 := by
  have hz : square ⁻¹' {0} = {0} := by
    ext x
    simp [square]
  rw [hz, Measure.count_singleton]

private theorem count_square_neg {y : ℝ} (hy : y < 0) : Measure.count (square ⁻¹' {y}) = 0 := by
  have hempty : square ⁻¹' {y} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => (sq_nonneg x).not_gt
      ((show x ^ 2 = y from hx).trans_lt hy)
  rw [hempty, measure_empty]

private noncomputable def weight : ℝ → ℝ≥0∞ := (Ioc 0 1).indicator (fun _ => 1)

private theorem measurable_weight : Measurable weight :=
  measurable_const.indicator measurableSet_Ioc

private theorem weighted_count :
    (∫⁻ y, Measure.count (square ⁻¹' {y}) * weight y) = 2 := by
  calc
    _ = ∫⁻ y, (Ioc (0 : ℝ) 1).indicator (fun _ => (2 : ℝ≥0∞)) y := by
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Ioc (0 : ℝ) 1
      · rw [weight, indicator_of_mem hy, indicator_of_mem hy, count_square_pos hy.1, mul_one]
      · rw [weight, indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
    _ = 2 := by
      rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc, sub_zero,
        ENNReal.ofReal_one, mul_one]

-- Neither the Lipschitz hypothesis nor the regular derivative hypothesis holds globally.
private theorem not_lipschitz_square (K : ℝ≥0) : ¬ LipschitzWith K square := by
  intro h
  have hx : 0 < (K : ℝ) + 1 := by positivity
  have hle := h.dist_le_mul ((K : ℝ) + 1) 0
  rw [Real.dist_eq, Real.dist_eq, square, square, zero_pow (by decide), sub_zero, sub_zero,
    abs_of_nonneg (sq_nonneg _), abs_of_pos hx, sq] at hle
  exact (mul_lt_mul_of_pos_right (lt_add_one _) hx).not_ge hle

private theorem not_injective_fderiv_square_zero :
    ¬ Function.Injective (fderiv ℝ square 0) := by
  have h : HasDerivAt square 0 0 := by
    unfold square
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hz : fderiv ℝ square 0 = 0 := by simpa using h.hasFDerivAt.fderiv
  rw [hz]
  intro hi
  exact zero_ne_one (hi (a₁ := 0) (a₂ := 1) rfl)

private theorem square_integral :
    AEMeasurable (fun y => Measure.count (square ⁻¹' {y}) * weight y) volume ∧
    (∫⁻ x, ENNReal.ofReal |(fderiv ℝ square x).det| * weight (square x)) = 2 := by
  have h := area_formula_count (f := square) volume MeasurableSet.univ
    (fun _ _ => differentiableAt_id.pow 2) measurable_weight
  simp only [univ_inter, Measure.restrict_univ] at h
  exact ⟨h.1, h.2.trans weighted_count⟩

private def piece : Bool → Set ℝ
  | false => Iio 0
  | true => Ici 0

-- The two target images both contain every positive value.
private theorem overlap_pos {y : ℝ} (hy : 0 < y) :
    y ∈ square '' piece false ∩ square '' piece true :=
  ⟨⟨-Real.sqrt y, neg_neg_of_pos (Real.sqrt_pos.2 hy), by
    rw [square, neg_sq, Real.sq_sqrt hy.le]⟩,
    ⟨Real.sqrt y, Real.sqrt_nonneg _, Real.sq_sqrt hy.le⟩⟩

-- The labels are physical source points. Assigning zero twice would violate disjointness.
private theorem not_disjoint_closed_halves : ¬ Disjoint (Iic (0 : ℝ)) (Ici 0) :=
  fun hd => disjoint_left.mp hd (mem_Iic.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr le_rfl)

private theorem square_chart_integral :
    AEMeasurable (fun y => Measure.count (square ⁻¹' {y}) * weight y) volume ∧
    (∑' i, ∫⁻ x in piece i, ENNReal.ofReal |(fderiv ℝ square x).det| * weight (square x)) =
      2 := by
  have hm : ∀ i, MeasurableSet (piece i)
    | false => measurableSet_Iio
    | true => measurableSet_Ici
  have hd : Pairwise (Disjoint on fun i => id '' piece i) := by
    simp only [image_id]
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact Iio_disjoint_Ici le_rfl
    · exact (Iio_disjoint_Ici le_rfl).symm
    · exact (hij rfl).elim
  have h := area_formula_charts (p := fun _ => id) (F := fun _ => square) volume hm
    (fun _ => Function.injective_id.injOn) hd (fun _ _ _ => differentiableAt_id.pow 2)
    measurable_weight
  have cover : (⋃ i, piece i) = univ := by
    ext x
    simp only [mem_iUnion, Bool.exists_bool, piece, mem_Iio, mem_Ici, mem_univ, iff_true]
    exact lt_or_ge x 0
  simpa only [image_id, ← iUnion_inter, cover, univ_inter, weighted_count] using h

-- On the punctured line both formulas apply to absolute value. Convert each formula
-- to the other's Jacobian convention, with the same target density on both right sides.
private theorem absolute_value_overlap {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    let s : Set ℝ := {0}ᶜ
    let mass := ∫⁻ y, Measure.count (s ∩ abs ⁻¹' {y}) * w y
    (∫⁻ x in s, ENNReal.ofReal (fderiv ℝ abs x).normDet * w |x|) = mass ∧
    (∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ abs x).det| * w |x|) = mass := by
  intro s mass
  have hs : MeasurableSet s := (measurableSet_singleton _).compl
  have hl : LipschitzWith 1 (abs : ℝ → ℝ) := lipschitzWith_one_norm
  constructor
  · have ha := area_formula_count (f := abs) volume hs
      (fun _ hx => differentiableAt_abs hx) hw
    simpa only [LinearMap.normDet_eq_abs_det] using ha.2
  · have ht := hl.lintegral_normDet_fderiv_mul_eq_lintegral_tsum hs.nullMeasurableSet
      (hw.comp hl.continuous.measurable)
    simp only [LinearMap.normDet_eq_abs_det, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      at ht
    refine ht.trans (lintegral_congr fun y => ?_)
    have heq (x : ↥(s ∩ abs ⁻¹' {y})) : (w ∘ abs) x = w y := by
      rw [Function.comp_apply, show |(x : ℝ)| = y from x.2.2]
    simp_rw [heq, ENNReal.tsum_set_const,
      Measure.count_apply (hs.inter (hl.continuous.measurable (measurableSet_singleton y)))]

assert_no_sorry RemovableSingularityLean.FiniteGenus.area_formula_count
assert_no_sorry RemovableSingularityLean.FiniteGenus.area_formula_charts
assert_no_sorry square_integral
assert_no_sorry square_chart_integral
assert_no_sorry absolute_value_overlap
assert_no_sorry LipschitzWith.lintegral_normDet_fderiv_mul_eq_lintegral_tsum

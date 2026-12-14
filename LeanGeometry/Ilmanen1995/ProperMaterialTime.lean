module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Time regularity of integrals with a fixed compact material support -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]

/-- Joint continuity on a fixed compact support gives endpoint continuity
of the real integral and integrability at every time of a closed window. -/
public theorem integrable_continuousOn_integral_of_fixed_compact_support
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {a b : ℝ}
    {K : Set X} (hK : IsCompact K) (q : ℝ × X → ℝ)
    (hq : ContinuousOn q (Icc a b ×ˢ K))
    (hZero : ∀ s ∈ Icc a b, ∀ x ∉ K, q (s, x) = 0) :
    (∀ s ∈ Icc a b, Integrable (fun x ↦ q (s, x)) μ) ∧
      ContinuousOn (fun s ↦ ∫ x, q (s, x) ∂μ) (Icc a b) := by
  let J := Icc a b
  have hSlice (s : ℝ) (hs : s ∈ J) : ContinuousOn (fun x ↦ q (s, x)) K :=
    hq.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx ↦ ⟨hs, hx⟩)
  have hi (s : ℝ) (hs : s ∈ J) : Integrable (fun x ↦ q (s, x)) μ :=
    (integrableOn_iff_integrable_of_support_subset (fun x hx ↦ by
      by_contra h
      exact hx (hZero s hs x h))).mp ((hSlice s hs).integrableOn_compact hK)
  obtain ⟨C, hC⟩ :=
    (Bornology.IsBounded.exists_norm_le ((isCompact_Icc.prod hK).image_of_continuousOn hq).isBounded)
  refine ⟨hi, (continuousOn_of_dominated (μ := μ.restrict K) (F := fun s x ↦ q (s, x)) (bound := fun _ ↦ C) ?_ ?_ ?_ ?_).congr ?_⟩
  · exact fun s hs ↦ (hi s hs).integrableOn.aestronglyMeasurable
  · intro s hs
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC _ (mem_image_of_mem _ ⟨hs, hx⟩)
  · have : IsFiniteMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact integrable_const C
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hq.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs ↦ ⟨hs, hx⟩)
  · intro s hs
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hZero s hs)).symm

/-- A continuous time derivative bounded on a fixed compact material support
makes the real time integral Lipschitz, hence absolutely continuous, on
the closed window. -/
public theorem absolutelyContinuousOnInterval_integral_of_fixed_compact_support
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {a b : ℝ} (hab : a ≤ b)
    {K : Set X} (hK : IsCompact K) (q d : ℝ × X → ℝ)
    (hq : ContinuousOn q (Icc a b ×ˢ K)) (hd : ContinuousOn d (Icc a b ×ˢ K))
    (hZero : ∀ s ∈ Icc a b, ∀ x ∉ K, q (s, x) = 0)
    (hDeriv : ∀ s ∈ Icc a b, ∀ x ∈ K, HasDerivAt (fun t ↦ q (t, x)) (d (s, x)) s) :
    AbsolutelyContinuousOnInterval (fun s ↦ ∫ x, q (s, x) ∂μ) a b := by
  obtain ⟨C, hC⟩ := Bornology.IsBounded.exists_norm_le ((isCompact_Icc.prod hK).image_of_continuousOn hd).isBounded
  let c : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  let L : ℝ≥0 := c * ⟨μ.real K, measureReal_nonneg⟩
  have hLip : LipschitzOnWith L (fun s ↦ ∫ x, q (s, x) ∂μ) (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t ht s hs
    rw [dist_eq_norm, dist_eq_norm]
    have hAt (u : ℝ) (hu : u ∈ Icc a b) :
        (∫ x, q (u, x) ∂μ) = ∫ x in K, q (u, x) ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (hZero u hu)).symm
    rw [hAt t ht, hAt s hs]
    have hInt (u : ℝ) (hu : u ∈ Icc a b) : IntegrableOn (fun x ↦ q (u, x)) K μ :=
      (hq.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx ↦ ⟨hu, hx⟩)).integrableOn_compact hK
    rw [← integral_sub (hInt t ht) (hInt s hs)]
    have hbnd : ∀ᵐ x ∂μ.restrict K, ‖q (t, x) - q (s, x)‖ ≤ (c : ℝ) * ‖t - s‖ := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      refine (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu ↦ (hDeriv u hu x hx).hasDerivWithinAt) (fun u hu ↦ ?_) hs ht
      exact (hC _ (mem_image_of_mem _ ⟨hu, hx⟩)).trans (le_max_left _ _)
    refine (norm_setIntegral_le_of_norm_le_const_ae hK.measure_lt_top hbnd).trans_eq ?_
    change (c : ℝ) * ‖t - s‖ * μ.real K = ((c : ℝ) * μ.real K) * ‖t - s‖
    rw [mul_right_comm]
  rw [← uIcc_of_le hab] at hLip
  exact hLip.absolutelyContinuousOnInterval

end LeanGeometry.Ilmanen1995

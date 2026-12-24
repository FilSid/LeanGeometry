module

public import LeanGeometry.MeanCurvatureFlow.Brakke.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Local mass and energy on compact slabs -/

namespace LeanGeometry.MeanCurvatureFlow.Brakke

open GMT.Varifold MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {U : Set E} {I : Set ℝ}
  {μ : ℝ → Measure E} {V : ℝ → Measure (E × OpenGA.Grassmannian E m)} {H : ℝ → E → E}

/-- A uniform mass bound and finite curvature energy give the combined spacetime
estimate used by PaperLib, even on a compact subset of a proper open domain. -/
public theorem WithCurvature.mass_energy_lt_top (h : WithCurvature m U I μ V H)
    {a b : ℝ} (hab : Icc a b ⊆ I) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    (∫⁻ t in Icc a b, ∫⁻ x in K, ENNReal.ofReal (1 + ‖H t x‖ ^ 2) ∂μ t) < ⊤ := by
  obtain ⟨C, hC, hbound⟩ := h.mass a b hab K hK hKU
  let e := fun t ↦ ∫⁻ x in K, ENNReal.ofReal (‖H t x‖ ^ 2) ∂μ t
  apply lt_of_le_of_lt (b := ∫⁻ t in Icc a b, C + e t)
  · apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    simp only [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one,
      lintegral_add_left measurable_const, setLIntegral_const, one_mul, e]
    exact add_le_add_left (hbound t ht) _
  · rw [lintegral_add_left measurable_const, setLIntegral_const]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hC isCompact_Icc.measure_lt_top,
      h.energy a b hab K hK hKU⟩

/-- In codimension one the empty slice has an integral representation.
A constant plane field suffices on its empty carrier. -/
public theorem empty_slice_integral (hd : Module.finrank ℝ E = m + 1) (hU : IsOpen U) :
    IsIntegralOn U (0 : Measure (E × OpenGA.Grassmannian E m)) := by
  have le : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) ≤ Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
    exact Nat.le_succ _
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp le
  let P : OpenGA.Grassmannian E m :=
    ⟨f.range, (LinearMap.finrank_range_of_inj hf).trans finrank_euclideanSpace_fin⟩
  exact isIntegralOn_zero hU P

/-- The zero flow satisfies the inequality with equality, including on a
singleton time interval. The plane is used only to represent the empty slice. -/
public theorem zero_flow (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1)
    (hU : IsOpen U) (hI : OrdConnected I) :
    IsIntegralBrakkeFlowOn m U I (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ 0, fun _ _ ↦ 0, hm, hd, hU, hI, by simp, ?_,
    measurable_const, ?_, ?_, ?_, ?_⟩
  · intro g _
    simp only [integral_zero_measure]
    exact aestronglyMeasurable_const
  · exact Filter.Eventually.of_forall fun _ ↦ ⟨empty_slice_integral hd hU, by simp [weight],
      hasOrthogonalMeanCurvatureOn_zero_iff.mpr (isStationaryOn_zero hU)⟩
  · exact fun _ _ _ _ _ _ ↦ ⟨0, ENNReal.zero_lt_top, by simp⟩
  · simp
  · intro a b _ _ φ _
    simp [SatisfiesInequality]

end LeanGeometry.MeanCurvatureFlow.Brakke

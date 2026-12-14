module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.UrysohnsLemma

/-! # Open-set bounds for vague limits of material measures -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- An eventual mass bound on an open set passes to the regular vague
limit. Only the limit measure must be finite on compact sets. -/
public theorem measure_open_le_of_vague_tendsto
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : ι → Measure X} {l : Filter ι} [l.NeBot]
    {ν : Measure X} [ν.Regular]
    (hconv : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)))
    {U : Set X} (hU : IsOpen U) {C : ℝ≥0∞} (hBound : ∀ᶠ i in l, μ i U ≤ C) :
    ν U ≤ C := by
  rw [hU.measure_eq_iSup_isCompact]
  refine iSup_le fun K ↦ iSup_le fun hKU ↦ iSup_le fun hK ↦ ?_
  obtain ⟨f, hfK, hf0, hfC, hf01⟩ := exists_continuous_one_zero_of_isCompact
    hK hU.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKU)
  have hLim := (ENNReal.continuous_ofReal.tendsto _).comp (hconv f f.continuous hfC)
  calc
    ν K ≤ ENNReal.ofReal (∫ x, f x ∂ν) :=
      (f.continuous.integrable_of_hasCompactSupport hfC).measure_le_integral
        (.of_forall fun x ↦ (hf01 x).1) (fun _ hx ↦ (hfK hx).ge)
    _ ≤ C := by
      apply le_of_tendsto hLim
      filter_upwards [hBound] with i hi
      exact (integral_le_measure (fun x _ ↦ (hf01 x).2) (fun _ hx ↦ (hf0 hx).le)).trans hi

end LeanGeometry.Ilmanen1995

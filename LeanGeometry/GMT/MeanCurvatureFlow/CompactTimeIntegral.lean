module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Right continuity of parametric integrals on compact spaces -/

namespace LeanGeometry.GMT.MeanCurvatureFlow
open MeasureTheory Set Filter Topology

/-- Joint continuity on an arbitrary time set gives continuity of the
integral on that set, on a compact finite-measure parameter space. -/
public theorem continuousOn_integral_compact
    {P : Type*} [TopologicalSpace P] [CompactSpace P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [IsFiniteMeasure μ] {S : Set ℝ} {f : ℝ × P → ℝ}
    (hf : ContinuousOn f (S ×ˢ univ)) :
    ContinuousOn (fun t ↦ ∫ p, f (t,p) ∂μ) S := by
  refine continuousOn_integral_of_compact_support
    (f := fun t p ↦ f (t,p)) (k := univ) isCompact_univ ?_ ?_
  · convert hf using 1
    ext ⟨x, y⟩
    rfl
  · intro t p ht hp
    exact (hp trivial).elim

/-- Integration over a compact measured space preserves right continuity
of a jointly continuous family on a closed time slab. -/
public theorem tendsto_integral_nhdsGT_of_continuousOn_compact
    {P : Type*} [TopologicalSpace P] [CompactSpace P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b) {f : ℝ × P → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
    Tendsto (fun t ↦ ∫ p, f (t,p) ∂μ) (𝓝[>] a) (𝓝 (∫ p, f (a,p) ∂μ)) := by
  have hc : ContinuousOn (fun t ↦ ∫ p, f (t,p) ∂μ) (Icc a b) :=
    continuousOn_integral_compact μ hf
  apply (hc a ⟨le_rfl, hab.le⟩).mono_left
  apply nhdsWithin_le_iff.mpr
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  exact ⟨ht.1.le, ht.2.le⟩

end LeanGeometry.GMT.MeanCurvatureFlow

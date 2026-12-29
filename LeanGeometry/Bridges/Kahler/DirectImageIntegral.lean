module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Geometry.Manifold.ChartedSpace

/-! # Smooth integration over a compact charted space

In a holomorphic trivialization the fiber is fixed, but its density depends
on the base point. Joint smoothness in fiber coordinates is enough to
differentiate a family against any fixed finite Borel measure.
-/

public section
namespace LeanGeometry.Kahler

open Filter Function MeasureTheory Set
open scoped ContDiff Topology Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Type*} [TopologicalSpace X]

/-- Joint real smoothness in base and fiber coordinates over a base set. -/
@[expose] def IsSmoothFamilyOn (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [ChartedSpace A X] (f : E → X → F) (U : Set E) : Prop :=
  ∀ y ∈ U, ∀ (e : ↥(atlas A X)) z, z ∈ e.val.target →
    ContDiffAt ℝ ∞ (fun p : E × A ↦ f p.1 (e.val.symm p.2)) (y,z)

namespace IsSmoothFamilyOn

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [ChartedSpace A X]
    {f : E → X → F} {U : Set E} {y : E}

theorem contDiffAt (hf : IsSmoothFamilyOn A f U) (hy : y ∈ U) (x : X) :
    ContDiffAt ℝ ∞ (fun b ↦ f b x) y := by
  let e : ↥(atlas A X) := ⟨chartAt A x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hs := (hf y hy e _ (e.val.map_source hx)).comp y (f := fun b ↦ (b,e.val x))
    (contDiffAt_id.prodMk contDiffAt_const)
  simpa only [comp_def, e.val.left_inv hx] using hs

theorem continuousOn (hf : IsSmoothFamilyOn A f U) :
    ContinuousOn (uncurry f) (U ×ˢ univ) := by
  rintro ⟨y,x⟩ ⟨hy,_⟩
  let e : ↥(atlas A X) := ⟨chartAt A x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hc : ContinuousAt (fun p : E × X ↦ (p.1,e.val p.2)) (y,x) :=
    continuousAt_fst.prodMk_nhds ((e.val.continuousAt hx).comp continuousAt_snd)
  apply ContinuousAt.continuousWithinAt
  apply ((hf y hy e _ (e.val.map_source hx)).continuousAt.comp
    (f := fun p : E × X ↦ (p.1,e.val p.2)) (x := (y,x)) hc).congr
  filter_upwards [(show ContinuousAt Prod.snd (y,x) from continuousAt_snd).eventually
    (e.val.open_source.eventually_mem hx)]
    with p hp
  exact congrArg (f p.1) (e.val.left_inv hp)

theorem continuous (hf : IsSmoothFamilyOn A f U) (hy : y ∈ U) : Continuous (f y) :=
  continuousOn_univ.mp (hf.continuousOn.uncurry_left _ hy)

/-- The derivative in the parameter is again jointly smooth. -/
theorem fderiv_left (hf : IsSmoothFamilyOn A f U) (hU : IsOpen U) :
    IsSmoothFamilyOn A (fun b x ↦ fderiv ℝ (fun t ↦ f t x) b) U := by
  intro b hb e z hz
  let g := fun b z ↦ f b (e.val.symm z)
  have hg : ContDiffOn ℝ ∞ (uncurry g) (U ×ˢ e.val.target) :=
    fun p hp ↦ (hf _ hp.1 e _ hp.2).contDiffWithinAt
  exact (ContDiffOn.fderiv_left (f := g) hU (n := ∞) (hg.of_le (by simp))).contDiffAt
    ((hU.prod e.val.open_target).mem_nhds ⟨hb,hz⟩)

variable [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]

/-- Differentiate a smooth family under the integral on a compact fiber. -/
theorem hasFDerivAt_integral (hf : IsSmoothFamilyOn A f U) (hU : IsOpen U) (hy : y ∈ U) :
    HasFDerivAt (fun t ↦ ∫ x, f t x ∂μ) (∫ x, fderiv ℝ (fun t ↦ f t x) y ∂μ) y := by
  simpa only [Measure.restrict_univ] using
    hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := μ) (F := f)
      (hU.mem_nhds hy) isCompact_univ MeasurableSet.univ (measure_ne_top μ _) Subset.rfl
      hf.continuousOn
      (fun x _ b hb ↦ ((hf.contDiffAt hb x).differentiableAt (by simp)).differentiableWithinAt)
      (hf.fderiv_left hU).continuousOn

/-- The integral of a smooth family is smooth on the parameter domain. -/
theorem contDiffOn_integral (hf : IsSmoothFamilyOn A f U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ x, f t x ∂μ) U := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun y hy ↦ (hf.hasFDerivAt_integral μ hU hy).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun y hy ↦ (hf.hasFDerivAt_integral μ hU hy).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih (hf.fderiv_left hU)).congr fun y hy ↦ (hf.hasFDerivAt_integral μ hU hy).fderiv

end IsSmoothFamilyOn
end LeanGeometry.Kahler

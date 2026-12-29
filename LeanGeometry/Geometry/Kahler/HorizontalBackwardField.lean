module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardTransition
public import LeanGeometry.Geometry.Kahler.DriftBochnerDivergence

/-! # Parallel fields in the preferred real coordinates

Record the value at each point in its preferred chart. In an arbitrary
chart the same field is obtained by applying the real transition Jacobian.
Parallelism at a point depends only on the germ of the field there.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- Coordinates in a fixed chart of a field given in the preferred chart
at each point. -/
@[expose] noncomputable def chartRealField (W : X → E) (e : Chart n X) (y : E) : E :=
  let x := e.val.symm (S y)
  chartRealTransition (achart V x) e x (W x)

/-- Pointwise parallelism for the real connection on a smooth field. -/
@[expose] def IsParallelAt (w : ↥(closedForms n X)) (W : X → E) (x : X) : Prop :=
  ∀ e : Chart n X, x ∈ e.val.source →
    ContDiffAt ℝ ∞ (chartRealField W e) (T (e.val x)) ∧
    ∀ u, chartRealCovDeriv w e (chartRealField W e) (T (e.val x)) u = 0

/-- Evaluation in a chart is the change from the preferred coordinates. -/
theorem chartRealField_apply (W : X → E) (e : Chart n X) {x : X} (he : x ∈ e.val.source) :
    chartRealField W e (T (e.val x)) = chartRealTransition (achart V x) e x (W x) := by
  simp only [chartRealField, ContinuousLinearEquiv.symm_apply_apply, e.val.left_inv he]

/-- Replacing a field by an equal germ preserves parallelism. -/
theorem IsParallelAt.congr {W Z : X → E} {x : X}
    (hW : IsParallelAt w W x) (h : Z =ᶠ[𝓝 x] W) : IsParallelAt w Z x := by
  intro e he
  have hs : S (T (e.val x)) ∈ e.val.target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact e.val.map_source he
  have ht : Tendsto (e.val.symm ∘ S) (𝓝 (T (e.val x))) (𝓝 x) := by
    have hh := (e.val.continuousAt_symm hs).tendsto.comp ((S).continuous.tendsto _)
    rwa [ContinuousLinearEquiv.symm_apply_apply, e.val.left_inv he] at hh
  have hh : chartRealField Z e =ᶠ[𝓝 (T (e.val x))] chartRealField W e := by
    filter_upwards [ht.eventually h] with y hy
    exact congrArg (chartRealTransition _ _ _) hy
  refine ⟨(hW e he).1.congr_of_eventuallyEq hh, fun u ↦ ?_⟩
  rw [chartRealCovDeriv_apply, hh.fderiv_eq, hh.eq_of_nhds]
  exact (hW e he).2 u

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- The real pairing in an arbitrary chart equals the intrinsic metric
in the preferred chart. -/
theorem chartRealMetric_chartRealField (w : ↥(closedForms n X)) (W Z : X → E)
    (e : Chart n X) {x : X} (he : x ∈ e.val.source) :
    chartRealMetric w e (T (e.val x)) (chartRealField W e (T (e.val x)))
      (chartRealField Z e (T (e.val x))) = realMetricAt w x (W x) (Z x) := by
  rw [chartRealField_apply W e he, chartRealField_apply Z e he,
    chartRealMetric_transition w (achart V x) e (mem_chart_source _ _) he,
    chartRealMetric, ContinuousLinearEquiv.symm_apply_apply]
  rfl

end LeanGeometry.Kahler

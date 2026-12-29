module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardPairing

/-! # Rotation of parallel real fields in a Kähler chart

Rotation commutes both with transitions of the real coordinates and
with the real connection. Consequently the rotated field is parallel,
and its pairing with any other parallel field is constant.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Complex Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- The chart expression of the rotation is the rotation of the
chart expression throughout the chart. -/
theorem chartRealField_rotate (W : X → E) (e : Chart n X) {z : E} (hz : S z ∈ e.val.target) :
    chartRealField (fun x ↦ I • W x) e z = I • chartRealField W e z :=
  chartRealTransition_rotate (achart V (e.val.symm (S z))) e (mem_chart_source _ _)
    (e.val.map_target hz) _

/-- Multiplication by the complex structure preserves parallelism. -/
theorem IsParallelAt.rotate (hw : IsPositiveForm w) {W : X → E} {x : X}
    (hp : IsParallelAt w W x) : IsParallelAt w (fun y ↦ I • W y) x := by
  intro e he
  let z := T (e.val x)
  have hz : S z ∈ e.val.target := by
    unfold z
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact e.val.map_source he
  have ha : chartRealField (fun y ↦ I • W y) e =ᶠ[𝓝 z] I • chartRealField W e := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hz)]
      with y hy
    exact chartRealField_rotate W e hy
  obtain ⟨hs,hd⟩ := hp e he
  refine ⟨(hs.const_smul I).congr_of_eventuallyEq ha, fun u ↦ ?_⟩
  change chartRealCovDeriv w e _ z u = 0
  rw [chartRealCovDeriv_apply, ha.fderiv_eq, ha.eq_of_nhds, Pi.smul_apply, chartRealConnection_symm w e hz,
    hw.chartRealConnection_rotate e hz]
  have h := ((hs.differentiableAt (by simp)).hasFDerivAt.const_smul I).fderiv
  change fderiv ℝ (I • chartRealField W e) z = I • fderiv ℝ (chartRealField W e) z at h
  rw [h, _root_.smul_apply, ← smul_add, chartRealConnection_symm w e hz u,
    ← chartRealCovDeriv_apply, show chartRealCovDeriv w e (chartRealField W e) z u = 0 from hd u,
    smul_zero]

/-- On a connected manifold the pairing in one chart determines the
pairing of parallel fields in every other chart at every other point. -/
theorem IsPositiveForm.chartRealMetric_eq_of_parallelAt [PreconnectedSpace X]
    (hw : IsPositiveForm w) {W Z : X → E} (hW : ∀ x, IsParallelAt w W x)
    (hZ : ∀ x, IsParallelAt w Z x) (e q : Chart n X) {x y : X}
    (hx : x ∈ e.val.source) (hy : y ∈ q.val.source) :
    chartRealMetric w e (T (e.val x)) (chartRealField W e (T (e.val x)))
      (chartRealField Z e (T (e.val x))) =
    chartRealMetric w q (T (q.val y)) (chartRealField W q (T (q.val y)))
      (chartRealField Z q (T (q.val y))) := by
  rw [chartRealMetric_chartRealField w W Z e hx, chartRealMetric_chartRealField w W Z q hy]
  exact hw.realMetricAt_eq_of_parallelAt isOpen_univ isPreconnected_univ
    (fun x _ ↦ hW x) (fun x _ ↦ hZ x) (mem_univ _) (mem_univ _)

end LeanGeometry.Kahler

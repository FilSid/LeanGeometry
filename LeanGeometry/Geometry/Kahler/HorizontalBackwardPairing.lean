module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardField
import LeanGeometry.Geometry.Kahler.HorizontalBackwardFiber
import LeanGeometry.Geometry.Kahler.HorizontalParallelPairing
import Mathlib.Topology.LocallyConstant.Basic

/-! # Pairing and local uniqueness of parallel fields

Parallelism in arbitrary coordinate charts makes the intrinsic metric
pairing locally constant. On connected open sets the pairing is constant.
Two parallel germs with the same value at one point agree there.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set Metric
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

private theorem pairing_local (hw : IsPositiveForm w) {W Z : X → E} {x : X}
    (hW : ∀ᶠ y in 𝓝 x, IsParallelAt w W y) (hZ : ∀ᶠ y in 𝓝 x, IsParallelAt w Z y) :
    ∀ᶠ y in 𝓝 x, realMetricAt w y (W y) (Z y) = realMetricAt w x (W x) (Z x) := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  let z := T (e.val x)
  have hz : S z ∈ e.val.target := by
    unfold z
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact e.val.map_source hx
  have ht : Tendsto (e.val.symm ∘ S) (𝓝 z) (𝓝 x) := by
    have hh := (e.val.continuousAt_symm hz).tendsto.comp ((S).continuous.tendsto _)
    unfold z at hh
    rwa [ContinuousLinearEquiv.symm_apply_apply, e.val.left_inv hx] at hh
  have hh : ∀ᶠ p in 𝓝 z, S p ∈ e.val.target ∧
      IsParallelAt w W (e.val.symm (S p)) ∧ IsParallelAt w Z (e.val.symm (S p)) :=
    ((S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hz)).and
      (ht.eventually (hW.and hZ))
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hh
  have hd (Y : X → E) (p : E) (hp : p ∈ ball z r) (hY : IsParallelAt w Y (e.val.symm (S p))) :
      DifferentiableAt ℝ (chartRealField Y e) p ∧
      ∀ u, chartRealCovDeriv w e (chartRealField Y e) p u = 0 := by
    have he := (hu hp).1
    have h := hY e (e.val.map_target he)
    rw [e.val.right_inv he, ContinuousLinearEquiv.apply_symm_apply] at h
    exact ⟨h.1.differentiableAt (by simp),h.2⟩
  have ha (p) (hp : p ∈ ball z r) := hd W p hp (hu hp).2.1
  have hb (p) (hp : p ∈ ball z r) := hd Z p hp (hu hp).2.2
  have hc := (T).continuous.continuousAt.comp (e.val.continuousAt hx)
  filter_upwards [e.val.open_source.eventually_mem hx, hc.eventually (ball_mem_nhds z hr)] with y hy h
  rw [← chartRealMetric_chartRealField w W Z e hy, ← chartRealMetric_chartRealField w W Z e hx]
  exact hw.chartRealMetric_eq_of_parallel e isOpen_ball (convex_ball _ _).isPreconnected
    (fun _ hp ↦ (hu hp).1) (fun _ hp ↦ (ha _ hp).1) (fun _ hp ↦ (hb _ hp).1)
    (fun _ hp ↦ (ha _ hp).2) (fun _ hp ↦ (hb _ hp).2) h (mem_ball_self hr)

/-- Pointwise equality determines a parallel germ. -/
theorem IsPositiveForm.eventuallyEq_of_parallelAt (hw : IsPositiveForm w)
    {W Z : X → E} {x : X} (hW : ∀ᶠ y in 𝓝 x, IsParallelAt w W y)
    (hZ : ∀ᶠ y in 𝓝 x, IsParallelAt w Z y) (he : W x = Z x) : W =ᶠ[𝓝 x] Z := by
  filter_upwards [pairing_local hw hW hW, pairing_local hw hW hZ,
    pairing_local hw hZ hW, pairing_local hw hZ hZ] with y ha hb hc hd
  let e := achart V y
  have hy : y ∈ e.val.source := mem_chart_source _ _
  have ht : S (T (e.val y)) ∈ e.val.target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact e.val.map_source hy
  apply sub_eq_zero.mp
  apply hw.eq_zero_of_chartRealMetric_self_eq_zero e ht
  rw [chartRealMetric, ContinuousLinearEquiv.symm_apply_apply]
  change realMetricAt w y (W y - Z y) (W y - Z y) = 0
  unfold realMetricAt at ha hb hc hd ⊢
  erw [map_sub, map_sub, _root_.sub_apply, _root_.sub_apply, ha, hb, hc, hd, he, sub_self]

/-- Parallel fields have constant intrinsic pairing on any connected open set. -/
theorem IsPositiveForm.realMetricAt_eq_of_parallelAt (hw : IsPositiveForm w)
    {W Z : X → E} {U : Set X} (ho : IsOpen U) (hc : IsPreconnected U)
    (hW : ∀ x ∈ U, IsParallelAt w W x) (hZ : ∀ x ∈ U, IsParallelAt w Z x)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    realMetricAt w x (W x) (Z x) = realMetricAt w y (W y) (Z y) := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc
  have h : IsLocallyConstant (fun z : U ↦ realMetricAt w z.val (W z.val) (Z z.val)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z ↦ ?_
    exact continuous_subtype_val.continuousAt.eventually (pairing_local hw
      ((ho.eventually_mem z.property).mono hW) ((ho.eventually_mem z.property).mono hZ))
  exact h.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩

end LeanGeometry.Kahler

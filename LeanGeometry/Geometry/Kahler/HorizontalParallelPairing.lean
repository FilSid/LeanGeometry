module

public import LeanGeometry.Geometry.Kahler.DriftBochnerDivergence
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # Constancy and uniqueness for parallel chart fields

Metric compatibility implies constancy of pairings of parallel sections
on each connected open set. Two such sections agreeing at one point
agree throughout the set.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set
open scoped Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- Parallel fields have constant pairings on a connected open set. -/
theorem IsPositiveForm.chartRealMetric_eq_of_parallel (hw : IsPositiveForm w)
    (e : Chart n X) {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    (htarget : ∀ z ∈ U, S z ∈ e.val.target) {W Z : E → E}
    (hW : ∀ z ∈ U, DifferentiableAt ℝ W z) (hZ : ∀ z ∈ U, DifferentiableAt ℝ Z z)
    (hparW : ∀ z ∈ U, ∀ v, chartRealCovDeriv w e W z v = 0)
    (hparZ : ∀ z ∈ U, ∀ v, chartRealCovDeriv w e Z z v = 0)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    chartRealMetric w e x (W x) (Z x) = chartRealMetric w e y (W y) (Z y) := by
  let g := chartRealMetric w e
  have hg (z) (hz : z ∈ U) : DifferentiableAt ℝ g z :=
    (chartRealMetric_smooth w e (htarget z hz)).differentiableAt (by simp)
  have hd : DifferentiableOn ℝ (fun z ↦ g z (W z) (Z z)) U := fun z hz ↦
    (((hg z hz).clm_apply (hW z hz)).clm_apply (hZ z hz)).differentiableWithinAt
  refine hU.is_const_of_fderiv_eq_zero hconn hd ?_ hx hy
  intro z hz
  refine ContinuousLinearMap.ext fun v ↦ ?_
  let A := chartRealConnection w e z
  have hW' : fderiv ℝ W z v + A v (W z) = 0 := by
    rw [show A = chartRealConnection w e z from rfl, chartRealConnection_symm w e (htarget z hz)]
    exact hparW z hz v
  have hZ' : fderiv ℝ Z z v + A v (Z z) = 0 := by
    rw [show A = chartRealConnection w e z from rfl, chartRealConnection_symm w e (htarget z hz)]
    exact hparZ z hz v
  change fderiv ℝ (fun z ↦ g z (W z) (Z z)) z v = 0
  rw [fderiv_clm_apply ((hg z hz).clm_apply (hW z hz)) (hZ z hz),
    fderiv_clm_apply (hg z hz) (hW z hz)]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    g, hw.chartRealConnection_metric e (htarget z hz)]
  rw [eq_neg_of_add_eq_zero_left hW', eq_neg_of_add_eq_zero_left hZ',
    map_neg, map_neg, _root_.neg_apply]
  dsimp only [A]
  abel

/-- Uniqueness of a parallel section from one value. -/
theorem IsPositiveForm.eq_of_parallel (hw : IsPositiveForm w)
    (e : Chart n X) {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    (htarget : ∀ z ∈ U, S z ∈ e.val.target) {W Z : E → E}
    (hW : ∀ z ∈ U, DifferentiableAt ℝ W z) (hZ : ∀ z ∈ U, DifferentiableAt ℝ Z z)
    (hparW : ∀ z ∈ U, ∀ v, chartRealCovDeriv w e W z v = 0)
    (hparZ : ∀ z ∈ U, ∀ v, chartRealCovDeriv w e Z z v = 0)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) (heq : W x = Z x) : W y = Z y := by
  have hh := hw.chartRealMetric_eq_of_parallel e hU hconn htarget hW hZ hparW hparZ hx hy
  have hw' := hw.chartRealMetric_eq_of_parallel e hU hconn htarget hW hW hparW hparW hx hy
  have hz' := hw.chartRealMetric_eq_of_parallel e hU hconn htarget hZ hZ hparZ hparZ hx hy
  rw [heq] at hh hw'
  have he : chartRealMetric w e y (W y - Z y) (W y - Z y) = 0 := by
    simp only [map_sub, _root_.sub_apply]
    rw [chartRealMetric_symm w e (htarget y hy) (Z y) (W y)]
    linarith only [hh, hw', hz']
  by_contra hn
  rw [chartRealMetric, realMetricPairing_apply] at he
  exact (hw e _ (htarget y hy) _ ((S).map_ne_zero_iff.mpr (sub_ne_zero.mpr hn))).ne' he

end LeanGeometry.Kahler

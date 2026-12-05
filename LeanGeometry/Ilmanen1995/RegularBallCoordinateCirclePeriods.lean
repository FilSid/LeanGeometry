module

public import LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
public import LeanGeometry.Ilmanen1995.CoordinateCircleArrangement
import LeanGeometry.Ilmanen1995.TransverseCornerCharts
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.DiscreteSubset

/-! # Actual normalized periods of the coordinate circles of a regular ball -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Function Set Topology
open scoped ContDiff Real

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

/-- The normalized once-around path on the actual chart circle. Its positive
direction is the argument direction in the disk's coordinate chart. -/
@[expose] public noncomputable def coordinateCirclePeriod (i : Fin D.n) (t : ℝ) : M :=
  materialCoordinateCircle (materialComplexChart (S.charts (D.chartIndex i)))
    (D.center i) (D.radius i) ((2 * π) * t - π)

/-- This is a continuous path of period one, injective over the half-open
parameter interval, whose image is exactly the corresponding score level. -/
public theorem coordinateCirclePeriod_properties (i : Fin D.n) :
    Continuous (D.coordinateCirclePeriod i) ∧ Periodic (D.coordinateCirclePeriod i) 1 ∧
      InjOn (D.coordinateCirclePeriod i) (Ioc (0 : ℝ) 1) ∧
      D.coordinateCirclePeriod i '' Ioc (0 : ℝ) 1 = {x | D.score (some i) x = 0} := by
  let e := materialComplexChart (S.charts (D.chartIndex i))
  let γ := materialCoordinateCircle e (D.center i) (D.radius i)
  let f : ℝ → ℝ := fun t ↦ (2 * π) * t - π
  obtain ⟨hγ, hInj, _, hImage⟩ := materialCoordinateCircle_period e (D.center i)
    (D.radius_pos i) (Metric.sphere_subset_closedBall.trans (D.target i))
  have hf : Continuous f := (continuous_const.mul continuous_id).sub continuous_const
  have hfM : StrictMono f := fun _ _ h ↦
    sub_lt_sub_right (mul_lt_mul_of_pos_left h (by positivity : 0 < 2 * π)) _
  have hRange : f '' Ioc (0 : ℝ) 1 = Ioc (-π) π := by
    rw [hf.image_Ioc_of_strictMono hfM]
    have h0 : f 0 = -π := by simp [f]
    have h1 : f 1 = π := by dsimp [f]; ring
    rw [h0, h1]
  refine ⟨hγ.comp hf, ?_, ?_, ?_⟩
  · intro t
    change γ (f (t + 1)) = γ (f t)
    have h : f (t + 1) = f t + 2 * π := by dsimp [f]; ring
    rw [h]
    dsimp only [γ, materialCoordinateCircle]
    simp_rw [← Circle.coe_exp, Circle.exp_add_two_pi]
  · intro u hu v hv huv
    have hu' : f u ∈ Ioc (-π) π := hRange ▸ mem_image_of_mem f hu
    have hv' : f v ∈ Ioc (-π) π := hRange ▸ mem_image_of_mem f hv
    exact hfM.injective (hInj hu' hv' huv)
  · change (γ ∘ f) '' Ioc (0 : ℝ) 1 = _
    rw [image_comp, hRange, hImage, D.circle i]

/-- The actual score-zero carrier is homeomorphic to its coordinate
circle through the original chart inverse. -/
public noncomputable def coordinateCircleZeroHomeomorph (i : Fin D.n) :
    Metric.sphere (D.center i) (D.radius i) ≃ₜ {x | D.score (some i) x = 0} :=
  (materialComplexChart (S.charts (D.chartIndex i))).symm.homeomorphOfImageSubsetSource
    (Metric.sphere_subset_closedBall.trans (D.target i)) (D.circle i).symm

/-- Each positive coordinate disk has compact material circle carrier.
Compactness comes from the actual closed coordinate sphere in the inverse
chart's target. -/
public theorem isCompact_coordinateCircle_zero (i : Fin D.n) :
    IsCompact {x | D.score (some i) x = 0} := by
  rw [D.circle i]
  exact (isCompact_sphere _ _).image_of_continuousOn
    ((materialComplexChart (S.charts (D.chartIndex i))).continuousOn_symm.mono
      (Metric.sphere_subset_closedBall.trans (D.target i)))

/-- Distinct score levels meet discretely because each genuine crossing
chart has only one common zero. -/
public theorem isDiscrete_score_zero_inter (i j : Option (Fin D.n)) (hij : i ≠ j) :
    IsDiscrete ({x | D.score i x = 0} ∩ {x | D.score j x = 0}) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨k, hk⟩ := S.cover x
  let a := S.charts k
  have hDim : Module.finrank ℝ Plane = 2 := by simp [Module.finrank_prod]
  have hInv (z : M) (hz : z ∈ a.source) : S.inverse k (a z) = z :=
    (S.inverse_eq k (a.map_source hz)).trans (a.left_inv hz)
  obtain ⟨b, _, _, hxB, _, _, _, hCoords, _, _⟩ :=
    exists_rectangular_chart_of_independent_scalar_differentials hDim (by simp)
      a.open_target (a.map_source hk) (D.smooth_score i k) (D.smooth_score j k)
      (D.crossing k x hk i j hij hx.1 hx.2)
  let e := a.trans b
  have hxE : x ∈ e.source := ⟨hk, hxB⟩
  have hE (z : M) (hz : z ∈ e.source) (hzi : D.score i z = 0) (hzj : D.score j z = 0) :
      e z = 0 := by
    have hz' := hCoords (show a z ∈ b.source from hz.2)
    have hxi : D.score i x = 0 := hx.1
    have hxj : D.score j x = 0 := hx.2
    change b (a z) = _
    rw [hz']
    simp only [Function.comp_apply, hInv z hz.1, hInv x hk, hzi, hzj, hxi, hxj, sub_zero]
    rfl
  refine ⟨e.source, e.open_source, subset_antisymm ?_ ?_⟩
  · rintro z ⟨hz, hzi, hzj⟩
    exact e.injOn hz hxE ((hE z hz hzi hzj).trans (hE x hxE hx.1 hx.2).symm)
  · rintro z rfl
    exact ⟨hxE, hx⟩

/-- Each distinct pair of scores has finitely many intersections. At
least one is a coordinate circle, so compactness of those intersections
does not require an independent spherical-level construction. -/
public theorem finite_score_zero_inter (i j : Option (Fin D.n)) (hij : i ≠ j) :
    ({x | D.score i x = 0} ∩ {x | D.score j x = 0}).Finite := by
  have hClosed (l : Option (Fin D.n)) : IsClosed {x | D.score l x = 0} :=
    isClosed_eq (D.continuous_score l) continuous_const
  apply IsCompact.finite ?_ (D.isDiscrete_score_zero_inter i j hij)
  cases i with
  | some i => exact (D.isCompact_coordinateCircle_zero i).inter_right (hClosed j)
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j =>
      rw [inter_comm]
      exact (D.isCompact_coordinateCircle_zero j).inter_right (hClosed none)

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

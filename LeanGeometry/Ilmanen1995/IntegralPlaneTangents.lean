module

public import LeanGeometry.Ilmanen1995.FinitePlaneSum
public import LeanGeometry.Ilmanen1995.PrescribedZoomSpatialTangents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # All spatial tangent cones are integer sums of planes

The curvature limit controls angular projection counts even at its atoms.
This argument is specific to two-dimensional curvature energy.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- An entire sum of linear two-planes through zero, including the plane
marks. The density parameter is their total integer multiplicity. -/
@[expose] public def IsIntegralPlaneSum (V : Measure (SurfaceVarifoldPoint E)) (θ : ℝ) : Prop :=
  ∃ (F : Finset (SurfacePlane E)) (n : SurfacePlane E → ℕ),
    (∀ Q, 0 < n Q ↔ Q ∈ F) ∧
    V = ∑ Q ∈ F, (n Q : ℝ≥0∞) • Q.markedArea ∧
    θ = ((∑ Q ∈ F, n Q : ℕ) : ℝ)

private theorem density_eq_sum_of_markedArea
    {V : Measure (SurfaceVarifoldPoint E)} {θ : ℝ} (hθ : 0 ≤ θ)
    (hball : surfaceVarifoldMass V (Metric.ball 0 1) = ENNReal.ofReal (Real.pi * θ))
    (F : Finset (SurfacePlane E)) (n : SurfacePlane E → ℕ)
    (he : V = ∑ Q ∈ F, (n Q : ℝ≥0∞) • Q.markedArea) :
    θ = ((∑ Q ∈ F, n Q : ℕ) : ℝ) := by
  have hm (Q : SurfacePlane E) :
      Q.markedArea (Prod.fst ⁻¹' Metric.ball (0:E) 1) = ENNReal.ofReal Real.pi := by
    have hf : Measurable (fun x : E ↦ (x,Q)) := measurable_id.prodMk measurable_const
    rw [SurfacePlane.markedArea,Measure.map_apply hf
      (measurable_fst Metric.isOpen_ball.measurableSet)]
    change Q.area (Metric.ball 0 1) = _
    rw [Q.area_ball zero_le_one,one_pow,mul_one]
  rw [surfaceVarifoldMass,Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet,he,
    sum_apply] at hball
  simp only [smul_apply,smul_eq_mul,hm,← Finset.sum_mul,← Nat.cast_sum] at hball
  rw [mul_comm Real.pi θ,ENNReal.ofReal_mul hθ] at hball
  have h := (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
    ENNReal.ofReal_ne_top).mp hball
  simpa only [ENNReal.toReal_ofReal hθ,ENNReal.toReal_natCast] using
    congrArg ENNReal.toReal h.symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem sphere_null_all_of_quadratic_ball_mass
    (μ : Measure E) (c : ℝ)
    (hm : ∀ R > 0, μ (Metric.ball 0 R) = ENNReal.ofReal (c*R^2)) :
    ∀ R : ℝ, 0 ≤ R → μ (Metric.sphere 0 R) = 0 := by
  intro R hR
  rcases hR.eq_or_lt with rfl|h
  · have ht : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (c*r^2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (((tendsto_id.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).pow 2).const_mul c)
    apply le_antisymm _ bot_le
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← hm r hr]
    exact measure_mono (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hr))
  exact sphere_eq_zero_of_quadratic_ball_mass _ _ c hm h

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

/-- Every joint spatial tangent (along any convergent sequence) is a
finite sum of whole planes with integer multiplicities. This also holds
at points charged by the limiting squared second fundamental form.
No uniqueness of the collection of planes across subsequences is claimed. -/
public theorem isIntegralPlaneSum_of_vague_spatial_tangent
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {Λ : Measure E} [Λ.Regular]
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (hW : IsWeakStaticSurfaceShrinker W) (x : E) {θ : ℝ} (hp : 0 ≤ θ)
    (hθ : Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball x s) /
      (Real.pi*s^2)) (𝓝[>] 0) (𝓝 θ))
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hzero : Tendsto r atTop (𝓝 0))
    {V : Measure (SurfaceVarifoldPoint E)} [V.Regular]
    (ht : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r i) W) atTop V) :
    IsIntegralPlaneSum V θ := by
  have hm (R : ℝ) (hR : 0 < R) := centered_ball_mass_of_vague_spatial_rescale W V x r hr
    hzero ht hθ hR
  have hmass (R : ℝ) (hR : 0 < R) :
      surfaceVarifoldMass V (Metric.ball 0 R) =
        ((Real.pi*θ).toNNReal : ℝ≥0∞) * ENNReal.ofReal (R^2) := by
    rw [hm R hR,ENNReal.ofReal_mul (mul_nonneg Real.pi_pos.le hp)]
    rfl
  have hstationary := hW.stationary_of_vague_spatialRescale x r hr hzero ht
  have hrad := ae_radialProjection_eq_of_stationary_ball_mass V hstationary _ hmass
  have hs := sphere_null_all_of_quadratic_ball_mass _ _ hm
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero (Eventually.of_forall hr)
  obtain ⟨F,n,hn,he⟩ := eq_sum_markedArea_of_markedBalls
    (fun _ h ↦ finite_marks_of_radial_tangent S h3 hV hΛ hr' ht hrad hs h)
    (fun Q _ h ↦ exists_nat_markedBall_of_radial_tangent S h3 hV hΛ hr' ht hrad hs Q h)
  exact ⟨F,n,hn,he,density_eq_sum_of_markedArea hp (by simpa using hm 1 zero_lt_one) F n he⟩

end LeanGeometry.Ilmanen1995

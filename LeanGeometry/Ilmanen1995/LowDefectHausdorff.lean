module

public import LeanGeometry.Ilmanen1995.LocalHausdorffConvergence
public import LeanGeometry.Ilmanen1995.PositiveDensityOfLowDefect
import LeanGeometry.Ilmanen1995.MaterialLipschitzImageCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Hausdorff convergence of low-defect material slices -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [T2Space M] [SecondCountableTopology M] [BorelSpace M] [IsManifold 𝓘(ℝ,Plane) ∞ M]

/-- No sequence of moving material points can converge to a point away
from the limiting support. The estimate uses the actual defect at unit
remaining time and the local critical inequality at each moving center. -/
public theorem mem_support_of_vague_unit_defect
    (S : ℕ → ProperImmersedSurfaceSlice M E) {W : Measure (SurfaceVarifoldPoint E)}
    [IsFiniteMeasureOnCompacts W]
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun i ↦ (S i).defectLIntegral 1 R) atTop (𝓝 0))
    {z : ℕ → E} (hz : ∀ i, z i ∈ range (S i).position) {x : E}
    (ht : Tendsto z atTop (𝓝 x)) : x ∈ (surfaceVarifoldMass W).support := by
  let μ (i : ℕ) := surfaceVarifoldMass (S i).varifold
  let ν := surfaceVarifoldMass W
  let (i : ℕ) : IsFiniteMeasureOnCompacts (S i).varifold :=
    (S i).isFiniteMeasureOnCompacts_varifold
  let (i : ℕ) : IsFiniteMeasureOnCompacts (μ i) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let : IsFiniteMeasureOnCompacts ν := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hv : VagueMeasureTendsto μ atTop ν := hV.surfaceVarifoldMass
  rw [Metric.nhds_basis_ball.mem_measureSupport]
  intro r hr
  let d := r/4
  let K := Metric.closedBall x (r/2)
  let R := ‖x‖ + r
  have hd : 0 < d := by unfold d; positivity
  have hR : 0 < R := by unfold R; positivity
  have hk : IsCompact K := isCompact_closedBall _ _
  have hku : K ⊆ Metric.ball x r := Metric.closedBall_subset_ball (half_lt_self hr)
  have hur : Metric.ball x r ⊆ Metric.ball 0 R := by
    intro y hy
    rw [Metric.mem_ball,dist_zero_right]
    have h := dist_triangle y x (0:E)
    rw [dist_zero_right,dist_zero_right] at h
    unfold R
    linarith [Metric.mem_ball.mp hy]
  have hf : ν (Metric.ball x r) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall x r).measure_lt_top.ne
      (measure_mono Metric.ball_subset_closedBall)
  let e (i : ℕ) := 2 * (S i).defectEnergy 1 R
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_defectEnergy_of_lintegral S 1 R (hDef R hR)).const_mul 2
  let C := 32/d^2 + R^2/2
  have hC : 0 ≤ C := by unfold C; positivity
  have hb : ∀ᶠ i in atTop, Real.pi ≤ C * (μ i).real K + e i := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds x hd)] with i hi
    let B := Metric.ball (z i) d
    have hb : B ⊆ K := by
      intro y hy
      have h1 : dist y (z i) < r/4 := hy
      have h2 : dist (z i) x < r/4 := hi
      exact Metric.mem_closedBall.mpr (by linarith [dist_triangle y (z i) x])
    have h := (S i).pi_le_mass_and_energy_of_mem_range (hz i) hd
    have hμ : (S i).area.real ((S i).position ⁻¹' B) = (μ i).real B := by
      rw [show μ i = _ from (S i).surfaceVarifoldMass_eq,measureReal_def,measureReal_def,
        Measure.map_apply (S i).proper.continuous.measurable Metric.isOpen_ball.measurableSet]
    rw [hμ] at h
    have hm := (S i).meanCurvatureBallEnergy_le_unit_defect (z i) d R
      (hb.trans (hku.trans hur))
    refine le_trans (b := C * (μ i).real B + e i) ?_
      (add_le_add_left (mul_le_mul_of_nonneg_left
        (measureReal_mono hb hk.measure_lt_top.ne) hC) _)
    refine (h.trans (add_le_add_right hm _)).trans_eq ?_
    change 32 * (μ i).real B/d^2 + (e i + (R^2/2)*(μ i).real B) = _
    unfold C
    ring
  have h := hv.lower_real_open_of_eventual_compact hk Metric.isOpen_ball hku hf hC he hb
  by_contra! hn
  have h0 : ν (Metric.ball x r) = 0 := nonpos_iff_eq_zero.mp hn
  rw [measureReal_def,h0,ENNReal.toReal_zero,mul_zero] at h
  exact Real.pi_pos.not_ge h

/-- Hausdorff convergence on compact windows of the images themselves,
including any exceptional points of the limiting support. -/
public theorem tendstoLocallyHausdorff_of_vague_unit_defect
    (S : ℕ → ProperImmersedSurfaceSlice M E) {W : Measure (SurfaceVarifoldPoint E)}
    [IsFiniteMeasureOnCompacts W]
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun i ↦ (S i).defectLIntegral 1 R) atTop (𝓝 0)) :
    TendstoLocallyHausdorff (fun i ↦ range (S i).position) (surfaceVarifoldMass W).support := by
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  simp_rw [← ProperImmersedSurfaceSlice.support_surfaceVarifoldMass_eq_range]
  apply hV.surfaceVarifoldMass.tendstoLocallyHausdorff
  intro φ hφ z hz x ht
  simp only [ProperImmersedSurfaceSlice.support_surfaceVarifoldMass_eq_range] at hz
  exact mem_support_of_vague_unit_defect (S ∘ φ) (hV.comp hφ)
    (fun R hR ↦ (hDef R hR).comp hφ) hz ht

end LeanGeometry.Ilmanen1995

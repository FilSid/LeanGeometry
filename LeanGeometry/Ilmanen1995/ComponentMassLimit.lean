module

public import LeanGeometry.Ilmanen1995.ComponentCompactness
public import LeanGeometry.Ilmanen1995.WeakComponentLimit
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import Mathlib.Tactic.Positivity

/-! # Interior ball bounds and persistence of the center under component convergence -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p z : E} {a r b s u δ : ℝ}
    {μ : ℕ → Measure E} {ν : Measure E} [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    [IsFiniteMeasureOnCompacts ν]

private theorem limit_lower_open (h : VagueMeasureTendsto μ atTop ν)
    (hl : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, u*r^2 ≤ (μ i).real (Metric.ball z r)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, u*r^2 ≤ ν.real (Metric.ball z r) := by
  obtain ⟨d,hd,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr
  have ht : Tendsto (fun t : ℝ ↦ u*t^2) (𝓝[<] r) (𝓝 (u*r^2)) :=
    (continuous_const.mul (continuous_id.pow 2)).continuousWithinAt
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hr.1] with t htr
  have ht' := hsub (show t ∈ Ioo 0 d from ⟨htr.1,htr.2.trans hr.2⟩)
  have hK := isCompact_closedBall z t
  have hu := h.lower_real_open_of_eventual_compact hK Metric.isOpen_ball
    (Metric.closedBall_subset_ball htr.2)
    (ne_top_of_le_ne_top (isCompact_closedBall z r).measure_lt_top.ne
      (measure_mono Metric.ball_subset_closedBall)) (a := 1) (b := u*t^2) zero_le_one
    (e := fun _ ↦ 0) tendsto_const_nhds (by
      filter_upwards [ht'] with i hi
      simpa only [one_mul,add_zero] using hi.trans
        (measureReal_mono Metric.ball_subset_closedBall hK.measure_lt_top.ne))
  simpa only [one_mul] using hu

omit [∀ i, IsFiniteMeasureOnCompacts (μ i)] in
private theorem limit_hit (h : VagueMeasureTendsto μ atTop ν) (hz : z ∈ ν.support)
    (hr : 0 < r) : ∀ᶠ i in atTop, 0 < μ i (Metric.ball z r) := by
  filter_upwards [h.eventually_support_meets_ball hz hr] with i hi
  obtain ⟨x,hx,hy⟩ := hi
  exact (Measure.mem_support_iff_forall x).mp hy _ (Metric.isOpen_ball.mem_nhds hx)

private theorem limit_upper (h : VagueMeasureTendsto μ atTop ν)
    (hu : ∀ᶠ i in atTop, (μ i).real (Metric.ball z r) ≤ b*r^2)
    (hb : 0 ≤ b) :
    ν.real (Metric.ball z r) ≤ b*r^2 := by
  have hx : ν (Metric.ball z r) ≤ ENNReal.ofReal (b*r^2) := by
    apply measure_open_le_of_vague_tendsto h Metric.isOpen_ball
    filter_upwards [hu] with i hi
    exact (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top
      (isCompact_closedBall z r).measure_lt_top.ne (measure_mono Metric.ball_subset_closedBall))
        (by positivity)).mpr hi
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] {m : ℕ}
variable {X : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {A : ℕ → Fin m → Set M} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {t : ℕ → ℝ}
    {Z : Measure (SurfaceVarifoldPoint E)} [Z.Regular]

private theorem part_hit (j : Fin m)
    (h : VagueMeasureTendsto (fun i ↦ (X i).partVarifold (A i j)) atTop Z)
    (hz : z ∈ (surfaceVarifoldMass Z).support) (hr : 0 < r) :
    ∀ᶠ i in atTop, (A i j ∩ (X i).position ⁻¹' Metric.ball z r).Nonempty := by
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass Z
  filter_upwards [limit_hit h.surfaceVarifoldMass hz hr] with i hi
  rw [mass_part _ _ Metric.isOpen_ball.measurableSet] at hi
  exact MeasureTheory.nonempty_of_measure_ne_zero hi.ne'

private theorem lower_part (j : Fin m)
    (h : VagueMeasureTendsto (fun i ↦ (X i).partVarifold (A i j)) atTop Z)
    (hl : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      u*r^2 ≤ (X i).area.real (A i j ∩ (X i).position ⁻¹' Metric.ball z r)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, u*r^2 ≤ (surfaceVarifoldMass Z).real (Metric.ball z r) := by
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass Z
  let : ∀ i, IsFiniteMeasureOnCompacts (surfaceVarifoldMass ((X i).partVarifold (A i j))) :=
    fun i ↦ by
      let : IsFiniteMeasureOnCompacts ((X i).partVarifold (A i j)) := part_finite
      exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  apply limit_lower_open h.surfaceVarifoldMass
  simpa only [Measure.real,mass_part _ _ Metric.isOpen_ball.measurableSet] using hl

private theorem center_mem (j : Fin m)
    (h : VagueMeasureTendsto (fun i ↦ (X i).partVarifold (A i j)) atTop Z)
    (hl : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      (Real.pi/2)*r^2 ≤ (X i).area.real (A i j ∩ (X i).position ⁻¹' Metric.ball p r)) :
    p ∈ (surfaceVarifoldMass Z).support := by
  rw [Metric.nhds_basis_ball.mem_measureSupport]
  intro r hr
  obtain ⟨s,hs,hm⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 r from Ioo_mem_nhdsGT hr).and
    (lower_part j h hl)).exists
  have hp : 0 < (surfaceVarifoldMass Z).real (Metric.ball p s) :=
    lt_of_lt_of_le (mul_pos (half_pos Real.pi_pos) (sq_pos_of_pos hs.1)) hm
  exact lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp hp).1
    (measure_mono (Metric.ball_subset_ball hs.2.le))

private theorem upper_part (j : Fin m)
    (h : VagueMeasureTendsto (fun i ↦ (X i).partVarifold (A i j)) atTop Z)
    (hb : 0 ≤ b)
    (hu : ∀ᶠ i in atTop, (X i).area.real (A i j ∩ (X i).position ⁻¹' Metric.ball z r) < b*r^2) :
    (surfaceVarifoldMass Z).real (Metric.ball z r) ≤ b*r^2 := by
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass Z
  let : ∀ i, IsFiniteMeasureOnCompacts (surfaceVarifoldMass ((X i).partVarifold (A i j))) :=
    fun i ↦ by
      let : IsFiniteMeasureOnCompacts ((X i).partVarifold (A i j)) := part_finite
      exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  apply limit_upper h.surfaceVarifoldMass _ hb
  filter_upwards [hu] with i hi
  simpa only [Measure.real,mass_part _ _ Metric.isOpen_ball.measurableSet] using hi.le

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995

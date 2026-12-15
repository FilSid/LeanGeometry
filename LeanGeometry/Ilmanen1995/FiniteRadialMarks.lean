module

public import LeanGeometry.Ilmanen1995.RadialProjectionCount
public import LeanGeometry.Ilmanen1995.IntegralFlatTangent
import LeanGeometry.Ilmanen1995.CurvatureAtomConcentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finitely many marks in a unit observation ball -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ

variable [MeasurableSpace E] [BorelSpace E]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

variable {ι : Type*} {l : Filter ι}

/-- In the open unit ball only finitely many marks occur. This conclusion
is about the support of the joint measure, including every support point
over a crossing. The bound uses the total mass on the fivefold ball. -/
public theorem finite_marks_of_radial_concentration [l.NeBot]
    (S : ι → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    {V : Measure (SurfaceVarifoldPoint E)} [V.Regular]
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) l V)
    (h0 : surfaceVarifoldMass V {0} = 0) (hrad : ∀ᵐ q ∂V, q.2.val q.1 = q.1)
    {D : ℝ} (hD : ∀ᶠ i in l, (S i).curvatureEnergyMeasure.real (Metric.closedBall (0:E) 5) ≤ D)
    (hE : ∀ K : Set E, IsCompact K → 0 ∉ K →
      Tendsto (fun i ↦ (S i).curvatureEnergyMeasure K) l (𝓝 0)) :
    ∃ F : Set (SurfacePlane E), F.Finite ∧
      (F.ncard : ℝ≥0∞) * ENNReal.ofReal Real.pi ≤ surfaceVarifoldMass V (Metric.closedBall 0 5) ∧
      ∀ q ∈ V.support, ‖q.1‖ < 1 → q.2 ∈ F := by
  let B := Metric.closedBall (0:E) 5
  let K : Set (SurfaceVarifoldPoint E) := Prod.fst ⁻¹' B
  have hk : IsCompact K := by
    rw [show K = B ×ˢ (univ : Set (SurfacePlane E)) by ext; simp [K]]
    exact (isCompact_closedBall _ _).prod isCompact_univ
  let μ := (V.restrict K).map Prod.snd
  have hμ : μ univ = V K := by
    unfold μ
    rw [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ]
  let : IsFiniteMeasure μ := ⟨hμ.trans_lt hk.measure_lt_top⟩
  obtain ⟨hfin,hbound⟩ := finite_largeAtomSet_ncard_mul_le μ
    (measure_ne_top μ univ) (ENNReal.ofReal_pos.mpr Real.pi_pos)
  rw [hμ] at hbound
  refine ⟨_,hfin,?_,?_⟩
  · rw [surfaceVarifoldMass,Measure.map_apply measurable_fst measurableSet_closedBall]
    exact hbound
  intro q hq hx
  refine ⟨mem_univ _,le_of_not_gt fun hn ↦ ?_⟩
  obtain ⟨U,hs,hU,hu⟩ := ({q.2} : Set (SurfacePlane E)).exists_isOpen_lt_of_lt _ hn
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hs (mem_singleton q.2)))
  let d := min (ρ/2) (1/8)
  obtain ⟨P,hd,hP⟩ := q.2.property
  have hpos (ε : ℝ) (hε : 0 < ε) : 0 < V (projectionUnitCore P ε) :=
    (Measure.mem_support_iff_forall q).mp hq _
      ((isOpen_projectionUnitCore P ε).mem_nhds ⟨hx,by simpa [hP] using hε⟩)
  have hlo := pi_le_projectionUnitCylinder_of_radial_concentration S h3 hV h0 hrad hD hE
    P hd hpos (show 0 < d by unfold d; positivity) (min_le_right _ _)
  refine hu.not_ge (hlo.trans ?_)
  unfold μ
  rw [Measure.map_apply measurable_snd hU.measurableSet,
    Measure.restrict_apply' hk.measurableSet]
  apply measure_mono
  intro z hz
  refine ⟨hsub ?_,?_⟩
  · rw [Metric.mem_ball]
    change dist z.2.val q.2.val < ρ
    rw [dist_eq_norm,← hP]
    exact hz.2.1.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ))
  · change z.1 ∈ Metric.closedBall (0:E) 5
    simpa using hz.1

end LeanGeometry.Ilmanen1995

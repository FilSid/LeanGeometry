module

public import LeanGeometry.Ilmanen1995.ConcentratingAbsoluteCurvature
public import LeanGeometry.Ilmanen1995.DiskNonzeroArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Minimum mass in an angular neighborhood of a radial tangent -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ

variable [MeasurableSpace E] [BorelSpace E]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

variable {ι : Type*} {l : Filter ι}

omit [BorelSpace E] in
private theorem projection_high_null
    {V : Measure (SurfaceVarifoldPoint E)} (hrad : ∀ᵐ q ∂V, q.2.val q.1 = q.1)
    (P : Submodule ℝ E) {ρ : ℝ} (hρ : ρ ≤ 1/8) (δ : ℝ) :
    V ({q : SurfaceVarifoldPoint E | 4 ≤ ‖q.1‖} ∩ projectionTransition P ρ δ) = 0 := by
  suffices h : ∀ᵐ q ∂V, q ∉ {q : SurfaceVarifoldPoint E | 4 ≤ ‖q.1‖} ∩
      projectionTransition P ρ δ by simpa only [not_not,ofPred_mem_eq] using ae_iff.mp h
  filter_upwards [hrad] with q hq h
  have hh : ‖q.2.val - P.starProjection‖ ≤ 1/8 := h.2.2.1.trans hρ
  have h1 := ((q.2.val - P.starProjection).le_opNorm q.1).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  rw [sub_apply,hq] at h1
  have h2 : ‖P.starProjection q.1‖ ≤ 3 := h.2.2.2.1
  have h3 : 4 ≤ ‖q.1‖ := h.1
  linarith only [h1,h2,h3,norm_sub_norm_le q.1 (P.starProjection q.1)]

/-- Vanishing variation of each fixed angular count at a radial limit.
The position cutoff is constant on the only part of the cylinder met by
the limiting measure. Variation of the plane cutoff costs absolute curvature. -/
public theorem tendsto_gradient_of_radial_concentration
    (S : ι → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    {V : Measure (SurfaceVarifoldPoint E)} [V.Regular]
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) l V)
    (h0 : surfaceVarifoldMass V {0} = 0) (hrad : ∀ᵐ q ∂V, q.2.val q.1 = q.1)
    {D : ℝ} (hD : ∀ᶠ i in l, (S i).curvatureEnergyMeasure.real (Metric.closedBall (0:E) 5) ≤ D)
    (hE : ∀ K : Set E, IsCompact K → 0 ∉ K →
      Tendsto (fun i ↦ (S i).curvatureEnergyMeasure K) l (𝓝 0))
    {P : Submodule ℝ E} {ρ δ C : ℝ} {χ : E × (E →L[ℝ] E) → ℝ}
    (e : P ≃ₗᵢ[ℝ] ℂ) (hc : IsProjectionCutoff P.starProjection ρ δ C χ) :
    Tendsto (fun i ↦ ∫ y in Metric.closedBall (0:ℂ) 3,
      ‖fderiv ℝ ((S i).weightedProjectionCount P ρ e χ) y‖) l (𝓝 0) := by
  let (i : ι) : IsFiniteMeasureOnCompacts (S i).varifold :=
    (S i).isFiniteMeasureOnCompacts_varifold
  let A := projectionTransition P ρ δ
  let B := {q : SurfaceVarifoldPoint E | 4 ≤ ‖q.1‖} ∩ A
  let q (i : ι) (m : M) := ((S i).position m,(S i).tangentPlane m)
  have hB : IsCompact B := (isCompact_projectionTransition P ρ δ).inter_left
    (isClosed_le continuous_const continuous_fst.norm)
  have hB0 : V B = 0 := projection_high_null hrad P hc.2.2.2.2.2.2.2.2.1 δ
  have hb : Tendsto (fun i ↦ (S i).varifold B) l (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun b hb ↦ ?_
    filter_upwards [hV.eventually_measure_compact_lt hB (hB0.trans_lt hb)] with i hi using hi.le
  have ha := tendsto_integral_curvature_of_concentration S hV h0 hD hE (fun i ↦ q i ⁻¹' A)
    (fun i ↦ ((S i).proper.continuous.prodMk (S i).continuous_tangentPlane).measurable
      (isCompact_projectionTransition P ρ δ).measurableSet)
    (fun _ _ hm ↦ by simpa using (show ‖(q _ _).1‖ ≤ 5 from hm.1))
  have hu := ((((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hb).mul_const 2).add
    (ha.const_mul 16)).const_mul C
  simp only [comp_def,ENNReal.toReal_zero,zero_mul,mul_zero,add_zero] at hu
  refine tendsto_const_nhds.squeeze' hu
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
  refine Eventually.of_forall fun i ↦ ?_
  rw [(S i).varifold_apply hB.measurableSet]
  exact (S i).integral_gradient_weightedProjectionCount_le_transition (h3 i) e hc

/-- Every angular neighborhood of a mark present inside the unit ball
captures at least a disk's worth of mass in its closed cylinder. -/
public theorem pi_le_projectionUnitCylinder_of_radial_concentration [l.NeBot]
    (S : ι → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    {V : Measure (SurfaceVarifoldPoint E)} [V.Regular]
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) l V)
    (h0 : surfaceVarifoldMass V {0} = 0) (hrad : ∀ᵐ q ∂V, q.2.val q.1 = q.1)
    {D : ℝ} (hD : ∀ᶠ i in l, (S i).curvatureEnergyMeasure.real (Metric.closedBall (0:E) 5) ≤ D)
    (hE : ∀ K : Set E, IsCompact K → 0 ∉ K →
      Tendsto (fun i ↦ (S i).curvatureEnergyMeasure K) l (𝓝 0))
    (P : Submodule ℝ E) (hP : Module.finrank ℝ P = 2)
    (hpos : ∀ ε > 0, 0 < V (projectionUnitCore P ε))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/8) :
    ENNReal.ofReal Real.pi ≤ V (projectionUnitCylinder P ρ) := by
  let (i : ι) : IsFiniteMeasureOnCompacts (S i).varifold :=
    (S i).isFiniteMeasureOnCompacts_varifold
  let basis : OrthonormalBasis (Fin 2) ℝ P := (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
  let e : P ≃ₗᵢ[ℝ] ℂ := basis.repr.trans Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨δ,C,χ,hc⟩ := exists_projection_cutoff (E := E) P.starProjection hρ hρ'
  let f (i : ι) := (S i).weightedProjectionCount P ρ e χ
  have hi (i : ι) := (S i).weightedProjectionCount_area_bounds (h3 i) e hc
  have hf (i : ι) : ContDiff ℝ 1 (f i) :=
    ((S i).weightedProjectionCount_gradient (h3 i) e hc).2.1
  obtain ⟨b,hb,hb'⟩ := exists_between (hpos δ hc.1)
  let c := (1-δ)^2 * b.toReal
  have hb0 : 0 < b.toReal := ENNReal.toReal_pos hb.ne' (hb'.trans_le le_top).ne
  have hc0 : 0 < c := mul_pos (sq_pos_of_pos
    (sub_pos.mpr (hc.2.1.trans_lt (hρ'.trans_lt (by norm_num))))) hb0
  have ha : ∀ᶠ i in l, c ≤ ∫ x in Metric.closedBall (0:ℂ) 1, f i x := by
    filter_upwards [hV.eventually_lt_measure_open (isOpen_projectionUnitCore P δ) hb'] with i h
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (hi i).1)).mp
    unfold c
    rw [ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_toReal (hb'.trans_le le_top).ne]
    exact (mul_le_mul_right h.le _).trans ((hi i).2.2 δ hc.1 le_rfl)
  have hg := tendsto_gradient_of_radial_concentration S h3 hV h0 hrad hD hE e hc
  have hK := isCompact_projectionUnitCylinder P ρ
  refine ENNReal.ofReal_le_of_le_toReal (le_of_not_gt fun h ↦ ?_)
  obtain ⟨d,hd,hd'⟩ := exists_between h
  have hu := hV.eventually_measure_compact_lt hK
    ((ENNReal.lt_ofReal_iff_toReal_lt hK.measure_lt_top.ne).mpr hd)
  have hl := eventually_lt_volume_disk_nonzero f hf hc0 ha hg (ENNReal.toReal_nonneg.trans hd.le) hd'
  obtain ⟨i,hi',hu'⟩ := (hl.and hu).exists
  exact hu'.not_ge (hi'.le.trans ((S i).volume_nonzero_weightedProjectionCount_le (h3 i) e hc))

end LeanGeometry.Ilmanen1995

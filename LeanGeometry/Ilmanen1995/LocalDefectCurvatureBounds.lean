module

public import LeanGeometry.Ilmanen1995.VagueLocalMassBounds
public import LeanGeometry.Ilmanen1995.IntegralSurfaceVarifold
public import LeanGeometry.Ilmanen1995.WeakStaticShrinkerLimit
public import LeanGeometry.Ilmanen1995.MaterialFirstVariationTotalVariation

/-! # Local curvature bounds of the actual normalized material slices -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal Manifold Topology

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace ProperImmersedSurfaceSlice

/-- For a moving observation ball inside a fixed origin ball, the curvature
energy is controlled by local mass on the smaller ball and by the actual
unit-time shrinker defect on the fixed larger ball. -/
public theorem meanCurvatureBallEnergy_le_unit_defect
    (S : ProperImmersedSurfaceSlice M E) (x : E) (r K : ℝ)
    (hsub : Metric.ball x r ⊆ Metric.ball 0 K) :
    (∫ m in S.position ⁻¹' Metric.ball x r, ‖S.meanCurvature m‖^2 ∂S.area) ≤
      2 * S.defectEnergy 1 K + (K^2 / 2) * (surfaceVarifoldMass S.varifold).real
        (Metric.ball x r) := by
  let A := S.position ⁻¹' Metric.ball x r
  let B := S.preimageBall K
  have hAB : A ⊆ B := preimage_mono hsub
  have hAb : MeasurableSet A :=
    (Metric.isOpen_ball.preimage S.proper.continuous).measurableSet
  let : IsFiniteMeasureOnCompacts S.area := S.area_compact_finite
  have hComp := S.proper.isCompact_preimage (isCompact_closedBall (0 : E) K)
  have hIncl : B ⊆ S.position ⁻¹' Metric.closedBall 0 K := preimage_mono Metric.ball_subset_closedBall
  have hInt (f : M → ℝ) (hf : Continuous f) : IntegrableOn f B S.area :=
    (hf.continuousOn.integrableOn_compact' hComp
      (Metric.isClosed_closedBall.preimage S.proper.continuous).measurableSet).mono_set hIncl
  have hH := hInt _ (S.continuous_meanCurvature.norm.pow 2)
  have hD := hInt _ ((S.continuous_residual 1).norm.pow 2)
  have hDC : IntegrableOn (fun m ↦ 2 * ‖S.residual 1 m‖^2) A S.area :=
    (hD.mono_set hAB).const_mul 2
  have hC : IntegrableOn (fun _ : M ↦ K^2/2) A S.area :=
    integrableOn_const (ne_top_of_le_ne_top (S.area_preimageBall_ne_top K) (measure_mono hAB))
  have hp (m : M) (hm : m ∈ A) :
      ‖S.meanCurvature m‖^2 ≤ 2 * ‖S.residual 1 m‖^2 + K^2/2 := by
    have hmK : ‖S.position m‖ < K := by
      have hmB := hAB hm
      change S.position m ∈ Metric.ball 0 K at hmB
      simpa only [Metric.mem_ball, dist_zero_right] using hmB
    have hN : ‖S.normalPosition m‖ ≤ K :=
      (norm_surfaceVarifoldNormalPosition_le (S.position m,S.tangentPlane m)).trans hmK.le
    have hN2 : ‖S.normalPosition m‖^2 ≤ K^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hN 2
    have hDist : ‖S.meanCurvature m‖ ≤ ‖S.residual 1 m‖ + ‖S.normalPosition m‖ / 2 := by
      have hId : S.meanCurvature m = S.residual 1 m - (1/2 : ℝ) • S.normalPosition m := by
        simp [residual,div_eq_mul_inv]
      conv_lhs => rw [hId]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
      ring
    have hs := pow_le_pow_left₀ (norm_nonneg _) hDist 2
    nlinarith only [hs,hN2,sq_nonneg (‖S.residual 1 m‖ - ‖S.normalPosition m‖/2)]
  have hBound := setIntegral_mono_on (hH.mono_set hAB) (hDC.add hC) hAb hp
  change _ ≤ ∫ m in A, (2 * ‖S.residual 1 m‖^2 + K^2/2) ∂S.area at hBound
  rw [integral_add hDC hC,integral_const_mul,setIntegral_const, smul_eq_mul,
    mul_comm (S.area.real A)] at hBound
  have hDmono :=
    setIntegral_mono_set hD (Filter.Eventually.of_forall fun m ↦ sq_nonneg (‖S.residual 1 m‖))
      (Filter.Eventually.of_forall hAB)
  rw [S.surfaceVarifoldMass_eq, measureReal_def,
    Measure.map_apply S.proper.continuous.measurable Metric.isOpen_ball.measurableSet]
  change _ ≤ 2 * (∫ m in B, ‖S.residual 1 m‖^2 ∂S.area) +
    K^2/2 * S.area.real A
  exact hBound.trans (add_le_add_left (mul_le_mul_of_nonneg_left hDmono (by norm_num)) _)

end ProperImmersedSurfaceSlice

omit [MeasurableSpace E] [BorelSpace E] in
/-- The finite local defect energy tends to zero when its nonnegative
integral does. -/
public theorem tendsto_defectEnergy_of_lintegral
    (S : ℕ → ProperImmersedSurfaceSlice M E) (τ R : ℝ)
    (h : Tendsto (fun j ↦ (S j).defectLIntegral τ R) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (S j).defectEnergy τ R) atTop (𝓝 0) := by
  have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  rw [ENNReal.toReal_zero] at hc
  exact hc.congr' (.of_forall fun j ↦ ((S j).defectEnergy_eq_toReal τ R).symm)

variable [T2Space M] [SecondCountableTopology M]

omit [T2Space M] [SecondCountableTopology M] in
/-- The actual projected masses and unit-time curvature energies of a
convergent low-defect sequence are uniformly bounded on each fixed ball. -/
public theorem exists_uniform_local_mass_curvature_of_vague_unit_defect
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (W : Measure (SurfaceVarifoldPoint E))
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R → Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ≥0, ∃ D : ℝ, 0 ≤ D ∧ ∀ j,
      surfaceVarifoldMass (S j).varifold (Metric.ball 0 R) ≤ C ∧
      (S j).meanCurvatureEnergy R ≤ D := by
  let (j : ℕ) : IsFiniteMeasureOnCompacts (S j).varifold :=
    (S j).isFiniteMeasureOnCompacts_varifold
  let (j : ℕ) : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (S j).varifold) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hM := hV.surfaceVarifoldMass
  obtain ⟨C,hC⟩ := hM.exists_uniform_compact_mass (isCompact_closedBall (0:E) R) 0
  have hDlim := tendsto_defectEnergy_of_lintegral S 1 R (hDef R hR)
  obtain ⟨D,hD⟩ := Bornology.IsBounded.exists_norm_le
    (Metric.isBounded_range_of_tendsto _ hDlim)
  refine ⟨C,2*max 0 D + R^2/2 * (C:ℝ), by positivity,?_⟩
  intro j
  have hCj := (measure_mono Metric.ball_subset_closedBall).trans (hC j)
  refine ⟨hCj,?_⟩
  have hCjr : (S j).area.real ((S j).preimageBall R) ≤ (C:ℝ) := by
    have h0 := ENNReal.toReal_mono ENNReal.coe_ne_top hCj
    rw [(S j).surfaceVarifoldMass_eq, Measure.map_apply
      (S j).proper.continuous.measurable Metric.isOpen_ball.measurableSet] at h0
    simpa only [ProperImmersedSurfaceSlice.preimageBall, measureReal_def, ENNReal.coe_toReal] using h0
  have hDjAbs : |(S j).defectEnergy 1 R| ≤ D := by
    simpa only [Real.norm_eq_abs] using hD _ (mem_range_self j)
  have hDj : (S j).defectEnergy 1 R ≤ max 0 D :=
    (le_abs_self _).trans (hDjAbs.trans (le_max_right _ _))
  refine ((S j).meanCurvatureEnergy_le_defectEnergy 1 R).trans ?_
  have hCoef : (2 * (1:ℝ))⁻¹^2 * (2 * R^2) = R^2/2 := by ring
  rw [hCoef]
  gcongr


omit [T2Space M] [SecondCountableTopology M] in
/-- On every relatively compact ambient Borel set, normalized low-defect
slices have uniform mass and genuine local vector-measure total variation
bounds, including all terms of the sequence. -/
public theorem exists_uniform_local_firstVariation_of_vague_unit_defect
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R → Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    {U : Set E} (hU : MeasurableSet U) (hUc : IsCompact (closure U)) :
    ∃ C : ℝ≥0, ∃ B : ℝ≥0, ∀ j,
      surfaceVarifoldMass (S j).varifold U ≤ C ∧
      ((S j).localFirstVariation U).variation univ ≤ B := by
  obtain ⟨r,hr⟩ := hUc.isBounded.subset_ball (0:E)
  let R := max 1 r
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left 1 r)
  have hUR : U ⊆ Metric.ball 0 R :=
    subset_closure.trans (hr.trans (Metric.ball_subset_ball (le_max_right 1 r)))
  obtain ⟨C,D,hD,hu⟩ := exists_uniform_local_mass_curvature_of_vague_unit_defect S W hV hDef R hR
  let b : ℝ := Real.sqrt D * Real.sqrt (C:ℝ)
  refine ⟨C, b.toNNReal, fun j ↦ ?_⟩
  have hMass := (measure_mono hUR).trans (hu j).1
  have hMassR : (surfaceVarifoldMass (S j).varifold).real U ≤ (C:ℝ) := by
    simpa only [measureReal_def, ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top hMass
  let T := S j
  let : IsFiniteMeasureOnCompacts T.area := T.area_compact_finite
  have hComp := T.proper.isCompact_preimage (isCompact_closedBall (0:E) R)
  have hInt : IntegrableOn (fun x ↦ ‖T.meanCurvature x‖^2) (T.preimageBall R) T.area :=
    ((T.continuous_meanCurvature.norm.pow 2).continuousOn.integrableOn_compact' hComp
      (Metric.isClosed_closedBall.preimage T.proper.continuous).measurableSet).mono_set
      (preimage_mono Metric.ball_subset_closedBall)
  have hE : (∫ x in T.position ⁻¹' U, ‖T.meanCurvature x‖^2 ∂T.area) ≤ D :=
    (setIntegral_mono_set hInt (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
      (Filter.Eventually.of_forall (preimage_mono hUR))).trans (hu j).2
  refine ⟨hMass,(T.localFirstVariation_variation_le_sqrt_massEnergy hU hUc).trans ?_⟩
  change _ ≤ ENNReal.ofReal b
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul (Real.sqrt_le_sqrt hE) (Real.sqrt_le_sqrt hMassR)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.Ilmanen1995.MaterialMeanCurvatureNormality
public import LeanGeometry.Ilmanen1995.MaterialCurvatureRadonMeasure
public import LeanGeometry.Ilmanen1995.SmoothRadialCutoff
public import LeanGeometry.Ilmanen1995.WeakDilationBrakke
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radial first-variation bound for the material mean-curvature energy -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold mod ∞ M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1200000 in
/-- A radial cutoff transfers the mixed term of the actual squared
shrinker defect to first variation. A nonpositive tangent derivative of
the cutoff leaves only the dimension term in the resulting area bound. -/
public theorem meanCurvatureEnergy_le_defectEnergy_add_area_of_cutoff
    (S : ProperImmersedSurfaceSlice M E) {s r R : ℝ} (hs : 0 < s) (hrR : r ≤ R)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hRange : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1)
    (hOne : EqOn ψ 1 (Metric.ball 0 r)) (hSupp : tsupport ψ ⊆ Metric.ball 0 R)
    (hRadial : ∀ q : SurfaceVarifoldPoint E, fderiv ℝ ψ q.1 (q.2.val q.1) ≤ 0) :
    S.meanCurvatureEnergy r ≤ S.defectEnergy s R + (2 / s) * S.area.real (S.preimageBall R) := by
  let := S.area_compact_finite
  let B := S.preimageBall R
  let A := S.preimageBall r
  let w (x : M) := ψ (S.position x)
  let h (x : M) := ‖S.meanCurvature x‖ ^ 2
  let z (x : M) := ‖S.residual s x‖ ^ 2
  let p (x : M) := ⟪S.meanCurvature x,S.position x⟫_ℝ
  let wh (x : M) := w x * h x
  let wz (x : M) := w x * z x
  let wp (x : M) := w x * p x
  let Y (y : E) := ψ y • y
  let graph (x : M) : SurfaceVarifoldPoint E := (S.position x,S.tangentPlane x)
  let d (x : M) := surfaceVarifoldDivergence Y (graph x)
  have hY : ContDiff ℝ 1 Y := hψ.smul contDiff_id
  have hYS : tsupport Y ⊆ tsupport ψ := tsupport_smul_subset_left ψ id
  have hYc : HasCompactSupport Y := (isCompact_closedBall (0 : E) R).of_isClosed_subset
    (isClosed_tsupport Y) (hYS.trans (hSupp.trans Metric.ball_subset_closedBall))
  have hA : MeasurableSet A := S.proper.continuous.measurable measurableSet_ball
  have hAB : A ⊆ B := preimage_mono (Metric.ball_subset_ball hrR)
  have hI {f : M → ℝ} (hf : Continuous f) : IntegrableOn f B S.area := by
    have hK := isCompact_closedBall (0 : E) R
    exact (hf.continuousOn.integrableOn_compact' (S.proper.isCompact_preimage hK)
      (S.proper.continuous.measurable hK.measurableSet)).mono_set
      (preimage_mono Metric.ball_subset_closedBall)
  have hw : Continuous w := hψ.continuous.comp S.proper.continuous
  have hh : Continuous h := S.continuous_meanCurvature.norm.pow 2
  have hz : Continuous z := (S.continuous_residual s).norm.pow 2
  have hp : Continuous p := S.continuous_meanCurvature.inner S.proper.continuous
  have hgraph : Continuous graph := S.proper.continuous.prodMk S.continuous_tangentPlane
  have hWI : IntegrableOn wh B S.area := hI (hw.mul hh)
  have hZI : IntegrableOn wz B S.area := hI (hw.mul hz)
  have hPI : IntegrableOn wp B S.area := hI (hw.mul hp)
  have hDI : IntegrableOn d B S.area := hI ((continuous_surfaceVarifoldDivergence hY).comp hgraph)
  have hPair (x : M) : ⟪S.meanCurvature x,Y (S.position x)⟫_ℝ = wp x :=
    real_inner_smul_right _ _ _
  have hwZero (x : M) (hx : x ∉ B) : w x = 0 := by
    by_contra h
    exact hx (hSupp (subset_tsupport _ h))
  have hFirst : (∫ x in B, d x ∂S.area) = -(∫ x in B, wp x ∂S.area) := by
    have hv := S.firstVariation_eq hY hYc
    change (∫ q, surfaceVarifoldDivergence Y q ∂(S.area.map graph)) =
      -(∫ x, ⟪S.meanCurvature x,Y (S.position x)⟫_ℝ ∂S.area) at hv
    rw [integral_map hgraph.measurable.aemeasurable
      (continuous_surfaceVarifoldDivergence hY).aestronglyMeasurable] at hv
    simp_rw [hPair] at hv
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (μ := S.area) (s := B) (f := d) (fun x hx ↦
      surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport
        (q := graph x) (fun h ↦ hx (hSupp (hYS h)))),
      setIntegral_eq_integral_of_forall_compl_eq_zero (μ := S.area) (s := B) (f := wp) (fun x hx ↦ by
        simp [wp, hwZero x hx])]
    exact hv
  have hLower : (∫ x in A, h x ∂S.area) ≤ ∫ x in B, wh x ∂S.area := by
    have hEq : (∫ x in A, h x ∂S.area) = ∫ x in A, wh x ∂S.area := by
      apply setIntegral_congr_fun hA
      intro x hx
      have hw₁ : w x = 1 := hOne hx
      simp [wh,hw₁]
    rw [hEq]
    exact setIntegral_mono_set hWI (.of_forall fun x ↦ mul_nonneg (hRange _).1 (sq_nonneg _))
      (.of_forall hAB)
  have hUpper : (∫ x in B, wz x ∂S.area) ≤ ∫ x in B, z x ∂S.area :=
    integral_mono hZI (hI hz) (fun x ↦ mul_le_of_le_one_left (sq_nonneg _) (hRange _).2)
  have hDiv : (∫ x in B, d x ∂S.area) ≤ 2 * S.area.real B := by
    have hpt (x : M) : d x ≤ 2 := by
      change surfaceVarifoldDivergence (fun y ↦ ψ y • y) (graph x) ≤ _
      rw [surfaceVarifoldDivergence_smul_position hψ.differentiable_one]
      linarith [(hRange (graph x).1).2, hRadial (graph x)]
    have hb := integral_mono hDI (hI (continuous_const (y := (2 : ℝ)))) hpt
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hb
  have hCoef : 2 * (2 * s)⁻¹ = s⁻¹ := by field_simp [hs.ne']
  have hPoint (x : M) : wh x ≤ wz x - s⁻¹ * wp x := by
    have hNonneg : 0 ≤ w x * (((2 * s)⁻¹) ^ 2 * ‖S.normalPosition x‖ ^ 2) :=
      mul_nonneg (hRange _).1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    calc
      wh x ≤ wh x + w x * (((2 * s)⁻¹) ^ 2 * ‖S.normalPosition x‖ ^ 2) :=
        le_add_of_nonneg_right hNonneg
      _ = wz x - s⁻¹ * wp x := by
        dsimp only [wh,wz,wp,h,z,p]
        rw [S.norm_residual_sq_eq, hCoef]
        ring
  have hInt := integral_mono hWI (hZI.sub (hPI.const_mul s⁻¹)) hPoint
  change (∫ x in B, wh x ∂S.area) ≤ ∫ x in B, wz x - s⁻¹ * wp x ∂S.area at hInt
  rw [integral_sub hZI (hPI.const_mul s⁻¹), integral_const_mul] at hInt
  calc
    S.meanCurvatureEnergy r ≤ ∫ x in B, wh x ∂S.area := hLower
    _ ≤ (∫ x in B, wz x ∂S.area) - s⁻¹ * (∫ x in B, wp x ∂S.area) := hInt
    _ = (∫ x in B, wz x ∂S.area) + s⁻¹ * (∫ x in B, d x ∂S.area) := by rw [hFirst]; ring
    _ ≤ (∫ x in B, z x ∂S.area) + s⁻¹ * (2 * S.area.real B) :=
      add_le_add hUpper (mul_le_mul_of_nonneg_left hDiv (inv_nonneg.mpr hs.le))
    _ = S.defectEnergy s R + (2 / s) * S.area.real (S.preimageBall R) := by
      rw [defectEnergy, div_eq_mul_inv]
      change (∫ x in B, z x ∂S.area) + _ = (∫ x in B, z x ∂S.area) + _
      ring

/-- The same bound stated directly for the actual curvature measure and
nonnegative defect integral. -/
public theorem meanCurvatureEnergyMeasure_le_defectLIntegral_add_area_of_cutoff
    (S : ProperImmersedSurfaceSlice M E) {s r R : ℝ} (hs : 0 < s) (hrR : r ≤ R)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hRange : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1)
    (hOne : EqOn ψ 1 (Metric.ball 0 r)) (hSupp : tsupport ψ ⊆ Metric.ball 0 R)
    (hRadial : ∀ q : SurfaceVarifoldPoint E, fderiv ℝ ψ q.1 (q.2.val q.1) ≤ 0) :
    S.meanCurvatureEnergyMeasure (Metric.ball 0 r) ≤
      S.defectLIntegral s R + ENNReal.ofReal (2 / s) * S.area (S.preimageBall R) := by
  have h := ENNReal.ofReal_le_ofReal
    (S.meanCurvatureEnergy_le_defectEnergy_add_area_of_cutoff hs hrR hψ hRange hOne hSupp hRadial)
  rw [← S.meanCurvatureEnergyMeasure_ball_origin, S.defectEnergy_eq_toReal, measureReal_def,
    ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (S.defectLIntegral_ne_top s R),
    ENNReal.ofReal_toReal (S.area_preimageBall_ne_top R)] at h
  exact h

/-- The actual material mean curvature on the open ball of radius `2R`
is bounded by the shrinker defect and the area in the open ball of
radius `3R`. The two-dimensional area coefficient is exactly `2 / s`. -/
public theorem meanCurvatureEnergy_le_defectEnergy_add_area
    (S : ProperImmersedSurfaceSlice M E) {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    S.meanCurvatureEnergy (2*R) ≤
      S.defectEnergy s (3*R) + (2 / s) * S.area.real (S.preimageBall (3*R)) := by
  obtain ⟨ψ,hψ,hRange,hOne,hSupp,_,hRadial⟩ := exists_smooth_radial_cutoff (E := E) R hR
  refine S.meanCurvatureEnergy_le_defectEnergy_add_area_of_cutoff hs (by linarith)
    (hψ.of_le (by simp)) hRange hOne hSupp fun q ↦ ?_
  obtain ⟨L,_,hL⟩ := q.2.property
  rw [← hL]
  exact hRadial L q.1

/-- The actual mean-curvature energy measure obeys the radial estimate
on the same two open balls, including all material sheets. -/
public theorem meanCurvatureEnergyMeasure_le_defectLIntegral_add_area
    (S : ProperImmersedSurfaceSlice M E) {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    S.meanCurvatureEnergyMeasure (Metric.ball 0 (2*R)) ≤
      S.defectLIntegral s (3*R) + ENNReal.ofReal (2 / s) * S.area (S.preimageBall (3*R)) := by
  obtain ⟨ψ,hψ,hRange,hOne,hSupp,_,hRadial⟩ := exists_smooth_radial_cutoff (E := E) R hR
  refine S.meanCurvatureEnergyMeasure_le_defectLIntegral_add_area_of_cutoff hs (by linarith)
    (hψ.of_le (by simp)) hRange hOne hSupp fun q ↦ ?_
  obtain ⟨L,_,hL⟩ := q.2.property
  rw [← hL]
  exact hRadial L q.1

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

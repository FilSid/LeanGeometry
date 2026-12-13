module

public import LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
public import LeanGeometry.Ilmanen1995.WeakVarifoldFirstVariation
public import LeanGeometry.Ilmanen1995.ChartShrinker
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Local estimates for the actual shrinker defect of an immersed slice -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "planeModel" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The normal displacement from the origin on the position–plane carrier. -/
@[expose] public def surfaceVarifoldNormalPosition (q : SurfaceVarifoldPoint E) : E :=
  q.1 - q.2.val q.1

public theorem continuous_surfaceVarifoldNormalPosition :
    Continuous (surfaceVarifoldNormalPosition (E := E)) :=
  continuous_fst.sub ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_fst)

public theorem norm_surfaceVarifoldNormalPosition_le (q : SurfaceVarifoldPoint E) :
    ‖surfaceVarifoldNormalPosition q‖ ≤ ‖q.1‖ := by
  obtain ⟨L, -, hL⟩ := q.2.property
  change ‖q.1 - q.2.val q.1‖ ≤ ‖q.1‖
  rw [← hL, ← L.starProjection_orthogonal_val]
  exact Lᗮ.norm_starProjection_apply_le _

/-- Test the normal displacement against an ambient vector field. -/
@[expose] public def surfaceVarifoldDriftTest (Y : E → E) (q : SurfaceVarifoldPoint E) : ℝ :=
  ⟪surfaceVarifoldNormalPosition q, Y q.1⟫_ℝ

public theorem continuous_surfaceVarifoldDriftTest {Y : E → E} (hY : Continuous Y) :
    Continuous (surfaceVarifoldDriftTest Y) :=
  continuous_surfaceVarifoldNormalPosition.inner (hY.comp continuous_fst)

public theorem hasCompactSupport_surfaceVarifoldDriftTest {Y : E → E}
    (hY : HasCompactSupport Y) : HasCompactSupport (surfaceVarifoldDriftTest Y) := by
  change IsCompact (closure (support (surfaceVarifoldDriftTest Y)))
  refine (isProperMap_fst_of_compactSpace.isCompact_preimage hY).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (isClosed_closure.preimage continuous_fst))
  intro q hq
  by_contra hn
  have hz : Y q.1 = 0 := notMem_support.mp (fun h ↦ hn (subset_tsupport Y h))
  exact hq (by simp [surfaceVarifoldDriftTest, hz])

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  (S : ProperImmersedSurfaceSlice M E)

@[expose] public noncomputable def tangentPlane : M → SurfacePlane E :=
  materialSurfacePlane S.charts S.inverse S.cover S.position S.frameIndependent

@[expose] public noncomputable def normalPosition (x : M) : E :=
  surfaceVarifoldNormalPosition (S.position x, S.tangentPlane x)

/-- Mean curvature plus the normal shrinker drift at remaining time `τ`. -/
@[expose] public noncomputable def residual (τ : ℝ) (x : M) : E :=
  S.meanCurvature x + (2 * τ)⁻¹ • S.normalPosition x

omit [FiniteDimensional ℝ E] in
private theorem transitions_one (i j : ℕ) :
    ContDiffOn ℝ 1 ((S.charts i).symm.trans (S.charts j))
      ((S.charts i).symm.trans (S.charts j)).source :=
  (S.transitions i j).of_le (by norm_num)

public theorem continuous_tangentPlane : Continuous S.tangentPlane :=
  continuous_materialSurfacePlane S.charts S.inverse S.cover S.position S.frameIndependent
    S.inverse_eq S.transitions_one S.smooth

public theorem continuous_normalPosition : Continuous S.normalPosition :=
  continuous_surfaceVarifoldNormalPosition.comp
    (S.proper.continuous.prodMk S.continuous_tangentPlane)

public theorem continuous_residual (τ : ℝ) : Continuous (S.residual τ) :=
  S.continuous_meanCurvature.add (S.continuous_normalPosition.const_smul _)

/-- The material residual equals the curvature-and-normal formula in every
chart, with the same center and normalization as the scaled Gaussian defect. -/
public theorem residual_eq_chart (τ : ℝ) {i : ℕ} {z : Plane} (hz : z ∈ (S.charts i).target) :
    S.residual τ (S.inverse i z) = chartShrinkerResidual τ (S.position ∘ S.inverse i) frame 0 z := by
  have hy := S.inverse_eq i hz
  have hx : S.inverse i z ∈ (S.charts i).source := by
    rw [hy]
    exact (S.charts i).map_target hz
  have hc : S.charts i (S.inverse i z) = z := by
    rw [hy]
    exact (S.charts i).right_inv hz
  have hH := materialMeanCurvature_eq_chart S.charts S.inverse S.cover S.position
    S.inverse_eq S.transitions S.smooth S.frameIndependent hx
  rw [hc] at hH
  have hP := congrArg Subtype.val
    (materialSurfacePlane_eq_chart S.charts S.inverse S.cover S.position S.frameIndependent
      S.inverse_eq S.transitions_one S.smooth hx)
  change (S.tangentPlane (S.inverse i z)).val =
    (Submodule.span ℝ (range (fun j ↦ fderiv ℝ (S.position ∘ S.inverse i)
      (S.charts i (S.inverse i z)) (frame j)))).starProjection at hP
  rw [hc] at hP
  change S.meanCurvature (S.inverse i z) + (2 * τ)⁻¹ •
      (S.position (S.inverse i z) - (S.tangentPlane (S.inverse i z)).val (S.position (S.inverse i z))) = _
  rw [hP, ← Submodule.starProjection_orthogonal_val]
  rw [show S.meanCurvature (S.inverse i z) = _ from hH]
  simp [chartShrinkerResidual, chartNormalPosition]

/-- The actual material preimage of the open ball at the normalized center. -/
@[expose] public def preimageBall (R : ℝ) : Set M := S.position ⁻¹' Metric.ball 0 R

/-- The real local squared residual integral, with material multiplicity. -/
@[expose] public noncomputable def defectEnergy (τ R : ℝ) : ℝ :=
  ∫ x in S.preimageBall R, ‖S.residual τ x‖ ^ 2 ∂S.area

/-- The extended nonnegative local squared residual integral. -/
@[expose] public noncomputable def defectLIntegral (τ R : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in S.preimageBall R, ENNReal.ofReal (‖S.residual τ x‖ ^ 2) ∂S.area

/-- The actual local squared material mean-curvature integral. -/
@[expose] public noncomputable def meanCurvatureEnergy (R : ℝ) : ℝ :=
  ∫ x in S.preimageBall R, ‖S.meanCurvature x‖ ^ 2 ∂S.area

variable [BorelSpace M]

private theorem integrableOn_ball (R : ℝ) {f : M → ℝ} (hf : Continuous f) :
    IntegrableOn f (S.preimageBall R) S.area := by
  let := S.area_compact_finite
  have hK := S.proper.isCompact_preimage (isCompact_closedBall (0 : E) R)
  have hKm : MeasurableSet (S.position ⁻¹' Metric.closedBall 0 R) :=
    (Metric.isClosed_closedBall.preimage S.proper.continuous).measurableSet
  exact (hf.continuousOn.integrableOn_compact' hK hKm).mono_set
    (preimage_mono Metric.ball_subset_closedBall)

public theorem defectLIntegral_ne_top (τ R : ℝ) : S.defectLIntegral τ R ≠ ⊤ := by
  have hi := S.integrableOn_ball R ((S.continuous_residual τ).norm.pow 2)
  apply ne_of_lt
  refine lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _) ?_
  exact hi.hasFiniteIntegral

public theorem defectEnergy_eq_toReal (τ R : ℝ) :
    S.defectEnergy τ R = (S.defectLIntegral τ R).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (((S.continuous_residual τ).norm.pow 2).aestronglyMeasurable)

omit [FiniteDimensional ℝ E] in
private theorem measurableSet_preimageBall (R : ℝ) : MeasurableSet (S.preimageBall R) :=
  (Metric.isOpen_ball.preimage S.proper.continuous).measurableSet

omit [BorelSpace M] in
/-- The material area of the open ball is finite by properness and local
finiteness of the Gram measure. -/
public theorem area_preimageBall_ne_top (R : ℝ) : S.area (S.preimageBall R) ≠ ⊤ := by
  let := S.area_compact_finite
  exact ne_of_lt ((measure_mono (preimage_mono Metric.ball_subset_closedBall)).trans_lt
    (S.proper.isCompact_preimage (isCompact_closedBall (0 : E) R)).measure_lt_top)

/-- The local mean-curvature energy is bounded by twice the local defect
energy plus the explicit normal-displacement contribution. -/
public theorem meanCurvatureEnergy_le_defectEnergy (τ R : ℝ) :
    S.meanCurvatureEnergy R ≤
      2 * S.defectEnergy τ R + (2 * τ)⁻¹ ^ 2 * (2 * R ^ 2) * S.area.real (S.preimageBall R) := by
  let c : ℝ := (2 * τ)⁻¹
  have hH := S.integrableOn_ball R (S.continuous_meanCurvature.norm.pow 2)
  have hD := S.integrableOn_ball R ((S.continuous_residual τ).norm.pow 2)
  have hDc : IntegrableOn (fun x ↦ 2 * ‖S.residual τ x‖ ^ 2) (S.preimageBall R) S.area :=
    hD.const_mul 2
  have hC : IntegrableOn (fun _ : M ↦ c ^ 2 * (2 * R ^ 2)) (S.preimageBall R) S.area :=
    integrableOn_const (S.area_preimageBall_ne_top R)
  have hP (x : M) (hx : x ∈ S.preimageBall R) :
      ‖S.meanCurvature x‖ ^ 2 ≤ 2 * ‖S.residual τ x‖ ^ 2 + c ^ 2 * (2 * R ^ 2) := by
    have hxR : ‖S.position x‖ < R := by simpa [preimageBall, Metric.mem_ball, dist_zero_right] using hx
    have hN : ‖S.normalPosition x‖ ≤ R :=
      (norm_surfaceVarifoldNormalPosition_le (S.position x, S.tangentPlane x)).trans hxR.le
    have hBound : ‖S.meanCurvature x‖ ≤ ‖S.residual τ x‖ + |c| * R := by
      calc
        _ = ‖S.residual τ x - c • S.normalPosition x‖ := by
          congr 1
          exact (add_sub_cancel_right _ _).symm
        _ ≤ ‖S.residual τ x‖ + ‖c • S.normalPosition x‖ := norm_sub_le _ _
        _ ≤ ‖S.residual τ x‖ + |c| * R := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hN (abs_nonneg c)) _
    have hp := pow_le_pow_left₀ (norm_nonneg (S.meanCurvature x)) hBound 2
    have hc2 : (|c| * R) ^ 2 = c ^ 2 * R ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith only [hp, hc2, sq_nonneg (‖S.residual τ x‖ - |c| * R)]
  have hBound := setIntegral_mono_on hH (hDc.add hC) (S.measurableSet_preimageBall R) hP
  change (∫ x in S.preimageBall R, ‖S.meanCurvature x‖ ^ 2 ∂S.area) ≤
    ∫ x in S.preimageBall R, (2 * ‖S.residual τ x‖ ^ 2) + c ^ 2 * (2 * R ^ 2) ∂S.area at hBound
  rw [integral_add hDc hC, integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (S.area.real _)] at hBound
  exact hBound

private theorem abs_setIntegral_inner_le (R : ℝ) {f g : M → E}
    (hf : Continuous f) (hg : Continuous g) :
    |∫ x in S.preimageBall R, ⟪f x, g x⟫_ℝ ∂S.area| ≤
      Real.sqrt (∫ x in S.preimageBall R, ‖f x‖ ^ 2 ∂S.area) *
        Real.sqrt (∫ x in S.preimageBall R, ‖g x‖ ^ 2 ∂S.area) := by
  let ν := S.area.restrict (S.preimageBall R)
  have hF : MemLp f 2 ν := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    (S.integrableOn_ball R (hf.norm.pow 2))
  have hG : MemLp g 2 ν := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2
    (S.integrableOn_ball R (hg.norm.pow 2))
  have hc : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := integral_mul_norm_le_Lp_mul_Lq hc (by simpa using hF) (by simpa using hG)
  have hInt : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) ν := S.integrableOn_ball R (hf.norm.mul hg.norm)
  have hPair := norm_integral_le_of_norm_le (f := fun x ↦ ⟪f x, g x⟫_ℝ) hInt
    (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (f x) (g x))
  rw [Real.norm_eq_abs] at hPair
  refine hPair.trans ?_
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using hcs

omit [FiniteDimensional ℝ E] [BorelSpace M] in
private theorem setIntegral_pairing_eq {Y : E → E} {R : ℝ}
    (hYS : tsupport Y ⊆ Metric.ball 0 R) (f : M → E) :
    (∫ x in S.preimageBall R, ⟪f x, Y (S.position x)⟫_ℝ ∂S.area) =
      ∫ x, ⟪f x, Y (S.position x)⟫_ℝ ∂S.area := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : Y (S.position x) = 0 :=
    notMem_support.mp (fun h ↦ hx (hYS (subset_tsupport Y h)))
  rw [hz, inner_zero_right]

variable [MeasurableSpace E]

/-- The position–plane pushforward of the actual Gram measure. -/
@[expose] public noncomputable def varifold : Measure (SurfaceVarifoldPoint E) :=
  immersedMaterialSurfaceVarifold S.charts S.inverse S.cover S.position S.frameIndependent S.area

variable [BorelSpace E]

public theorem surfaceVarifoldMass_eq : surfaceVarifoldMass S.varifold = S.area.map S.position :=
  surfaceVarifoldMass_immersedMaterialSurfaceVarifold S.charts S.inverse S.cover S.position
    S.frameIndependent S.inverse_eq S.transitions_one S.smooth S.area S.proper.continuous.measurable

/-- The position–plane measure of the slice is finite on compact sets. -/
public theorem isFiniteMeasureOnCompacts_varifold : IsFiniteMeasureOnCompacts S.varifold := by
  let := S.area_compact_finite
  exact isFiniteMeasureOnCompacts_materialSurfaceVarifold S.area S.proper S.proper.continuous.measurable
    S.continuous_tangentPlane.measurable

variable [T2Space M] [SecondCountableTopology M] [IsManifold planeModel ∞ M]

/-- The actual first variation of the slice is its negative mean-curvature
pairing on the material surface. -/
public theorem firstVariation_eq {Y : E → E} (hY : ContDiff ℝ 1 Y) (hYc : HasCompactSupport Y) :
    surfaceVarifoldFirstVariation S.varifold Y =
      -(∫ x, ⟪S.meanCurvature x, Y (S.position x)⟫_ℝ ∂S.area) := by
  let := S.area_compact_finite
  exact (firstVariation_immersedMaterialSurfaceVarifold S.charts S.inverse S.cover S.position
    S.proper S.chartSmooth S.inverseMeasurable S.inverse_eq S.transitions S.smooth
    S.frameIndependent S.area S.area_chart Y hY hYc).2.2

/-- Sup-norm test bound for total variation on the open ambient ball. -/
public theorem abs_firstVariation_le_ball {Y : E → E} (hY : ContDiff ℝ 1 Y)
    {R B : ℝ} (hYS : tsupport Y ⊆ Metric.ball 0 R)
    (hB : 0 ≤ B) (hBound : ∀ y ∈ Metric.ball (0 : E) R, ‖Y y‖ ≤ B) :
    |surfaceVarifoldFirstVariation S.varifold Y| ≤
      B * Real.sqrt (S.meanCurvatureEnergy R) * Real.sqrt (S.area.real (S.preimageBall R)) := by
  have hYc : HasCompactSupport Y := (isCompact_closedBall (0 : E) R).of_isClosed_subset
    (isClosed_tsupport Y) (hYS.trans Metric.ball_subset_closedBall)
  have hZ := hY.continuous.comp S.proper.continuous
  have hQ := S.abs_setIntegral_inner_le R S.continuous_meanCurvature hZ
  simp only [Function.comp_apply] at hQ
  rw [S.setIntegral_pairing_eq hYS] at hQ
  have hQbound : (∫ x in S.preimageBall R, ‖Y (S.position x)‖ ^ 2 ∂S.area) ≤
      B ^ 2 * S.area.real (S.preimageBall R) := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (S.integrableOn_ball R (hZ.norm.pow 2))
      (integrableOn_const (S.area_preimageBall_ne_top R)) (S.measurableSet_preimageBall R) ?_
    exact fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hBound _ hx) _
  rw [S.firstVariation_eq hY hYc, abs_neg]
  refine hQ.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQbound) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB]
  rw [mul_left_comm, mul_assoc, meanCurvatureEnergy]

/-- Difference between true first variation and the shrinker drift is
bounded by the actual local defect and the spatial test's squared norm. -/
public theorem abs_firstVariation_sub_drift_le {Y : E → E} (hY : ContDiff ℝ 1 Y)
    {R : ℝ} (hYS : tsupport Y ⊆ Metric.ball 0 R) (τ : ℝ) :
    |surfaceVarifoldFirstVariation S.varifold Y -
      (2 * τ)⁻¹ * (∫ q, surfaceVarifoldDriftTest Y q ∂S.varifold)| ≤
      Real.sqrt (S.defectEnergy τ R) *
        Real.sqrt (∫ y, ‖Y y‖ ^ 2 ∂surfaceVarifoldMass S.varifold) := by
  let Z : M → E := Y ∘ S.position
  let c : ℝ := (2 * τ)⁻¹
  have hZ : Continuous Z := hY.continuous.comp S.proper.continuous
  have hYc : HasCompactSupport Y := (isCompact_closedBall (0 : E) R).of_isClosed_subset
    (isClosed_tsupport Y) (hYS.trans Metric.ball_subset_closedBall)
  have hQ := S.abs_setIntegral_inner_le R (S.continuous_residual τ) hZ
  have hgraph : Continuous (fun x ↦ (S.position x, S.tangentPlane x)) :=
    S.proper.continuous.prodMk S.continuous_tangentPlane
  have hd : (∫ q, surfaceVarifoldDriftTest Y q ∂S.varifold) =
      ∫ x, ⟪S.normalPosition x, Z x⟫_ℝ ∂S.area :=
    integral_map hgraph.measurable.aemeasurable
      (continuous_surfaceVarifoldDriftTest hY.continuous).aestronglyMeasurable
  have hn : (∫ y, ‖Y y‖ ^ 2 ∂surfaceVarifoldMass S.varifold) =
      ∫ x in S.preimageBall R, ‖Z x‖ ^ 2 ∂S.area := by
    rw [S.surfaceVarifoldMass_eq]
    have hYn : Continuous (fun y ↦ ‖Y y‖ ^ 2) := hY.continuous.norm.pow 2
    rw [integral_map S.proper.continuous.measurable.aemeasurable hYn.aestronglyMeasurable]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : Y (S.position x) = 0 :=
      notMem_support.mp (fun h ↦ hx (hYS (subset_tsupport Y h)))
    simp [Z, hz]
  have hP : (∫ x in S.preimageBall R, ⟪S.residual τ x, Z x⟫_ℝ ∂S.area) =
      (∫ x, ⟪S.meanCurvature x, Z x⟫_ℝ ∂S.area) +
        c * (∫ x, ⟪S.normalPosition x, Z x⟫_ℝ ∂S.area) := by
    have hH := S.integrableOn_ball R (S.continuous_meanCurvature.inner hZ)
    have hN := S.integrableOn_ball R (S.continuous_normalPosition.inner hZ)
    simp_rw [residual, inner_add_left, real_inner_smul_left]
    rw [integral_add hH (hN.const_mul c), integral_const_mul]
    simp only [Z, Function.comp_apply]
    rw [S.setIntegral_pairing_eq hYS, S.setIntegral_pairing_eq hYS]
  rw [S.firstVariation_eq hY hYc, hd, hn]
  change |-(∫ x, ⟪S.meanCurvature x, Z x⟫_ℝ ∂S.area) -
      c * (∫ x, ⟪S.normalPosition x, Z x⟫_ℝ ∂S.area)| ≤ _
  rw [sub_eq_add_neg, ← neg_add, abs_neg, ← hP]
  exact hQ

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995

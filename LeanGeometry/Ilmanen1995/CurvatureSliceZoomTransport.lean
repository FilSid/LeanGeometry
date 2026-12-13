module

public import LeanGeometry.Ilmanen1995.MaterialCurvatureBallLIntegral
public import LeanGeometry.Ilmanen1995.NormalizedLowDefectSlices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Spatial transport of slice curvature and area -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function Set MeasureTheory
open scoped ENNReal

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Normalizing at the origin after the first recentering is the same
material slice as using the product of the two positive scales. -/
public theorem parabolicZoom_parabolicZoom_origin (S : ProperImmersedSurfaceSlice M E)
    (y : E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (S.parabolicZoom y ha).parabolicZoom 0 hb = S.parabolicZoom y (mul_pos ha hb) := by
  have hPos : (fun x ↦ b⁻¹ • (a⁻¹ • (S.position x-y)-0)) =
      (fun x ↦ (a*b)⁻¹ • (S.position x-y)) := by
    funext x
    rw [sub_zero,smul_smul,mul_inv_rev]
  have hArea : ENNReal.ofReal (b⁻¹^2) • (ENNReal.ofReal (a⁻¹^2) • S.area) =
      ENNReal.ofReal ((a*b)⁻¹^2) • S.area := by
    rw [smul_smul, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow,mul_inv_rev]
  cases S
  unfold parabolicZoom
  congr

/-- The curvature vector of a spatially zoomed slice scales by the zoom
factor, prior to squaring and integrating against its area. -/
public theorem meanCurvature_parabolicZoom (S : ProperImmersedSurfaceSlice M E)
    (y : E) {a : ℝ} (ha : 0 < a) (x : M) :
    (S.parabolicZoom y ha).meanCurvature x = a • S.meanCurvature x := by
  obtain ⟨i,hi⟩ := S.cover x
  let z := S.charts i x
  let G := S.position ∘ S.inverse i
  have hz := (S.charts i).map_source hi
  have hHorig := materialMeanCurvature_eq_chart S.charts S.inverse S.cover S.position
    S.inverse_eq S.transitions S.smooth S.frameIndependent hi
  let S' := S.parabolicZoom y ha
  have hi' : x ∈ (S'.charts i).source := hi
  have hHzoom := materialMeanCurvature_eq_chart S'.charts S'.inverse S'.cover S'.position
    S'.inverse_eq S'.transitions S'.smooth S'.frameIndependent hi'
  change S'.meanCurvature x = a • S.meanCurvature x
  have hU : S.meanCurvature x = chartMeanCurvatureVector G frame z := hHorig
  have hV : S'.meanCurvature x = chartMeanCurvatureVector
      (a⁻¹ • (fun w ↦ G w-y)) frame z := hHzoom
  have hImm : LinearIndependent ℝ (fun j ↦ fderiv ℝ (fun w ↦ G w-y) z (frame j)) := by
    simpa only [fderiv_sub_const] using S.frameIndependent i z hz
  rw [hU,hV,chartMeanCurvatureVector_ambient_smul _ _ _ hImm (inv_ne_zero ha.ne'),
    inv_inv,chartMeanCurvatureVector_sub_const]

/-- An original mean-curvature chart field equals the material curvature
of a slice with those chart representatives. -/
public theorem meanCurvature_eq_of_chart_formula (S : ProperImmersedSurfaceSlice M E)
    (H : M → E)
    (hH : ∀ i z, z ∈ (S.charts i).target →
      H (S.inverse i z) = chartMeanCurvatureVector (S.position ∘ S.inverse i) frame z) :
    S.meanCurvature = H := by
  funext x
  obtain ⟨i,hi⟩ := S.cover x
  let z := S.charts i x
  have hz := (S.charts i).map_source hi
  have h := hH i z hz
  rw [S.inverse_eq i hz,(S.charts i).left_inv hi] at h
  exact (materialMeanCurvature_eq_chart S.charts S.inverse S.cover S.position S.inverse_eq
    S.transitions S.smooth S.frameIndependent hi).trans h.symm

variable [OpensMeasurableSpace M] [MeasurableSpace E] [BorelSpace E]

/-- The spatial square-curvature factors of the mean-curvature energy
cancel in dimension two, preserving material multiplicity. -/
public theorem meanCurvatureEnergyMeasure_parabolicZoom (S : ProperImmersedSurfaceSlice M E)
    (y : E) {a : ℝ} (ha : 0 < a) :
    (S.parabolicZoom y ha).meanCurvatureEnergyMeasure =
      S.meanCurvatureEnergyMeasure.map (fun z ↦ a⁻¹ • (z-y)) := by
  let g (z : E) := a⁻¹ • (z-y)
  have hPos := S.proper.continuous.measurable
  have hg : Measurable g := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have hA :
      (fun x ↦ ENNReal.ofReal (‖(S.parabolicZoom y ha).meanCurvature x‖^2)) =
      (fun x ↦ ENNReal.ofReal (a^2 * ‖S.meanCurvature x‖^2)) := by
    funext x
    rw [S.meanCurvature_parabolicZoom y ha x,norm_smul,Real.norm_of_nonneg ha.le,mul_pow]
  change ((ENNReal.ofReal (a⁻¹^2) • S.area).withDensity
    (fun x ↦ ENNReal.ofReal (‖(S.parabolicZoom y ha).meanCurvature x‖^2))).map
      (g ∘ S.position) = S.meanCurvatureEnergyMeasure.map g
  rw [hA,withDensity_parabolicCurvatureEnergy _ _ ha,meanCurvatureEnergyMeasure,Measure.map_map hg hPos]

/-- The origin ball of a zoom observes the physical mean-curvature
energy in the corresponding open ball at the old center. -/
public theorem meanCurvatureEnergyMeasure_ball_origin_parabolicZoom (S : ProperImmersedSurfaceSlice M E)
    (y : E) {a : ℝ} (ha : 0 < a) (R : ℝ) :
    (S.parabolicZoom y ha).meanCurvatureEnergyMeasure (Metric.ball 0 R) =
      S.meanCurvatureEnergyMeasure (Metric.ball y (a*R)) := by
  have hMeas : Measurable (fun z : E ↦ a⁻¹ • (z-y)) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  rw [S.meanCurvatureEnergyMeasure_parabolicZoom y ha,Measure.map_apply hMeas measurableSet_ball]
  congr 1
  ext x
  change dist (a⁻¹ • (x-y)) 0 < R ↔ dist x y < a*R
  rw [dist_zero_right,dist_eq_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    inv_mul_lt_iff₀ ha]

omit [FiniteDimensional ℝ E] [OpensMeasurableSpace M] [MeasurableSpace E] [BorelSpace E] in
/-- The origin ball of a zoom sees the old material area on the open
recentered ball with the inverse-square area factor. -/
public theorem materialArea_ball_origin_parabolicZoom (S : ProperImmersedSurfaceSlice M E)
    (y : E) {a : ℝ} (ha : 0 < a) (R : ℝ) :
    (S.parabolicZoom y ha).area ((S.parabolicZoom y ha).preimageBall R) =
      ENNReal.ofReal (a⁻¹^2) * S.area (S.position ⁻¹' Metric.ball y (a*R)) := by
  change (ENNReal.ofReal (a⁻¹^2) • S.area)
    ((fun x ↦ a⁻¹ • (S.position x-y)) ⁻¹' Metric.ball 0 R) = _
  rw [smul_apply,smul_eq_mul]
  congr 2
  ext x
  change dist (a⁻¹ • (S.position x-y)) 0 < R ↔ dist (S.position x) y < a*R
  rw [dist_zero_right,dist_eq_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    inv_mul_lt_iff₀ ha]

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

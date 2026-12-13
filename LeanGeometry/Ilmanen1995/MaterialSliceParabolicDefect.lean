module

public import LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
public import LeanGeometry.Ilmanen1995.ParabolicDefectEnergy
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-! # Identify the localized Gaussian defect with the actual zoomed slice -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function MeasureTheory Set
open scoped ENNReal

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise calibration with the chartwise curvature-and-normal
displacement of the original material flow, at the unscaled time. -/
public theorem sq_norm_residual_eq_parabolicMaterialSquaredDefect
    (S : ProperImmersedSurfaceSlice M E) (y : E) (s : ℝ) {scale : ℝ} (hScale : 0 < scale)
    (t : ℝ) (F : ℝ × M → E) (δ : ℝ × M → ℝ)
    (hPos : ∀ x, S.position x = parabolicMaterialPosition y s scale F (t,x))
    (hImm : ∀ i z, z ∈ (S.charts i).target → LinearIndependent ℝ (fun j ↦
      fderiv ℝ (fun w ↦ F (s + scale ^ 2 * t, S.inverse i w)) z (frame j)))
    (hδ : ∀ i z, z ∈ (S.charts i).target → δ (s + scale ^ 2 * t, S.inverse i z) =
      ‖chartShrinkerResidual (s - (s + scale ^ 2 * t))
        (fun w ↦ F (s + scale ^ 2 * t, S.inverse i w)) frame y z‖ ^ 2)
    (x : M) :
    ‖S.residual (-t) x‖ ^ 2 = parabolicMaterialSquaredDefect s scale δ (t,x) := by
  obtain ⟨i, hi⟩ := S.cover x
  let z := S.charts i x
  have hz : z ∈ (S.charts i).target := (S.charts i).map_source hi
  have hx : S.inverse i z = x := (S.inverse_eq i hz).trans ((S.charts i).left_inv hi)
  have hp : S.position ∘ S.inverse i = fun w ↦
      parabolicMaterialPosition y s scale F (t, S.inverse i w) := funext fun w ↦ hPos (S.inverse i w)
  rw [← hx, S.residual_eq_chart (-t) hz, hp]
  exact (parabolicMaterialSquaredDefect_eq_chart y s hScale t F δ (S.inverse i) frame z
    (hImm i z hz) (hδ i z hz)).symm

/-- The material ball integral uses the open ball of the zoom and the scaled
Gram measure, with the same multiplicity as the spacetime defect estimate. -/
public theorem defectLIntegral_eq_parabolicMaterial
    (S : ProperImmersedSurfaceSlice M E) (y : E) (s : ℝ) {scale : ℝ} (hScale : 0 < scale)
    (t R : ℝ) (F : ℝ × M → E) (μ : ℝ → Measure M) (δ : ℝ × M → ℝ)
    (hPos : ∀ x, S.position x = parabolicMaterialPosition y s scale F (t,x))
    (hArea : S.area = parabolicMaterialMeasure s scale μ t)
    (hImm : ∀ i z, z ∈ (S.charts i).target → LinearIndependent ℝ (fun j ↦
      fderiv ℝ (fun w ↦ F (s + scale ^ 2 * t, S.inverse i w)) z (frame j)))
    (hδ : ∀ i z, z ∈ (S.charts i).target → δ (s + scale ^ 2 * t, S.inverse i z) =
      ‖chartShrinkerResidual (s - (s + scale ^ 2 * t))
        (fun w ↦ F (s + scale ^ 2 * t, S.inverse i w)) frame y z‖ ^ 2) :
    S.defectLIntegral (-t) R =
      ∫⁻ x in (fun x ↦ parabolicMaterialPosition y s scale F (t,x)) ⁻¹' Metric.ball 0 R,
        ENNReal.ofReal (parabolicMaterialSquaredDefect s scale δ (t,x))
        ∂parabolicMaterialMeasure s scale μ t := by
  have hp : S.position = fun x ↦ parabolicMaterialPosition y s scale F (t,x) := funext hPos
  unfold defectLIntegral preimageBall
  rw [hArea, hp]
  exact lintegral_congr fun x ↦ congrArg ENNReal.ofReal
    (S.sq_norm_residual_eq_parabolicMaterialSquaredDefect y s hScale t F δ hPos hImm hδ x)


/-- At positive scale the spatial part of a parabolic zoom, with the
induced scaled Gram measure, is again a proper immersed material slice. -/
@[expose] public noncomputable def parabolicZoom (S : ProperImmersedSurfaceSlice M E)
    (y : E) {scale : ℝ} (hScale : 0 < scale) : ProperImmersedSurfaceSlice M E :=
  { S with
    position := fun x ↦ scale⁻¹ • (S.position x - y)
    proper := by
      let B : E ≃ₜ E := (Homeomorph.subRight y).trans
        (Homeomorph.smulOfNeZero scale⁻¹ (inv_ne_zero hScale.ne'))
      exact B.isProperMap.comp S.proper
    smooth := fun i ↦ ((S.smooth i).sub contDiffOn_const).const_smul _
    frameIndependent := fun i z hz ↦ chartSurfaceImmersion_ambient_smul_sub
      (S.position ∘ S.inverse i) z scale⁻¹ (inv_ne_zero hScale.ne') y (S.frameIndependent i z hz)
    area := ENNReal.ofReal (scale⁻¹ ^ 2) • S.area
    area_compact_finite := by
      let := S.area_compact_finite
      exact IsFiniteMeasureOnCompacts.smul S.area ENNReal.ofReal_ne_top
    area_chart := fun i ↦
      parabolicMaterialMeasure_restrict_gramArea y 0 scale 0 (fun z ↦ S.position z.2)
        (fun _ ↦ S.area) (S.charts i).source (S.charts i).target (S.inverse i)
        (S.inverseMeasurable i) (S.area_chart i) }

/-- Zooming the separately identified original-time slice gives exactly
the material position, area and tangent planes of the parabolic rescaling. -/
public theorem varifold_parabolicZoom [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {scale : ℝ} (hScale : 0 < scale) :
    (S.parabolicZoom y hScale).varifold = parabolicSurfaceVarifoldRescale y scale S.varifold := by
  symm
  exact parabolicSurfaceVarifoldRescale_immersedMaterialSurfaceVarifold S.charts S.inverse S.cover
    S.position S.frameIndependent S.inverse_eq
    (fun i j ↦ (S.transitions i j).of_le (by norm_num)) S.smooth S.proper.continuous.measurable S.area
    y hScale.ne'


/-- Identifying the original-time slice with the flow gives the exact local
defect equality for the constructed parabolic zoom. -/
public theorem defectLIntegral_parabolicZoom
    (S : ProperImmersedSurfaceSlice M E) (y : E) (s : ℝ) {scale : ℝ} (hScale : 0 < scale)
    (t R : ℝ) (F : ℝ × M → E) (μ : ℝ → Measure M) (δ : ℝ × M → ℝ)
    (hPos : S.position = fun x ↦ F (s + scale ^ 2 * t,x))
    (hArea : S.area = μ (s + scale ^ 2 * t))
    (hδ : ∀ i z, z ∈ (S.charts i).target → δ (s + scale ^ 2 * t, S.inverse i z) =
      ‖chartShrinkerResidual (s - (s + scale ^ 2 * t))
        (S.position ∘ S.inverse i) frame y z‖ ^ 2) :
    (S.parabolicZoom y hScale).defectLIntegral (-t) R =
      ∫⁻ x in (fun x ↦ parabolicMaterialPosition y s scale F (t,x)) ⁻¹' Metric.ball 0 R,
        ENNReal.ofReal (parabolicMaterialSquaredDefect s scale δ (t,x))
        ∂parabolicMaterialMeasure s scale μ t := by
  apply (S.parabolicZoom y hScale).defectLIntegral_eq_parabolicMaterial y s hScale t R F μ δ
  · intro x
    change scale⁻¹ • (S.position x - y) = scale⁻¹ • (F (s + scale ^ 2 * t,x) - y)
    rw [hPos]
  · change ENNReal.ofReal (scale⁻¹ ^ 2) • S.area = _
    rw [hArea]
    rfl
  · intro i z hz
    simpa only [parabolicZoom, hPos, Function.comp_def] using S.frameIndependent i z hz
  · intro i z hz
    simpa only [parabolicZoom, hPos, Function.comp_def] using hδ i z hz

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

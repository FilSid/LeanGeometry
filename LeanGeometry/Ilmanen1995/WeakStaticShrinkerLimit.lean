module

public import LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
import Mathlib.Analysis.Real.Sqrt

/-! # Weak static shrinker equation from vanishing actual slice defect -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "planeModel" => 𝓘(ℝ, Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The weak normalized static equation tested on the position–plane measure.
The normal position is evaluated using the tangent-plane variable. -/
@[expose] public def IsWeakStaticSurfaceShrinker (W : Measure (SurfaceVarifoldPoint E)) : Prop :=
  ∀ (Y : E → E), ContDiff ℝ 1 Y → HasCompactSupport Y →
    surfaceVarifoldFirstVariation W Y = (1 / 2 : ℝ) * ∫ q, surfaceVarifoldDriftTest Y q ∂W

/-- A tangent-plane vague limit of actual smooth immersed slices of vanishing
local defect satisfies the weak static shrinker equation. Remaining times may
vary along the sequence, provided they tend to one. -/
public theorem isWeakStaticSurfaceShrinker_of_vague_materialDefect
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold planeModel ∞ M] [MeasurableSpace M] [BorelSpace M]
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (S : ι → ProperImmersedSurfaceSlice M E) (τ : ι → ℝ)
    {W : Measure (SurfaceVarifoldPoint E)}
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) l W)
    (hτ : Tendsto τ l (𝓝 1))
    (hDefect : ∀ R : ℝ, 0 < R →
      Tendsto (fun i ↦ (S i).defectLIntegral (τ i) R) l (𝓝 0)) :
    IsWeakStaticSurfaceShrinker W := by
  intro Y hY hYc
  obtain ⟨R, hR, hYS⟩ := hYc.isBounded.subset_ball_lt 0 (0 : E)
  have hYsq : HasCompactSupport (fun y ↦ ‖Y y‖ ^ 2) := by
    refine hYc.mono' ?_
    intro y hy
    by_contra hn
    have hz : Y y = 0 := notMem_support.mp (fun h ↦ hn (subset_tsupport Y h))
    exact hy (by simp [hz])
  have hNorm : Continuous (fun y ↦ ‖Y y‖ ^ 2) := hY.continuous.norm.pow 2
  have hArea := hV.surfaceVarifoldMass _ hNorm hYsq
  have hDrift := hV _ (continuous_surfaceVarifoldDriftTest hY.continuous)
    (hasCompactSupport_surfaceVarifoldDriftTest hYc)
  have hDef : Tendsto (fun i ↦ (S i).defectEnergy (τ i) R) l (𝓝 0) := by
    simpa only [ProperImmersedSurfaceSlice.defectEnergy_eq_toReal, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hDefect R hR)
  have hC : Tendsto (fun i ↦ (2 * τ i)⁻¹) l (𝓝 (1 / 2 : ℝ)) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul hτ).inv₀ (by norm_num)
    simpa [one_div] using h
  have hErr := (hV.firstVariation hY hYc).sub (hC.mul hDrift)
  have hUpper := (Real.continuous_sqrt.tendsto _).comp hDef |>.mul
    ((Real.continuous_sqrt.tendsto _).comp hArea)
  let err : ι → ℝ := fun i ↦ surfaceVarifoldFirstVariation (S i).varifold Y -
    (2 * τ i)⁻¹ * (∫ q, surfaceVarifoldDriftTest Y q ∂(S i).varifold)
  have hAbs : Tendsto (fun i ↦ |err i|) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ abs_nonneg _) (fun i ↦ (S i).abs_firstVariation_sub_drift_le hY hYS (τ i))
    simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using hUpper
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique hErr.abs hAbs))

end LeanGeometry.Ilmanen1995

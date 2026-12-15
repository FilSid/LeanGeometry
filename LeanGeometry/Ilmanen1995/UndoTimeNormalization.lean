module

public import LeanGeometry.Ilmanen1995.LowDefectHausdorff
public import LeanGeometry.Ilmanen1995.MaterialCurvatureRadonMeasure
public import LeanGeometry.Ilmanen1995.MovingDilationLimit
import LeanGeometry.Ilmanen1995.MaterialLipschitzImageCover
import Mathlib.Tactic.Positivity

/-! # Marked mass, curvature and support before normalization -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [T2Space M] [SecondCountableTopology M] [BorelSpace M] [IsManifold 𝓘(ℝ,Plane) ∞ M]

/-- Undo a time normalization tending to one. The same W and Λ are
limits before and after the change of scale. In particular, Hausdorff
convergence concerns all points of the original images. -/
public theorem limits_of_vague_unit_defect_near_one
    (S : ℕ → ProperImmersedSurfaceSlice M E) {W : Measure (SurfaceVarifoldPoint E)}
    [IsFiniteMeasureOnCompacts W] {Λ : Measure E}
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun i ↦ (S i).defectLIntegral 1 R) atTop (𝓝 0))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) (hp : ∀ i, 0 < a i) :
    let U (i : ℕ) := (S i).parabolicZoom 0 (inv_pos.mpr (hp i))
    VagueMeasureTendsto (fun i ↦ (U i).varifold) atTop W ∧
    VagueMeasureTendsto (fun i ↦ (U i).curvatureEnergyMeasure) atTop Λ ∧
    TendstoLocallyHausdorff (fun i ↦ range (U i).position) (surfaceVarifoldMass W).support := by
  intro U
  let (i : ℕ) : IsFiniteMeasureOnCompacts (S i).varifold :=
    (S i).isFiniteMeasureOnCompacts_varifold
  let (i : ℕ) : IsFiniteMeasureOnCompacts (S i).curvatureEnergyMeasure :=
    (S i).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hv : VagueMeasureTendsto (fun i ↦ (U i).varifold) atTop W := by
    let g (t : ℝ) (q : SurfaceVarifoldPoint E) := (t • q.1,q.2)
    have hg : Continuous (uncurry g) :=
      (continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)
    have hm := hV.map_near_one g hg (by simp [g]) (fun t ht q ↦ by
      simp only [g,inv_smul_smul₀ ht.ne']) ha
    have hw : Tendsto (fun i ↦ a i ^ 2) atTop (𝓝 1) := by simpa using ha.pow 2
    simp only [U,ProperImmersedSurfaceSlice.varifold_parabolicZoom,
      parabolicSurfaceVarifoldRescale,inv_inv,sub_zero]
    exact hm.smul_near_one hw
  refine ⟨hv,?_,?_⟩
  · simp only [U,ProperImmersedSurfaceSlice.curvatureEnergyMeasure_parabolicZoom,inv_inv,sub_zero]
    exact hΛ.map_near_one (fun (t : ℝ) (z : E) ↦ t • z) (continuous_fst.smul continuous_snd)
      (one_smul ℝ) (fun _ ht ↦ inv_smul_smul₀ ht.ne') ha
  · simp_rw [← ProperImmersedSurfaceSlice.support_surfaceVarifoldMass_eq_range]
    apply hv.surfaceVarifoldMass.tendstoLocallyHausdorff
    intro φ hφ z hz x ht
    simp only [ProperImmersedSurfaceSlice.support_surfaceVarifoldMass_eq_range] at hz
    have he (i : ℕ) : (a (φ i))⁻¹ • z i ∈ range (S (φ i)).position := by
      obtain ⟨m,hm⟩ := hz i
      refine ⟨m,?_⟩
      rw [← hm]
      change _ = (a (φ i))⁻¹ • ((a (φ i))⁻¹)⁻¹ • ((S (φ i)).position m - 0)
      rw [sub_zero,inv_inv,inv_smul_smul₀ (hp _).ne']
    apply mem_support_of_vague_unit_defect (S ∘ φ) (hV.comp hφ)
      (fun R hR ↦ (hDef R hR).comp hφ) he
    simpa using ((ha.comp hφ).inv₀ one_ne_zero).smul ht

end LeanGeometry.Ilmanen1995

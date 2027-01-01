module

public import LeanGeometry.Ilmanen1995.CylinderSecondForm
public import LeanGeometry.Ilmanen1995.CylinderWindow
import all LeanGeometry.Ilmanen1995.CylinderWindow
import Mathlib.Tactic.Linarith

/-! # The exact curvature concentration measure in the cylinder selection -/

namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped ContDiff ENNReal Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {Λ : Measure E} {Q : Set E} {ρ : ℝ → Measure M}
    {k t : ℕ → ℝ} {C ε : ℝ} {B : ℝ → ℝ}

public theorem selected_curvature_measure
    (hsel : HasGaussianBlowupSelection flow ρ 0 1 k t S W (limitMass (-1)) Λ C B) (n : ℕ) :
    (S n).curvatureEnergyMeasure =
      ENNReal.ofReal ((-2*t n)⁻¹) • surfaceVarifoldMass (S n).varifold := by
  have hpos : 0 < -2*t n := by linarith [(hsel.1.2.2.2.1 n).1]
  have he (x : M) : (S n).secondFundamentalSq x = (-2*t n)⁻¹ := by
    rw [second_sq_of_range (Real.sqrt_pos.mpr hpos) _ (selected_cylinder hsel n).2,
      inv_pow,Real.sq_sqrt hpos.le]
  rw [(S n).surfaceVarifoldMass_eq,curvatureEnergyMeasure]
  simp_rw [he]
  rw [withDensity_const, Measure.map_smul]
  exact (S n).proper.continuous.measurable.aemeasurable

public theorem limit_curvature_measure [Λ.Regular]
    (hsel : HasGaussianBlowupSelection flow ρ 0 1 k t S W (limitMass (-1)) Λ C B)
    (hm : surfaceVarifoldMass W = limitMass (-1)) :
    Λ = ENNReal.ofReal (1/2) • limitMass (-1) := by
  obtain ⟨hk,hk0,ht,hphys,hV,_,hΛ,_⟩ := hsel.1
  let _ : (limitMass (-1)).Regular := (convergence hk hk0 (s := -1) (by norm_num)).1
  let _ : (ENNReal.ofReal (1/2) • limitMass (-1)).Regular :=
    Measure.Regular.smul ENNReal.ofReal_ne_top
  have hv := hV.surfaceVarifoldMass
  rw [hm] at hv
  apply hΛ.unique
  intro g hg hK
  have hc : Tendsto (fun n ↦ (-2*t n)⁻¹) atTop (𝓝 (1/2)) := by
    simpa using ((tendsto_const_nhds (x := (-2:ℝ))).mul ht).inv₀ (by norm_num)
  convert (hc.mul (hv g hg hK)) using 1
  · funext n
    have hpos : 0 < -2*t n := by linarith [(hphys n).1]
    dsimp only
    rw [selected_curvature_measure hsel,integral_smul_measure,
      ENNReal.toReal_ofReal (inv_pos.mpr hpos).le,smul_eq_mul]
  · rw [integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]

public theorem no_concentration (he : 0 < ε)
    (hΛ : Λ = ENNReal.ofReal (1/2) • limitMass (-1))
    (hQ : HasCurvatureConcentrationSet S Λ (limitMass (-1)).support Q ε B) :
    Q = ∅ := by
  have h0 (z : E) : limitMass (-1) {z} = 0 := by
    apply Measure.restrict_le_self.absolutelyContinuous
    have := Measure.nullSingletonClass_hausdorff E
      (show (0:ℝ) < ((2:ℕ) : ℝ) by norm_num)
    rw [Measure.euclideanHausdorffMeasure_def,smul_apply,measure_singleton,smul_zero]
  rw [hQ.1,hΛ]
  ext z
  simp [h0,not_le.mpr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos he))]

end LeanGeometry.Ilmanen1995.ShrinkingCylinder

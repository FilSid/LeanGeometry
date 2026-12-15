module

public import LeanGeometry.Ilmanen1995.ConvergingMaterialSlices
public import LeanGeometry.Ilmanen1995.LocalDefectCurvatureBounds
import all LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparing the raw and fixed-time residuals -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal ContDiff Manifold
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ ν : ℝ → Measure E} {σ : ℝ → Measure M} {y : E} {T : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular]
    {C : ℝ} {B : ℝ → ℝ}

namespace ProperImmersedSurfaceSlice

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] in
private theorem compare_defect (X : ProperImmersedSurfaceSlice M E) (u R : ℝ) :
    X.defectEnergy 1 R ≤ 2 * X.defectEnergy u R +
      2 * (‖(2*1:ℝ)⁻¹ - (2*u)⁻¹‖ * R)^2 * (surfaceVarifoldMass X.varifold).real
        (Metric.ball 0 R) := by
  let c := (2*1:ℝ)⁻¹ - (2*u)⁻¹
  have hpt (x : M) (hx : x ∈ X.preimageBall R) :
      ‖X.residual 1 x‖^2 ≤ 2 * ‖X.residual u x‖^2 + 2*(‖c‖*R)^2 := by
    have hn : ‖X.normalPosition x‖ ≤ R := by
      apply (norm_surfaceVarifoldNormalPosition_le (X.position x,X.tangentPlane x)).trans
      simpa [Metric.mem_ball] using (show dist (X.position x) 0 ≤ R from le_of_lt hx)
    have h : ‖X.residual 1 x‖ ≤ ‖X.residual u x‖ + ‖c‖*R := by
      rw [show X.residual 1 x = X.residual u x + c • X.normalPosition x by
        simp only [residual,c,sub_smul,add_assoc,add_sub_cancel]]
      apply (norm_add_le _ _).trans
      rw [norm_smul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖X.residual u x‖ - ‖c‖*R)]
  have hi (v : ℝ) := X.integrableOn_ball R ((X.continuous_residual v).norm.pow 2)
  have hj : IntegrableOn (fun _ ↦ 2*(‖c‖*R)^2) (X.preimageBall R) X.area :=
    integrableOn_const (X.area_preimageBall_ne_top R)
  have h := setIntegral_mono_on (hi 1) (((hi u).const_mul 2).add hj)
    (X.measurableSet_preimageBall R) hpt
  simp only [Pi.add_apply] at h
  rw [integral_add ((hi u).const_mul 2) hj,integral_const_mul,setIntegral_const,smul_eq_mul,
    mul_comm (X.area.real _)] at h
  rw [X.surfaceVarifoldMass_eq,measureReal_def,Measure.map_apply X.proper.continuous.measurable
    Metric.isOpen_ball.measurableSet]
  exact h

end ProperImmersedSurfaceSlice

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Measure.Regular Λ] in
/-- The same material slices have vanishing local defect measured at
fixed remaining time one, with no change of their positions. -/
public theorem HasConvergingMaterialSlices.unit_defect {μ₀ : Measure E}
    (h : HasConvergingMaterialSlices F σ y T k t S W μ₀ Λ C) (R : ℝ) (hR : 0 < R) :
    Tendsto (fun i ↦ (S i).defectEnergy 1 R) atTop (𝓝 0) := by
  obtain ⟨_,_,ht,ha,_,_,_,_,hd⟩ := h
  have h₁ : Tendsto (fun j ↦ (S j).defectEnergy (-t j) R) atTop (𝓝 0) := by
    have h₀ := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hd R hR)
    rw [ENNReal.toReal_zero] at h₀
    exact h₀.congr' (.of_forall fun j ↦ ((S j).defectEnergy_eq_toReal _ _).symm)
  have h₂ : Tendsto (fun j ↦ ‖(2*1:ℝ)⁻¹ - (2*(-t j))⁻¹‖) atTop (𝓝 0) := by
    have hp : (2:ℝ)*(-(-1)) ≠ 0 := by norm_num
    simpa using (tendsto_const_nhds (x := (2*1:ℝ)⁻¹) |>.sub
      ((tendsto_const_nhds.mul ht.neg).inv₀ hp)).norm
  have hup : Tendsto (fun j ↦ 2*(S j).defectEnergy (-t j) R +
      2 * (‖(2*1:ℝ)⁻¹ - (2*(-t j))⁻¹‖ * R)^2 * (ENNReal.ofReal (C*R^2)).toReal) atTop
      (𝓝 0) := by
    simpa using
      (h₁.const_mul 2).add ((((h₂.mul_const R).pow 2).const_mul 2).mul_const
        (ENNReal.ofReal (C*R^2)).toReal)
  apply squeeze_zero (fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _) _ hup
  intro i
  apply ((S i).compare_defect (-t i) R).trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((ha i).2.2.2.2.2.2 0 R hR)) (by positivity)

end LeanGeometry.Ilmanen1995

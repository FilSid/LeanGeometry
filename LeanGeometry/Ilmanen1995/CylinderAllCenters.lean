module

public import LeanGeometry.Ilmanen1995.CylinderNoAtoms
public import LeanGeometry.Ilmanen1995.CylinderQuantitative
import all LeanGeometry.Ilmanen1995.CylinderQuantitative
import LeanGeometry.Ilmanen1995.CylinderArea
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # One quantitative exhaustion for all centers of the round cylinder -/

namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "C" D => gaussianBallGrowthConstant * D
local notation "B" D => (fun R : ℝ ↦ (4 * Real.pi * ((0:ℕ) : ℝ) + 96 * (C D)) +
  (18 * (C D)) * R ^ 2)
local notation "energy" => (ENNReal.ofReal (1/2) • limitMass (-1))

private theorem small_energy (z : E) {r ε : ℝ} (hε : ε ∈ Ioc 0 1)
    (hr : r ∈ Ioc 0 (ε / (‖z‖ + 4))) :
    ball z r ⊆ ball 0 (‖z‖ + 4) ∧ energy (ball z r) < ENNReal.ofReal (ε^2) := by
  have hr' : 4*r ≤ ε := by
    have hl := (le_div_iff₀ (by positivity : 0 < ‖z‖ + 4)).mp hr.2
    linarith [mul_nonneg hr.1.le (norm_nonneg z)]
  constructor
  · intro w hw
    rw [mem_ball,dist_zero_right]
    have hd := dist_triangle w z 0
    rw [dist_zero_right,dist_zero_right] at hd
    linarith [mem_ball.mp hw,hε.2]
  have h : limitMass (-1) (ball z r) ≤ ENNReal.ofReal (8 * Real.pi * r^2) := by
    rw [limitMass,Measure.restrict_apply measurableSet_ball,inter_comm]
    exact area_bound (Real.sqrt_pos.mpr (by norm_num)) z r hr.1
  rw [smul_apply,smul_eq_mul]
  refine (mul_le_mul_right h _).trans_lt ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  apply (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε.1)).mpr
  linarith [mul_lt_mul_of_pos_right Real.pi_lt_four (sq_pos_of_pos hr.1),
    pow_le_pow_left₀ (mul_nonneg (by norm_num) hr.1.le) hr' 2]

/-- The exceptional set is empty and the selected energy is half the
reference area. The explicit radius in the last clause works without a
separate small-energy assumption. -/
@[expose] public def HasCylinderSelection {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    (k t : ℕ → ℝ) (θ : E → ℝ) (f : X → E) (A : EmbeddedShrinkerChartAtlas E)
    (i : A.manifold → X) (D C₁ C₂ : ℝ) : Prop :=
  let e := branchedConcentrationThreshold D
  ∃ (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E)),
    (energy).Regular ∧ HasGaussianBlowupSelection flow (smoothFlowArea flow smooth) 0 1 k t S W
      (limitMass (-1)) energy (C D) (B D) ∧
    HasSelectedAtlas S W limitMass θ ∅ A ∧
    HasCurvatureConcentrationSet S energy (limitMass (-1)).support ∅ e (B D) ∧
    HasPuncturedBallEstimates A energy 8 C₁ e ∧ HasExceptionalBallEstimates A energy ∅ f i 8 C₂ e ∧
    (∀ ε ∈ Ioc 0 e, ∀ p : M, ∀ R > 0, ∀ r ∈ Ioc 0 (ε/R),
      ball (flow (0,p)) r ⊆ ball 0 R → energy (ball (flow (0,p)) r) < ENNReal.ofReal (ε^2) →
        HasCylinderWindow S W t ∅ θ f A p r ε) ∧
    (∀ ε ∈ Ioc 0 e, ∀ p : M, ∀ r ∈ Ioc 0 (ε / (‖flow (0,p)‖ + 4)),
      HasCylinderWindow S W t ∅ θ f A p r ε)

set_option maxHeartbeats 800000 in
public theorem all_centers {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {k t : ℕ → ℝ} {Q : Set E} {θ : E → ℝ} {f : X → E} {A : EmbeddedShrinkerChartAtlas E}
    {i : A.manifold → X} {D C₁ C₂ : ℝ}
    (htol : branchedConcentrationThreshold D ∈ Ioc 0 (windowTolerance 8))
    (h : HasQuantitativeSelection flow (smoothFlowArea flow smooth) 0 1 8 D C₁ C₂ 0 k t
      limitMass Q θ f A i) : Q = ∅ ∧ HasCylinderSelection k t θ f A i D C₁ C₂ := by
  obtain ⟨W,_,_,_,_,Λ,S,_,hg,hreg,hsel,hQ,hA,hb,hpun,hexc⟩ := h
  let _ : Λ.Regular := hreg
  have hΛ := limit_curvature_measure hsel hg.2.2.2.1
  have he := no_concentration htol.1 hΛ hQ
  subst Q Λ
  have hmax : branchedConcentrationThreshold D ≤ 1 :=
    htol.2.trans ((windowTolerance_le 8).trans (by norm_num))
  have hall : ∀ ε ∈ Ioc 0 (branchedConcentrationThreshold D), ∀ p : M, ∀ R > 0,
      ∀ r ∈ Ioc 0 (ε/R), ball (flow (0,p)) r ⊆ ball 0 R →
      energy (ball (flow (0,p)) r) < ENNReal.ofReal (ε^2) →
      HasCylinderWindow S W t ∅ θ f A p r ε := by
    intro ε hε p R hR r hr hbr hm
    exact single_cylinder_window hsel hg.2.2.2.1 (hb ε hε _ (mem_support p) R hR r hr hbr hm)
      (radius_small (hε.2.trans hmax) hR hr hbr) ⟨hε.1,hε.2.trans hmax⟩
  refine ⟨rfl,S,W,hreg,hsel,hA,hQ,hpun,hexc,hall,?_⟩
  intro ε hε p r hr
  obtain ⟨hb',hm⟩ := small_energy (flow (0,p)) ⟨hε.1,hε.2.trans hmax⟩ hr
  exact hall ε hε p (‖flow (0,p)‖ + 4) (by positivity) r hr hb' hm

/-- The constants precede the choice of scales. One subsequence and one
atlas serve every center, tolerance and admissible radius. -/
public theorem quantitative_exhaustion_all_centers :
    ∃ C₁ > (0:ℝ), ∃ C₂ > (0:ℝ), ∃ D ≥ (8:ℝ),
      branchedConcentrationThreshold D ∈ Ioc 0 (windowTolerance 8) ∧
      ∀ k : ℕ → ℝ, (∀ n, 0 < k n) → Tendsto k atTop (𝓝 0) →
      ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (θ : E → ℝ)
          (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E)
          (A : EmbeddedShrinkerChartAtlas E) (i : A.manifold → X),
        StrictMono j ∧ Tendsto t atTop (𝓝 (-1)) ∧ (∀ z, f (i z) = A.immersion z) ∧
        HasQuantitativeSelection flow (smoothFlowArea flow smooth) 0 1 8 D C₁ C₂ 0 (k ∘ j) t
          limitMass ∅ θ f A i ∧ HasCylinderSelection (k ∘ j) t θ f A i D C₁ C₂ := by
  obtain ⟨C₁,h₁,C₂,h₂,D,hD,htol,H⟩ := quantitative_exhaustion
  refine ⟨C₁,h₁,C₂,h₂,D,hD,htol,?_⟩
  intro k hk hz
  obtain ⟨j,t,Q,θ,X,top,ch,f,A,i,hj,ht,_,_,hb,hq,_⟩ := H k hk hz
  obtain ⟨he,hw⟩ := all_centers htol hq
  subst Q
  exact ⟨j,t,θ,X,top,ch,f,A,i,hj,ht,hb,hq,hw⟩

end LeanGeometry.Ilmanen1995.ShrinkingCylinder

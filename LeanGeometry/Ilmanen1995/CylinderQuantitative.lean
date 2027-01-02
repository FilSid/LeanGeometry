module

public import LeanGeometry.Ilmanen1995.CylinderWindow
public import LeanGeometry.Ilmanen1995.Theorem1Quantitative
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Testing the common quantitative exhaustion on an actual singular flow -/

namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "C" D => gaussianBallGrowthConstant * D
local notation "B" D => (fun R : ℝ ↦ (4 * Real.pi * ((0:ℕ) : ℝ) + 96 * (C D)) +
  (18 * (C D)) * R ^ 2)

private theorem radius_small {p : M} {r R ε : ℝ} (hε : ε ≤ 1)
    (hR : 0 < R) (hr : r ∈ Ioc 0 (ε/R)) (hb : ball (flow (0,p)) r ⊆ ball (0:E) R) :
    r ∈ Ioc 0 1 := by
  have h : flow (0,p) ∈ cylinder (radius 0) :=
    (range_slice (radius_pos zero_lt_one)) ▸ Set.mem_range_self p
  have he : flow (0,p) 0 ^ 2 + flow (0,p) 1 ^ 2 = 2 := by
    change flow (0,p) 0 ^ 2 + flow (0,p) 1 ^ 2 = radius 0 ^ 2 at h
    simpa [radius] using h
  have hl : 1 ≤ ‖flow (0,p)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
    linarith [sq_nonneg (flow (0,p) 2)]
  have h' := mem_ball.mp (hb (mem_ball_self hr.1))
  rw [dist_zero_right] at h'
  exact ⟨hr.1,hr.2.trans ((div_le_iff₀ hR).mpr (by linarith))⟩

private theorem regular_point {Q : Set E} (hQ : IsDiscrete Q) :
    ∃ p : M, flow (0,p) ∉ Q := by
  have hcnt : Q.Countable := IsLindelof.of_coe.countable_of_isDiscrete hQ
  let g (u : ℝ) : M := ⟨(1,u),by change (1,u) ≠ (0 : ℝ × ℝ); simp⟩
  have hi : Injective g := fun _ _ he ↦ congrArg (fun x : M ↦ x.val.2) he
  by_contra! h
  exact not_countable_univ (α := ℝ) ((hcnt.preimage ((injective (radius_pos zero_lt_one)).comp
    hi)).mono fun u _ ↦ h (g u))

/-- One explicit set of selected data is used for all radii and both
types of ball. Each further subsequence is only local to its input ball. -/
@[expose] public def HasCylinderWindows {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    (k t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ) (f : X → E) (A : EmbeddedShrinkerChartAtlas E)
    (i : A.manifold → X) (D C₁ C₂ : ℝ) : Prop :=
  let e := branchedConcentrationThreshold D
  ∃ (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E)) (Λ : Measure E),
    Λ.Regular ∧ HasGaussianBlowupSelection flow (smoothFlowArea flow smooth) 0 1 k t S W
      (limitMass (-1)) Λ (C D) (B D) ∧
    HasSelectedAtlas S W limitMass θ Q A ∧
    HasCurvatureConcentrationSet S Λ (limitMass (-1)).support Q e (B D) ∧
    HasPuncturedBallEstimates A Λ 8 C₁ e ∧ HasExceptionalBallEstimates A Λ Q f i 8 C₂ e ∧
    (∀ ε ∈ Ioc 0 e, ∀ p : M, ∀ R > 0, ∀ r ∈ Ioc 0 (ε/R),
      ball (flow (0,p)) r ⊆ ball 0 R → Λ (ball (flow (0,p)) r) < ENNReal.ofReal (ε^2) →
        HasCylinderWindow S W t Q θ f A p r ε) ∧
    (∀ p : M, flow (0,p) ∉ Q → ∀ᶠ r in 𝓝[>] (0:ℝ), HasCylinderWindow S W t Q θ f A p r e)

public theorem quantitative_windows {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {k t : ℕ → ℝ} {Q : Set E} {θ : E → ℝ} {f : X → E} {A : EmbeddedShrinkerChartAtlas E}
    {i : A.manifold → X} {D C₁ C₂ : ℝ}
    (htol : branchedConcentrationThreshold D ∈ Ioc 0 (windowTolerance 8))
    (h : HasQuantitativeSelection flow (smoothFlowArea flow smooth) 0 1 8 D C₁ C₂ 0 k t
      limitMass Q θ f A i) : HasCylinderWindows k t Q θ f A i D C₁ C₂ := by
  obtain ⟨W,_,_,_,_,Λ,S,_,hg,hreg,hsel,hQ,hA,hb,hpun,hexc⟩ := h
  let _ : Λ.Regular := hreg
  have hmax : branchedConcentrationThreshold D ≤ 1 :=
    htol.2.trans ((windowTolerance_le 8).trans (by norm_num))
  refine ⟨S,W,Λ,hreg,hsel,hA,hQ,hpun,hexc,?_,?_⟩
  · intro ε hε p R hR r hr hbr hm
    exact single_cylinder_window hsel hg.2.2.2.1 (hb ε hε _ (mem_support p) R hR r hr hbr hm)
      (radius_small (hε.2.trans hmax) hR hr hbr) ⟨hε.1,hε.2.trans hmax⟩
  intro p hp
  filter_upwards [hb.eventually_at htol.1 hQ.1 (show flow (0,p) ∈ (limitMass (-1)).support \ Q
    from ⟨mem_support p,hp⟩),Ioc_mem_nhdsGT zero_lt_one] with r h hr
  exact single_cylinder_window hsel hg.2.2.2.1 h hr ⟨htol.1,hmax⟩

set_option maxHeartbeats 1200000 in
/-- The shrinking cylinder, up to its nonextendible final time. For every
prescribed sequence of parabolic scales, the quantitative atlas has a
nonempty regular part where every small window has exactly one mark. -/
public theorem quantitative_exhaustion :
    ∃ C₁ > (0:ℝ), ∃ C₂ > (0:ℝ), ∃ D ≥ (8:ℝ),
      branchedConcentrationThreshold D ∈ Ioc 0 (windowTolerance 8) ∧
      ∀ k : ℕ → ℝ, (∀ n, 0 < k n) → Tendsto k atTop (𝓝 0) →
      ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
          (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E)
          (A : EmbeddedShrinkerChartAtlas E) (i : A.manifold → X),
        StrictMono j ∧ Tendsto t atTop (𝓝 (-1)) ∧ IsDiscrete Q ∧
        (∃ p : M, flow (0,p) ∉ Q) ∧ (∀ z, f (i z) = A.immersion z) ∧
        HasQuantitativeSelection flow (smoothFlowArea flow smooth) 0 1 8 D C₁ C₂ 0 (k ∘ j) t
          limitMass Q θ f A i ∧ HasCylinderWindows (k ∘ j) t Q θ f A i D C₁ C₂ := by
  obtain ⟨C₁,h₁,C₂,h₂,D,hD,htol,H⟩ :=
    theorem1_quantitative_exhaustion.{0,0} (show (0:ℝ) ≤ 8 by norm_num)
  refine ⟨C₁,h₁,C₂,h₂,D,hD,htol,?_⟩
  intro k hk hz
  obtain ⟨_,hi,hp,hv,ha,_⟩ := theorem1_printed_counterexample.{0}
  obtain ⟨j,t,Q,θ,X,top,ch,f,hj,_,_,hd,_,_,_,_,_,_,cap,R,r,K,_,_,_,Y,V,e,ii,_,
    ⟨A,U,b,_,hb,_,hq,_⟩,_⟩ := H flow smooth hi hp (fun s hs ↦ hv s (Ioo_subset_Ico_self hs)) 0 ha (by rw [genus]; simp) zero_lt_one
      k hk hz (ν := limitMass) (by
        intro s hs
        obtain ⟨hreg,_,hc⟩ := convergence hk hz hs
        exact ⟨hreg,hc⟩)
  let i := fun z ↦ (b z).val
  have hq' : HasQuantitativeSelection flow (smoothFlowArea flow smooth) 0 1 8 D C₁ C₂ 0
      (k ∘ j) t limitMass Q θ f A i := by
    simpa only [genus,ENat.toNat_zero] using hq
  refine ⟨j,t,Q,θ,X,top,ch,f,A,i,hj,?_,hd,regular_point hd,hb,hq',quantitative_windows htol hq'⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hsel,_⟩ := hq'
  exact hsel.1.2.2.1

end LeanGeometry.Ilmanen1995.ShrinkingCylinder

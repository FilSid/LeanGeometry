module

public import LeanGeometry.GMT.QValued.DLSRadialTraceEstimate
public import LeanGeometry.GMT.QValued.DLSSphereBoundary
public import LeanGeometry.GMT.QValued.DLSTraceOperator
import LeanGeometry.GMT.QValued.DLSEmbedExtension
import LeanGeometry.GMT.QValued.DLSTraceBall
import TauCeti.Analysis.Sobolev.W1p.Density
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Simultaneous approximation at two radii

Restrict the same W¹,² approximants to both balls and use trace continuity
twice. The outer boundary data need only be a Sobolev trace.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Distributions Gradient
attribute [local instance] matchingMetric

variable {d : ℕ} {x : Source (d+1)} {r R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "μB" => volume.restrict (ball x R)
local notation "W" => W1p volume V 2
local notation "Vr" => (Opens.mk (ball x r) isOpen_ball)
variable {u a : Source (d+1) → ℝ} {w : W1p volume (Opens.mk (ball x R) isOpen_ball) 2}

private theorem smooth_approximation (w : W) :
    ∃ (z : ℕ → W) (φ : ℕ → X → ℝ), Tendsto z atTop (𝓝 w) ∧
      (∀ k, ContDiff ℝ 1 (φ k)) ∧ (∀ k, (W1p.valueL (z k) : X → ℝ) =ᵐ[μB] φ k) ∧
      ∀ᶠ k in atTop, (∫ y in ball x R, ‖∇ (φ k) y‖^2) ≤ ‖W1p.gradient w‖^2 + 1 := by
  obtain ⟨v,hv⟩ := dls_w1p_extension_all (p:=2) isBounded_ball
    (IsDLSLipschitzDomain.ball (n:=d) x R).charts w
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (W1p.denseRange_ofTestFunctionₗ_top (by norm_num) v)
  choose ψ hψ using hu
  let z (k : ℕ) := W1p.restrictL (le_top : V ≤ ⊤) (u k)
  have hz : Tendsto z atTop (𝓝 w) := hv ▸
    ((W1p.restrictL (le_top : V ≤ ⊤)).continuous.tendsto v).comp ht
  refine ⟨z,fun k => ψ k,hz,fun k => (ψ k).contDiff.of_le (by simp),fun k => ?_,?_⟩
  · rw [W1p.valueL_apply]
    refine (W1p.value_restrictL_ae (le_top : V ≤ ⊤) _).trans ?_
    rw [← hψ k,W1p.value_ofTestFunctionₗ]
    have h := testFunctionLp_apply_ae (mu:=volume) (2:ℝ≥0∞) (ψ k)
    simp only [Opens.coe_top,Measure.restrict_univ] at h
    exact ae_restrict_of_ae h
  have hg (k : ℕ) : (W1p.gradient (z k) : X → X) =ᵐ[μB] ∇ (ψ k : X → ℝ) := by
    refine (W1p.gradient_restrictL_ae (le_top : V ≤ ⊤) _).trans ?_
    rw [← hψ k,W1p.gradient_ofTestFunctionₗ]
    have h := gradientTestFunctionLp_apply_ae (mu:=volume) (2:ℝ≥0∞) (ψ k)
    simp only [Opens.coe_top,Measure.restrict_univ] at h
    exact ae_restrict_of_ae h
  have h := ((W1p.gradientL.continuous.tendsto w).comp hz).norm.pow 2
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one _))] with k hk
  simp only [Function.comp_apply,W1p.gradientL_apply] at hk
  apply le_trans _ hk.le
  change _ ≤ ‖W1p.gradient (z k)‖^2
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  exact le_of_eq (integral_congr_ae ((hg k).mono fun _ hy => congrArg (fun z => ‖z‖^2) hy.symm))

private theorem subsequence (hr : 0 < r) (hr' : r ≤ R)
    {z : ℕ → W} {φ : ℕ → X → ℝ} (hz : Tendsto z atTop (𝓝 w))
    (hφ : ∀ k, ContDiff ℝ 1 (φ k)) (he : ∀ k, (W1p.valueL (z k) : X → ℝ) =ᵐ[μB] φ k)
    (hw : (W1p.valueL w : X → ℝ) =ᵐ[μB] u)
    (ha : HasBallAverageTrace Vr (dlsBoundaryMeasure Vr) u a) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ θ : S ∂σ,
      Tendsto (fun k => φ (l k) (x + r • θ.val)) atTop (𝓝 (a (x + r • θ.val))) := by
  have hs : Vr ≤ V := SetLike.coe_subset_coe.mp (ball_subset_ball hr')
  let L := W1p.restrictL (mu:=volume) (p:=2) hs
  have hRE {z : W} {v : X → ℝ} (h : (W1p.valueL z : X → ℝ) =ᵐ[μB] v) :
      (W1p.valueL (L z) : X → ℝ) =ᵐ[volume.restrict (ball x r)] v := by
    rw [W1p.valueL_apply] at h ⊢
    exact (W1p.value_restrictL_ae hs z).trans
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr') h)
  let T := dlsScalarTrace (IsDLSLipschitzDomain.ball (n:=d) x r) isBounded_ball
  have hm := (T.continuous.tendsto _).comp ((L.continuous.tendsto _).comp hz)
  obtain ⟨l,hl,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hm).exists_seq_tendsto_ae
  have hv : (T (L w) : X → ℝ) =ᵐ[dlsBoundaryMeasure Vr] a :=
    (dls_ballAverage_iff_trace (IsDLSLipschitzDomain.ball x r) isBounded_ball
      (hRE hw)).mp ha
  have hv' (k : ℕ) : (T (L (z k)) : X → ℝ) =ᵐ[dlsBoundaryMeasure Vr] φ k :=
    dlsScalarTrace_of_continuousOn (IsDLSLipschitzDomain.ball x r) isBounded_ball
      (hφ k).continuous.continuousOn (hRE (he k))
  refine ⟨l,hl,dls_ae_spheres_of_boundary x hr
    (P:=fun y => Tendsto (fun k => φ (l k) y) atTop (𝓝 (a y))) ?_⟩
  filter_upwards [ht,hv,ae_all_iff.mpr hv'] with y hy h hy'
  rw [← h]
  exact hy.congr' (.of_forall fun k => hy' (l k))

/-- Simultaneous approximation on an inner sphere and the outer sphere.
The only assumption at the outer sphere concerns the trace. -/
theorem dls_radial_trace_approx (hr : 0 < r) (hr' : r < R)
    (hw : (W1p.valueL w : X → ℝ) =ᵐ[μB] u) (hc : ContinuousOn u (ball x R))
    (ha : HasBallAverageTrace V (dlsBoundaryMeasure V) u a) :
    ∃ φ : ℕ → X → ℝ, (∀ k, ContDiff ℝ 1 (φ k)) ∧
      (∀ᶠ k in atTop, (∫ y in ball x R, ‖∇ (φ k) y‖^2) ≤ ‖W1p.gradient w‖^2 + 1) ∧
      ∀ᵐ θ : S ∂σ,
        Tendsto (fun k => φ k (x + R • θ.val) - φ k (x + r • θ.val)) atTop
          (𝓝 (a (x + R • θ.val) - u (x + r • θ.val))) := by
  obtain ⟨z,φ,hz,hφ,he,hi⟩ := smooth_approximation w
  obtain ⟨l,hl,h₁⟩ := subsequence (hr.trans hr') le_rfl hz hφ he hw ha
  have hsub : closure (Vr : Set X) ⊆ ball x R :=
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans (closedBall_subset_ball hr')
  have hu : HasBallAverageTrace Vr (dlsBoundaryMeasure Vr) u u :=
    hasBallAverageTrace_of_continuousOn (dls_ae_frontier Vr) (hc.mono hsub)
  obtain ⟨k,hk,h₂⟩ := subsequence hr hr'.le (hz.comp hl.tendsto_atTop)
    (fun i => hφ (l i)) (fun i => he (l i)) hw hu
  refine ⟨fun i => φ (l (k i)),fun _ => hφ _,
    (hl.tendsto_atTop.comp hk.tendsto_atTop).eventually hi,?_⟩
  filter_upwards [h₁,h₂] with θ h h'
  exact (h.comp hk.tendsto_atTop).sub h'

end LeanGeometry.QValued

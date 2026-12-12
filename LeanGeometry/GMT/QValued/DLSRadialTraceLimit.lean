module

public import LeanGeometry.GMT.QValued.DLSRadialTraceApprox
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Sobolev trace as the radial L² limit

Fatou's inequality for the L² norm passes the uniform radial estimate to
Sobolev functions. Continuity is only needed in the open ball to evaluate
all interior radii, and no continuity is imposed at the outer sphere.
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
variable {u a : Source (d+1) → ℝ} {w : W1p volume (Opens.mk (ball x R) isOpen_ball) 2}

private theorem real_sq {E : Type*} [MeasurableSpace E] {μ : Measure E} {v : E → ℝ}
    (h : MemLp v 2 μ) : (∫ x, v x ^ 2 ∂μ) = (eLpNorm v 2 μ).toReal ^ 2 := by
  rw [← Lp.norm_toLp v h,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,sq]

/-- The L² error has an explicit bound of order √(R−r). -/
theorem dls_radial_trace_norm (hR : 0 < R) (hr : r ∈ Ico (R/2) R)
    (hw : (W1p.valueL w : X → ℝ) =ᵐ[μB] u) (hc : ContinuousOn u (ball x R))
    (ha : HasBallAverageTrace V (dlsBoundaryMeasure V) u a) :
    let v := fun θ : S => a (x + R • θ.val) - u (x + r • θ.val)
    MemLp v 2 σ ∧ (eLpNorm v 2 σ).toReal ≤
      Real.sqrt ((R-r) / (R/2)^d * (‖W1p.gradient w‖^2 + 1)) := by
  intro v
  obtain ⟨φ,hφ,hi,ht⟩ := dls_radial_trace_approx ((half_pos hR).trans_le hr.1) hr.2 hw hc ha
  let F (k : ℕ) (θ : S) := φ k (x + R • θ.val) - φ k (x + r • θ.val)
  have hm (k : ℕ) : MemLp (F k) 2 σ := by
    have h := (hφ k).continuous
    exact (show Continuous (F k) by unfold F; fun_prop).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv : AEStronglyMeasurable v σ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hm k).aestronglyMeasurable) ht
  let B := Real.sqrt ((R-r) / (R/2)^d * (‖W1p.gradient w‖^2 + 1))
  have he : eLpNorm v 2 σ ≤ ENNReal.ofReal B := by
    apply Lp.eLpNorm_le_of_ae_tendsto _ (fun k => (hm k).aestronglyMeasurable) hv ht
    filter_upwards [hi] with k hk
    have ht' := dls_radial_trace_estimate x (hφ k) hR hr.1 hr.2.le
    have hs : (∫ θ : S, (F k θ)^2 ∂σ) ≤ (R-r) / (R/2)^d * (‖W1p.gradient w‖^2 + 1) :=
      ht'.trans (mul_le_mul_of_nonneg_left hk (div_nonneg (sub_nonneg.mpr hr.2.le) (by positivity)))
    rw [real_sq (hm k)] at hs
    rw [← ENNReal.ofReal_toReal (hm k).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hs)
  exact ⟨he.trans_lt ENNReal.ofReal_lt_top,
    ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) he⟩

private theorem interior_mem (hc : ContinuousOn u (ball x R)) (hr : r ∈ Ico (R/2) R)
    (hR : 0 < R) : MemLp (fun θ : S => u (x + r • θ.val)) 2 σ := by
  have hi : Continuous (fun θ : S => u (x + r • θ.val)) :=
    hc.comp_continuous (f:=fun θ : S => x + r • θ.val) (by fun_prop)
      (fun θ => mem_ball.mpr ((dls_dist_polar x ((half_pos hR).trans_le hr.1).le θ).trans_lt hr.2))
  exact hi.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem norm_diff {F G : S → ℝ} (hF : MemLp F 2 σ) (hG : MemLp G 2 σ) :
    dist (eLpNorm F 2 σ).toReal (eLpNorm G 2 σ).toReal ≤
      (eLpNorm (fun θ => G θ - F θ) 2 σ).toReal := by
  rw [← Lp.norm_toLp F hF,← Lp.norm_toLp G hG,dist_comm,Real.dist_eq]
  refine (abs_norm_sub_norm_le (hG.toLp G) (hF.toLp F)).trans_eq ?_
  rw [Lp.norm_def]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub (hG.toLp G) (hF.toLp F),hF.coeFn_toLp,hG.coeFn_toLp]
    with θ h h₁ h₂
  simp only [h,Pi.sub_apply,h₁,h₂]

/-- The outer spherical second moment is the one-sided limit of the inner
spherical second moments for a continuous interior representative. -/
theorem dls_radial_trace_limit (hR : 0 < R)
    (hw : (W1p.valueL w : X → ℝ) =ᵐ[μB] u) (hc : ContinuousOn u (ball x R))
    (ha : HasBallAverageTrace V (dlsBoundaryMeasure V) u a) :
    Tendsto (fun r => ∫ θ : S, u (x + r • θ.val)^2 ∂σ) (𝓝[<] R)
      (𝓝 (∫ θ : S, a (x + R • θ.val)^2 ∂σ)) := by
  let F (r : ℝ) (θ : S) := u (x + r • θ.val)
  let G (θ : S) := a (x + R • θ.val)
  have hs : R/2 ∈ Ico (R/2) R := ⟨le_rfl,half_lt_self hR⟩
  have hG : MemLp G 2 σ := by
    have h : MemLp (G - F (R/2)) 2 σ := (dls_radial_trace_norm hR hs hw hc ha).1
    simpa only [add_sub_cancel_right,sub_add_cancel] using
      h.add (show MemLp (F (R/2)) 2 σ from interior_mem hc hs hR)
  have ht : Tendsto (fun r => (eLpNorm (F r) 2 σ).toReal) (𝓝[<] R)
      (𝓝 (eLpNorm G 2 σ).toReal) := by
    let B (r : ℝ) := Real.sqrt ((R-r) / (R/2)^d * (‖W1p.gradient w‖^2 + 1))
    have hb : Continuous B := by unfold B; fun_prop
    have hl : Tendsto B (𝓝[<] R) (𝓝 0) := by
      have he : B R = 0 := by simp [B]
      exact he ▸ hb.continuousAt.continuousWithinAt (x:=R)
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [Ioo_mem_nhdsLT (half_lt_self hR)] with r hr
    have hr' : r ∈ Ico (R/2) R := Ioo_subset_Ico_self hr
    exact (norm_diff (interior_mem hc hr' hR) hG).trans
      (dls_radial_trace_norm hR hr' hw hc ha).2
  rw [real_sq hG]
  apply (ht.pow 2).congr'
  filter_upwards [Ioo_mem_nhdsLT (half_lt_self hR)] with r hr
  exact (real_sq (interior_mem hc (Ioo_subset_Ico_self hr) hR)).symm

end LeanGeometry.QValued

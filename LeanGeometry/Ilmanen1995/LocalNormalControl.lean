module

public import LeanGeometry.Ilmanen1995.UniformPlaneApproximation
public import LeanGeometry.Ilmanen1995.AffineHeightMeanValue
import all LeanGeometry.Ilmanen1995.AffineHeightMeanValue
import all LeanGeometry.Ilmanen1995.ScalarHeightIteration
import all LeanGeometry.Ilmanen1995.UniformHeightDisks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform scalar expansions for nearby support points -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

namespace SurfaceHeight

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
  {θ : E → ℝ} {x : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem slab_of_near {A : Set E} {L : Submodule ℝ E} {b r : ℝ}
    (hr : 0 < r)
    (hne : Metric.closedBall (0 : E) 2 ∩ {z | x + r • z ∈ A} ⊆
      Metric.thickening (b/2) (L : Set E))
    {v : E} (hm : v ∈ Lᗮ) (hv : ‖v‖ ≤ 1)
    {y : E} (hy : y ∈ A) (hy' : y ∈ Metric.ball x (2*r)) :
    |⟪v,y-x⟫_ℝ| ≤ b/2 * r := by
  let z := r⁻¹ • (y-x)
  have he : x + r • z = y := by rw [show z = _ from rfl,smul_inv_smul₀ hr.ne',add_sub_cancel]
  have hz : z ∈ Metric.closedBall (0:E) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right,show z = _ from rfl,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr,mul_comm]
    exact (show ‖y-x‖ < 2*r by rwa [Metric.mem_ball,dist_eq_norm] at hy').le
  obtain ⟨p,hp,hpz⟩ := Metric.mem_thickening_iff.mp (hne ⟨hz,by simp [he,hy]⟩)
  have hp' : ⟪v,p⟫_ℝ = 0 := L.inner_left_of_mem_orthogonal hp hm
  have hh : |⟪v,z⟫_ℝ| ≤ b/2 := by
    rw [← sub_zero ⟪v,z⟫_ℝ,← hp',← inner_sub_right]
    rw [dist_eq_norm] at hpz
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hv).trans hpz.le)
  rw [show z = _ from rfl,real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr]
    at hh
  exact hh.trans_eq (mul_comm ..)

private theorem initial_height
    (h : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ L : Submodule ℝ E, Module.finrank ℝ L = 2 ∧
      ∀ y ∈ (surfaceVarifoldMass W).support, y ∈ Metric.ball x r →
      ∀ v ∈ Lᗮ, ‖v‖ ≤ 1 → ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ Metric.ball y r →
        |⟪v,z-y⟫_ℝ| ≤ b*r := by
  have ht : Tendsto (fun _ : ℝ ↦ x) (𝓝[>] 0) (𝓝[(surfaceVarifoldMass W).support] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall fun _ ↦ hx⟩
  have hf := (ht.prodMk tendsto_id).eventually (h.uniformly_flat_of_local_min hθ hx hmin _ (isCompact_closedBall (0:E) 2)
    ∅ (by simp) (half_pos hb))
  filter_upwards [hf,self_mem_nhdsWithin] with r hf' hr
  obtain ⟨P,hP,_,_⟩ := hf'
  obtain ⟨L,hL,he⟩ := P.property
  have hl : {z | P.val z = z} = (L : Set E) := by
    rw [← he]
    ext
    exact Submodule.starProjection_eq_self_iff
  rw [hl] at hP
  refine ⟨L,hL,?_⟩
  intro y hy hy' v hv hv' z hz hz'
  have hr' : 0 < r := hr
  have h1 : y ∈ Metric.ball x (2*r) := Metric.ball_subset_ball (by linarith) hy'
  have h2 : z ∈ Metric.ball x (2*r) := Metric.mem_ball.mpr (by
    linarith [dist_triangle z y x,Metric.mem_ball.mp hy',Metric.mem_ball.mp hz'])
  have h3 := slab_of_near hr' hP hv hv' hy h1
  have h4 := slab_of_near hr' hP hv hv' hz h2
  rw [← sub_sub_sub_cancel_right z y x,inner_sub_right]
  exact (abs_sub _ _).trans ((add_le_add h4 h3).trans_eq (by ring))

private structure NormalControl (A : Set E) (L : Submodule ℝ E) (C : ℝ) : Prop where
  dim : Module.finrank ℝ L = 2
  nonneg : 0 ≤ C
  small : ∀ y ∈ A, ∀ z ∈ A, C * Real.sqrt ‖z-y‖ ≤ 1/4
  estimate : ∀ y ∈ A, ∀ v ∈ Lᗮ, ‖v‖ ≤ 1 → ∃ w : E, ‖v-w‖ ≤ 1/4 ∧
    ∀ z ∈ A, |⟪w,z-y⟫_ℝ| ≤ C * Real.sqrt ‖z-y‖ * ‖z-y‖

private theorem exists_normal_control
    (h : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y) :
    ∃ (L : Submodule ℝ E) (C ρ : ℝ), 0 < ρ ∧
      NormalControl ((surfaceVarifoldMass W).support ∩ Metric.ball x ρ) L C ∧
      ∀ y ∈ (surfaceVarifoldMass W).support ∩ Metric.ball x ρ, θ y = θ x := by
  let s : ℝ := 1/8192
  let δ := s^3/32
  let b : ℝ := 1/256
  have hs : 0 < s := by unfold s; norm_num
  have hb : 0 < b := by unfold b; norm_num
  obtain ⟨c,H,R,hH,hR,hd⟩ := uniform_disks h hθ hx hmin
    (by unfold δ; positivity : 0 < δ) (by unfold δ s; norm_num)
  obtain ⟨a,ha,hconst⟩ := Metric.eventually_nhds_iff.mp (h.eventually_constant_of_local_min hθ hx hmin)
  obtain ⟨r,hr,hr',hh,L,hL,hinit⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (half_pos hR))).and ((eventually_mem_set.mpr
      (Ioo_mem_nhdsGT (show 0 < s^3*b/32/H by positivity))).and
        ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ha)).and
          (initial_height h hθ hx hmin hb)))).exists
  have hr0 := hr.1
  have hrR : r ≤ R := hr.2.le.trans (half_le_self hR.le)
  let C := 65*b*(Real.sqrt (2/r)/s)*(2/s^2)
  have hc : 0 ≤ C := by unfold C; positivity
  have hcont : Continuous (fun t : ℝ ↦ C*Real.sqrt (2*t)) := by fun_prop
  obtain ⟨ρ,hρ,hρ'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by positivity : 0 < r/4))).and
    (tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0) |>.eventually_lt_const
      (show C*Real.sqrt (2*0) < 1/4 by norm_num))).exists
  have hn : ρ < r := by linarith [hρ.2]
  let A := (surfaceVarifoldMass W).support ∩ Metric.ball x ρ
  have hdist (y : E) (hy : y ∈ A) (z : E) (hz : z ∈ A) : ‖z-y‖ < 2*ρ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle z x y,dist_comm x y,Metric.mem_ball.mp hy.2,Metric.mem_ball.mp hz.2]
  refine ⟨L,C,ρ,hρ.1,⟨hL,hc,?_,?_⟩,fun y hy ↦ hconst ((Metric.mem_ball.mp hy.2).trans
    (hn.trans hh.2)) hy.1⟩
  · intro y hy z hz
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdist y hy z hz).le) hc).trans hρ'.le
  intro y hy v hv hv'
  have hy' : y ∈ Metric.ball x r := Metric.ball_subset_ball hn.le hy.2
  have hd' : Disk W c δ H y r :=
    (hd y hy.1 (Metric.ball_subset_ball hrR hy')).subdisk hr0 hrR
  have hw (z : E) (hz : z ∈ (surfaceVarifoldMass W).support) (hz' : z ∈ Metric.ball y r) :
      Disk W c δ H z r := by
    apply (hd z hz ?_).subdisk hr0 hrR
    rw [Metric.mem_ball]
    linarith [dist_triangle z y x,Metric.mem_ball.mp hy',Metric.mem_ball.mp hz',hr.2]
  obtain ⟨w,hvw,hw'⟩ := height_estimate h hd' hw hs le_rfl le_rfl hb (by unfold b; norm_num)
    ((lt_div_iff₀' hH).mp hr'.2).le hv' (hinit y hy.1 hy' v hv hv')
  refine ⟨w,hvw.trans (by unfold b; norm_num),fun z hz ↦ hw' z hz.1 ?_⟩
  rw [Metric.mem_ball,dist_eq_norm]
  linarith [hdist y hy z hz,hρ.2]

end SurfaceHeight

end LeanGeometry.Ilmanen1995

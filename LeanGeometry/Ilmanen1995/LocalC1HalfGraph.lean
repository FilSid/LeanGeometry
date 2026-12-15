module

public import LeanGeometry.Ilmanen1995.OrthogonalSurfaceGraph
public import LeanGeometry.Ilmanen1995.PositiveSurfaceDirections
import all LeanGeometry.Ilmanen1995.LocalNormalControl
import all LeanGeometry.Ilmanen1995.TangentPlaneLift
import all LeanGeometry.Ilmanen1995.OpenSurfaceProjection
import all LeanGeometry.Ilmanen1995.GraphTaylorRegularity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A C¹,¹ᐟ² graph at every relative density minimum -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
  {θ : E → ℝ} {x : E}

open SurfaceHeight in
/-- On a neighborhood of any point of relatively minimal density, the
whole support is one embedded graph with half-Hölder derivative.
The constant multiplicity is the central density. -/
public theorem IsWeakStaticSurfaceShrinker.exists_c1_half_graph_of_local_min
    (h : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y) :
    ∃ (L : Submodule ℝ E) (U : Set E) (r K : ℝ) (F : L → E),
      let Ω := Metric.ball (L.orthogonalProjectionOnto x) r
      0 < r ∧ 0 ≤ K ∧ x ∈ U ∧ IsOrthogonalSurfaceGraph (surfaceVarifoldMass W).support U L Ω F ∧
      ContDiffOn ℝ 1 F Ω ∧ LipschitzOnWith 2 F Ω ∧
      (∀ a ∈ Ω, θ (F a) = θ x ∧ Injective (fderiv ℝ F a)) ∧
      (∀ a ∈ Ω, ∀ b ∈ Ω, ‖fderiv ℝ F b - fderiv ℝ F a‖ ≤ K * Real.sqrt ‖b-a‖) ∧
      ∀ a ∈ Ω, ∀ b ∈ Ω, ‖F b - F a - fderiv ℝ F a (b-a)‖ ≤ K * Real.sqrt ‖b-a‖ * ‖b-a‖ := by
  obtain ⟨L,C,ρ,hρ,hN,hc⟩ := exists_normal_control h hθ hx hmin
  let A := (surfaceVarifoldMass W).support
  let B := A ∩ Metric.ball x ρ
  have hB : x ∈ B := ⟨hx,Metric.mem_ball_self hρ⟩
  have ht (y : E) (hy : y ∈ B) :
      ∃ T : Submodule ℝ E, Module.finrank ℝ T = 2 ∧ (T : Set E) ⊆ posTangentConeAt B y := by
    have he : posTangentConeAt B y = posTangentConeAt A y :=
      tangentConeAt_inter_nhds (Metric.isOpen_ball.mem_nhds hy.2)
    rw [he]
    apply h.exists_plane_le_posTangentConeAt hθ hy.1
    filter_upwards [Metric.isOpen_ball.mem_nhds hy.2] with z hz
    intro hs
    exact ((hc y hy).trans (hc z ⟨hs,hz⟩).symm).le
  let π := L.orthogonalProjectionOnto
  let Ω := π '' B
  have ho : IsOpen Ω := projection_open Measure.isClosed_support Metric.isOpen_ball hN ht
  let F := invFunOn π B
  have hi : InjOn π B := projection_inj hN
  have hm : MapsTo F Ω B := fun _ ha ↦ (invFunOn_pos ha).1
  have hp (a : L) (ha : a ∈ Ω) : π (F a) = a := (invFunOn_pos ha).2
  have hC := hN.nonneg
  have hT (a : L) (ha : a ∈ Ω) (b : L) (hb : b ∈ Ω) :
      ‖F b - F a - fderiv ℝ F a (b-a)‖ ≤ 8*C*Real.sqrt ‖b-a‖*‖b-a‖ := by
    obtain ⟨D,_,hd⟩ := inverse_lift hN ht hm hp a ha
    rw [(hasDerivative ho ha hd).fderiv]
    exact hd b hb
  have hF := contDiffOn_of_remainder ho (by positivity : 0 ≤ 8*C) hT
  obtain ⟨R,hR,hR'⟩ := Metric.isOpen_iff.mp ho (π x) (mem_image_of_mem π hB)
  let r := R/3
  let V := Metric.ball (π x) r
  have hr : 0 < r := by unfold r; positivity
  have hv : V ⊆ Ω := (Metric.ball_subset_ball (by unfold r; linarith : r ≤ R)).trans hR'
  have hv' : Metric.ball (π x) (3*r) ⊆ Ω := by
    rwa [show 3*r = R by unfold r; ring]
  let U := Metric.ball x ρ ∩ π ⁻¹' V
  have hxU : x ∈ U := ⟨hB.2,Metric.mem_ball_self hr⟩
  have hG : IsOrthogonalSurfaceGraph A U L V F := by
    refine ⟨hN.dim,Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage π.continuous),
      Metric.isOpen_ball,?_,fun a ha ↦ hp a (hv ha)⟩
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      have hma := hm (hv ha)
      exact ⟨hma.1,hma.2,by change π (F a) ∈ V; rwa [hp a (hv ha)]⟩
    · intro hy
      exact ⟨π y,hy.2.2,hi.leftInvOn_invFunOn ⟨hy.1,hy.2.1⟩⟩
  have hFV := hF.mono hv
  refine ⟨L,U,r,6*(8*C),F,hr,by positivity,hxU,hG,hFV,?_,?_,?_,?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    have hd := hN.dist_le (hm (hv hb)) (hm (hv ha))
    change dist (F a) (F b) ≤ 2 * dist (π (F a)) (π (F b)) at hd
    rw [hp a (hv ha),hp b (hv hb)] at hd
    simpa using hd
  · exact fun a ha ↦ ⟨hc _ (hm (hv ha)),((hG.projection hFV).2 a ha).2.2.2⟩
  · exact fun _ ha _ hb ↦ on_inner_ball (by positivity) hT hv' ha hb
  · intro a ha b hb
    exact (hT a (hv ha) b (hv hb)).trans (by
      linarith only [mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg ‖b-a‖)) (norm_nonneg (b-a))])

end LeanGeometry.Ilmanen1995

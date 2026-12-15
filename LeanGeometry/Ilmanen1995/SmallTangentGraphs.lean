module

public import LeanGeometry.Ilmanen1995.TangentGraphBounds
import all LeanGeometry.Ilmanen1995.TangentGraphBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform graph estimates on all sufficiently small balls at a regular point -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {A : Set E} {x : E} {L : Submodule ℝ E}
    {U : Set E} {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E} {z : Plane}

variable {H : L → E} {C r s : ℝ}

/-- A single centered graph height describes the entire patch on
every sufficiently small scale. The three test parameters may differ,
so the norm bounds are uniform over each domain, including when the
suprema occur at different points. -/
@[expose] public def HasTangentGraphBounds (A U : Set E) (x : E)
    (L : Submodule ℝ E) (H : L → E) : Prop :=
  Module.finrank ℝ L = 2 ∧ H 0 = 0 ∧ fderiv ℝ H 0 = 0 ∧
  ∀ η : ℝ, 0 < η → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ s ∈ Icc (r/4) (r/2),
    ∃ Ω : Set L, IsOpen Ω ∧ Metric.ball (0:L) (s/2) ⊆ Ω ∧ Ω ⊆ Metric.ball 0 s ∧
      (fun a : L ↦ x + (a:E) + H a) '' Ω = A ∩ Metric.ball x s ∧
      A ∩ Metric.ball x s ⊆ U ∧ ContDiffOn ℝ ∞ H Ω ∧ (∀ a ∈ Ω, H a ∈ Lᗮ) ∧
      ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ c ∈ Ω,
        ‖H a‖/r + ‖fderiv ℝ H b‖ + r * ‖fderiv ℝ H c‖^2 ≤ η ∧
        ∀ v w : L, r * ‖fderiv ℝ (fderiv ℝ H) c v w‖ ≤ η * ‖v‖ * ‖w‖

namespace TangentGraph

private theorem height_domain (hC : 1 ≤ C) (hs : 0 < s) (hs' : C*s ≤ 1)
    (hf : ∀ a ∈ Metric.ball (0:L) s, ContDiffAt ℝ ∞ H a ∧
      ‖H a‖ ≤ C*‖a‖*‖a‖ ∧ x + (a:E) + H a ∈ A ∩ U)
    (hi : ∀ y ∈ A ∩ Metric.ball x s,
      let a := L.orthogonalProjectionOnto (y-x)
      x + (a:E) + H a = y) :
    ∃ Ω : Set L, IsOpen Ω ∧ Metric.ball (0:L) (s/2) ⊆ Ω ∧ Ω ⊆ Metric.ball 0 s ∧
      (fun a : L ↦ x + (a:E) + H a) '' Ω = A ∩ Metric.ball x s ∧ A ∩ Metric.ball x s ⊆ U := by
  let F (a : L) := x + (a:E) + H a
  let Ω := Metric.ball (0:L) s ∩ F ⁻¹' Metric.ball x s
  have he : F '' Ω = A ∩ Metric.ball x s := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(hf a ha.1).2.2.1,ha.2⟩
    intro hy
    let a := L.orthogonalProjectionOnto (y-x)
    have ha : ‖a‖ < s := (L.norm_orthogonalProjectionOnto_apply_le (y-x)).trans_lt
      ((dist_eq_norm y x) ▸ (show dist y x < s from hy.2))
    exact ⟨a,⟨mem_ball_zero_iff.mpr ha,show F a ∈ Metric.ball x s by rw [show F a = y from hi y hy]; exact hy.2⟩,
      hi y hy⟩
  refine ⟨Ω,?_,?_,inter_subset_left,he,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro a ha
    have hF : ContinuousAt F a :=
      (continuousAt_const.add L.subtypeL.continuous.continuousAt).add (hf a ha.1).1.continuousAt
    exact inter_mem (Metric.isOpen_ball.mem_nhds ha.1)
      (hF.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ha.2))
  · intro a ha
    have h1 := mem_ball_zero_iff.mp ha
    have h2 := (h1.trans (half_lt_self hs)).le
    have h3 : a ∈ Metric.ball (0:L) s := mem_ball_zero_iff.mpr (h1.trans (half_lt_self hs))
    refine ⟨h3,?_⟩
    have hh : ‖H a‖ ≤ ‖a‖ := (hf a h3).2.1.trans
      (mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hC)).trans hs'))
    change dist (x + (a:E) + H a) x < s
    rw [dist_eq_norm,show x + (a:E) + H a - x = (a:E) + H a by abel]
    exact (norm_add_le _ _).trans_lt (show ‖a‖ + ‖H a‖ < s by linarith)
  · rw [← he]
    rintro _ ⟨a,ha,rfl⟩
    exact (hf _ ha.1).2.2.2

end TangentGraph

open TangentGraph in
/-- Orthogonal normalization about the chart's actual tangent.
The allowable radius may depend on the point and the tolerance. -/
public theorem IsProjectedSurfaceChart.tangent_graph
    (h : IsProjectedSurfaceChart A U p V G) (hc : ContDiffOn ℝ ∞ G V)
    (hx : x ∈ A ∩ U) :
    ∃ H, HasTangentGraphBounds A U x (LinearMap.range (fderiv ℝ G (p x)).toLinearMap) H := by
  let L := LinearMap.range (fderiv ℝ G (p x)).toLinearMap
  obtain ⟨H,C,R,hC,hR,h0,hd,hf,hi⟩ := local_tangent_bounds (L := L) h hc hx rfl
  have hcp := zero_lt_one.trans_le hC
  refine ⟨H,?_,h0,hd,?_⟩
  · have hz := (h.regular.1 x hx).1
    let e := LinearEquiv.ofInjective (fderiv ℝ G (p x)).toLinearMap
      (h.regular.2.2 _ hz).2.2.1
    exact e.finrank_eq.symm.trans (by simp [Module.finrank_prod])
  intro η hη
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, C*r ≤ min (η/3) 1 :=
    (continuous_const.mul continuous_id).continuousWithinAt.eventually
      (ge_mem_nhds (by simp; positivity))
  filter_upwards [hh,Ioo_mem_nhdsGT (lt_min hR zero_lt_one)] with r hr hr'
  have hrp := hr'.1
  have hrr := lt_min_iff.mp hr'.2
  intro s hs
  have hsr := hs.2.trans (half_le_self hrp.le)
  have hsub := Metric.ball_subset_ball (x := (0:L)) (hsr.trans hrr.1.le)
  obtain ⟨Ω,ho,hs₁,hs₂,he,hu⟩ := height_domain (x := x) (H := H) (A := A) (U := U)
    hC (lt_of_lt_of_le (by positivity) hs.1)
    ((mul_le_mul_of_nonneg_left hsr hcp.le).trans (le_min_iff.mp hr).2)
    (fun a ha ↦ ⟨(hf a (hsub ha)).2.1,(hf a (hsub ha)).2.2.2.1,(hf a (hsub ha)).2.2.1⟩)
    (fun y hy ↦ hi y ⟨hy.1,Metric.ball_subset_ball (hsr.trans hrr.1.le) hy.2⟩)
  have hH := fun a ha ↦ hf a (hsub (hs₂ ha))
  refine ⟨Ω,ho,hs₁,hs₂,he,hu,fun a ha ↦ (hH a ha).2.1.contDiffWithinAt,
    fun a ha ↦ (hH a ha).1,?_⟩
  have hb (a : L) (ha : a ∈ Ω) : ‖a‖ ≤ r := (mem_ball_zero_iff.mp (hs₂ ha)).le.trans hsr
  have hD (a : L) (ha : a ∈ Ω) : ‖fderiv ℝ H a‖ ≤ C*r :=
    (hH a ha).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (hb a ha) hcp.le)
  intro a ha b hb' c hc'
  have h1 : ‖H a‖/r ≤ C*r := (div_le_iff₀ hrp).mpr
    ((hH a ha).2.2.2.1.trans (by gcongr <;> exact hb a ha))
  have h2 : r * ‖fderiv ℝ H c‖^2 ≤ C*r := by
    have hh := (hD c hc').trans (le_min_iff.mp hr).2
    exact (mul_le_of_le_one_left (sq_nonneg _) hrr.2.le).trans
      ((show ‖fderiv ℝ H c‖^2 ≤ ‖fderiv ℝ H c‖ from by
        rw [sq]; exact mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg _) hh).trans (hD c hc'))
  refine ⟨by linarith [(le_min_iff.mp hr).1,hD b hb'],?_⟩
  intro v w
  calc
    _ ≤ r * (C*‖v‖*‖w‖) := mul_le_mul_of_nonneg_left ((hH c hc').2.2.2.2.2 v w) hrp.le
    _ = C*r*‖v‖*‖w‖ := by ring
    _ ≤ _ := by gcongr; linarith [(le_min_iff.mp hr).1]

variable [MeasurableSpace E] [BorelSpace E] {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ}

omit [BorelSpace E] in
/-- The same weighted support, in the original smooth coordinates and
over the actual tangent plane, with the uniform small-scale estimates.
All graph patches remain inside the constant-density neighborhood. -/
public theorem HasSmoothShrinkerGraphAt.tangent_graph (hx : HasSmoothShrinkerGraphAt W θ x) :
    ∃ (U : Set E) (p : E →L[ℝ] Plane) (V : Set Plane) (G : Plane → E),
      IsProjectedSurfaceChart (surfaceVarifoldMass W).support U p V G ∧
      x ∈ U ∧ p x ∈ V ∧ G (p x) = x ∧ ContDiffOn ℝ ∞ G V ∧
      (∀ z ∈ V, θ (G z) = θ x ∧ chartShrinkerResidual 1 G frame 0 z = 0) ∧
      ∃ H, HasTangentGraphBounds (surfaceVarifoldMass W).support U x
        (LinearMap.range (fderiv ℝ G (p x)).toLinearMap) H := by
  obtain ⟨U,p,V,G,_,_,h,hx,_,_,hθ,_,_,_,hc,hs,_⟩ := hx
  obtain ⟨hp,hg⟩ := h.regular.1 x hx
  exact ⟨U,p,V,G,h,hx.2,hp,hg,hc,fun z hz ↦ ⟨hθ z hz,hs z hz⟩,h.tangent_graph hc hx⟩

end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.Ilmanen1995.PositiveSurfaceDirections
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Seq
import all LeanGeometry.Ilmanen1995.LocalNormalControl
import all LeanGeometry.Ilmanen1995.TangentPlaneLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Projection onto an open set and Taylor estimates for its inverse -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace SurfaceHeight

variable {A U : Set E} {L : Submodule ℝ E} {C : ℝ}

private theorem min_projection {K : Set E} {y : E} {a : L}
    (hm : IsMinOn (fun x ↦ ‖L.orthogonalProjectionOnto x - a‖^2) K y)
    (hD : ∃ D : L →L[ℝ] E, ∀ b : L, L.orthogonalProjectionOnto (D b) = b ∧
      D b ∈ posTangentConeAt K y) : L.orthogonalProjectionOnto y = a := by
  obtain ⟨D,hD⟩ := hD
  let b := L.orthogonalProjectionOnto y - a
  have hf := (L.orthogonalProjectionOnto.hasFDerivAt (x := y) |>.sub_const a).norm_sq
  have he := hm.isLocalMinOn.hasFDerivWithinAt_eq_zero hf.hasFDerivWithinAt
    (hD b).2 (by simpa using (hD (-b)).2)
  simp only [ContinuousLinearMap.comp_apply,add_apply,two_smul ℕ,innerSL_apply_apply,
    (hD b).1] at he
  rw [← two_mul] at he
  change 2 * ⟪b,b⟫_ℝ = 0 at he
  rw [real_inner_self_eq_norm_sq,mul_eq_zero,or_iff_right (by norm_num : (2:ℝ) ≠ 0),
    sq_eq_zero_iff,norm_eq_zero] at he
  exact sub_eq_zero.mp he

private theorem projection_open (ha : IsClosed A) (hu : IsOpen U)
    (h : NormalControl (A ∩ U) L C)
    (ht : ∀ y ∈ A ∩ U, ∃ T : Submodule ℝ E, Module.finrank ℝ T = 2 ∧
      (T : Set E) ⊆ posTangentConeAt (A ∩ U) y) :
    IsOpen (L.orthogonalProjectionOnto '' (A ∩ U)) := by
  let π := L.orthogonalProjectionOnto
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx.2)
  let K := A ∩ Metric.closedBall x r
  have hk : IsCompact K := (isCompact_closedBall x r).inter_left ha
  have hks : K ⊆ A ∩ U := inter_subset_inter_right _ hb
  have hxk : x ∈ K := ⟨hx.1,Metric.mem_closedBall_self hr.le⟩
  refine ⟨r/4,by positivity,?_⟩
  intro a ha'
  have haa : dist a (π x) < r/4 := Metric.mem_ball.mp ha'
  obtain ⟨y,hy,hm⟩ := hk.exists_isMinOn ⟨x,hxk⟩
    (show ContinuousOn (fun z ↦ ‖π z-a‖^2) K from
      ((π.continuous.sub continuous_const).norm.pow 2).continuousOn)
  refine ⟨y,hks hy,min_projection hm ?_⟩
  have hd : dist (π y) a ≤ dist (π x) a := by
    rw [dist_eq_norm,dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hm hxk)
  have hy' : y ∈ Metric.ball x r := Metric.mem_ball.mpr (by
    have hh : dist y x ≤ 2 * dist (π y) (π x) := h.dist_le hx (hks hy)
    linarith [dist_triangle (π y) a (π x),dist_comm a (π x)])
  have he : posTangentConeAt K y = posTangentConeAt (A ∩ U) y := by
    unfold posTangentConeAt K
    rw [tangentConeAt_inter_nhds
      (Metric.closedBall_mem_nhds_of_mem hy'),tangentConeAt_inter_nhds (hu.mem_nhds (hks hy).2)]
  rw [he]
  exact h.lift (hks hy) (ht y (hks hy))

private theorem projection_inj (h : NormalControl A L C) : InjOn L.orthogonalProjectionOnto A := by
  intro x hx y hy he
  have hd := h.dist_le hy hx
  rw [he,dist_self,mul_zero] at hd
  exact dist_le_zero.mp hd

private theorem inverse_lift
    (h : NormalControl (A ∩ U) L C)
    (ht : ∀ y ∈ A ∩ U, ∃ T : Submodule ℝ E, Module.finrank ℝ T = 2 ∧
      (T : Set E) ⊆ posTangentConeAt (A ∩ U) y)
    {Ω : Set L} {F : L → E} (hf : MapsTo F Ω (A ∩ U))
    (he : ∀ a ∈ Ω, L.orthogonalProjectionOnto (F a) = a)
    (a : L) (ha : a ∈ Ω) :
    ∃ D : L →L[ℝ] E, (∀ v, L.orthogonalProjectionOnto (D v) = v) ∧
      ∀ b ∈ Ω, ‖F b - F a - D (b-a)‖ ≤ 8*C*Real.sqrt ‖b-a‖*‖b-a‖ := by
  obtain ⟨D,hD⟩ := h.lift (hf ha) (ht _ (hf ha))
  refine ⟨D,fun v ↦ (hD v).1,?_⟩
  intro b hb
  have hd : ‖F b-F a‖ ≤ 2*‖b-a‖ := by
    simpa only [he b hb,he a ha,dist_eq_norm] using h.dist_le (hf ha) (hf hb)
  have hz : Real.sqrt ‖F b-F a‖ ≤ 2*Real.sqrt ‖b-a‖ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
    linarith [norm_nonneg (b-a)]
  have hh : L.orthogonalProjectionOnto (D (b-a)) = L.orthogonalProjectionOnto (F b-F a) := by
    rw [(hD _).1,map_sub,he b hb,he a ha]
  have hC := h.nonneg
  refine (h.tangent_error (hf ha) (hf hb) (hD _).2 hh).trans ?_
  calc
    _ ≤ 2*C*(2*Real.sqrt ‖b-a‖)*(2*‖b-a‖) := by gcongr
    _ = _ := by ring

end SurfaceHeight

end LeanGeometry.Ilmanen1995

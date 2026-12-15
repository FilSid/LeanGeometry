module

public import LeanGeometry.Ilmanen1995.PositiveSurfaceDirections
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Seq
import all LeanGeometry.Ilmanen1995.LocalNormalControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Projection and linear lifts on a patch with height decay -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace SurfaceHeight

variable {A : Set E} {L : Submodule ℝ E} {C : ℝ} {y z : E}

omit [FiniteDimensional ℝ E] in
private theorem annihilates {w t : E}
    (hw : ∀ z ∈ A, |⟪w,z-y⟫_ℝ| ≤ C * Real.sqrt ‖z-y‖ * ‖z-y‖)
    (ht : t ∈ posTangentConeAt A y) : ⟪w,t⟫_ℝ = 0 := by
  obtain ⟨c,d,hd,hA,he⟩ := mem_tangentConeAt_iff_exists_seq.mp ht
  have hv : Tendsto (fun n ↦ C * Real.sqrt ‖d n‖ * ‖c n • d n‖) atTop (𝓝 0) := by
    simpa using (hd.norm.sqrt.const_mul C).mul he.norm
  have h1 : |⟪w,t⟫_ℝ| ≤ 0 := by
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.inner he).abs) hv
    filter_upwards [hA] with n hn
    have hh := hw _ hn
    rw [add_sub_cancel_left] at hh
    change |⟪w,c n • d n⟫_ℝ| ≤ _
    rw [NNReal.smul_def,real_inner_smul_right,abs_mul,abs_of_nonneg (c n).coe_nonneg,
      norm_smul,Real.norm_of_nonneg (c n).coe_nonneg]
    exact (mul_le_mul_of_nonneg_left hh (c n).coe_nonneg).trans_eq (by ring)
  exact abs_nonpos_iff.mp h1

omit [FiniteDimensional ℝ E] in
private theorem NormalControl.witness (h : NormalControl A L C) (hy : y ∈ A)
    {a : E} (ha : a ∈ Lᗮ) :
    ∃ v w : E, ⟪v,a⟫_ℝ = ‖a‖ ∧ v ∈ Lᗮ ∧ ‖v-w‖ ≤ 1/4 ∧
      (∀ z ∈ A, |⟪w,z-y⟫_ℝ| ≤ C * Real.sqrt ‖z-y‖ * ‖z-y‖) ∧
      ∀ t ∈ posTangentConeAt A y, ⟪w,t⟫_ℝ = 0 := by
  let v := ‖a‖⁻¹ • a
  have hv : v ∈ Lᗮ := Lᗮ.smul_mem _ ha
  have hn : ‖v‖ ≤ 1 := by
    rw [show v = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_le_one
  obtain ⟨w,hw,hz⟩ := h.estimate y hy v hv hn
  refine ⟨v,w,?_,hv,hw,hz,fun _ ht ↦ annihilates hz ht⟩
  rw [show v = _ from rfl,real_inner_smul_left,real_inner_self_eq_norm_sq]
  by_cases h0 : a = 0
  · simp [h0]
  field_simp [norm_ne_zero_iff.mpr h0]

omit [FiniteDimensional ℝ E] in
private theorem inner_comparison {v w a : E} (hv : ‖v-w‖ ≤ 1/4) :
    ⟪v,a⟫_ℝ ≤ 1/4 * ‖a‖ + |⟪w,a⟫_ℝ| := by
  have hh := (real_inner_le_norm (v-w) a).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  rw [inner_sub_left] at hh
  linarith [le_abs_self ⟪w,a⟫_ℝ]

private theorem NormalControl.dist_le (h : NormalControl A L C) (hy : y ∈ A) (hz : z ∈ A) :
    dist z y ≤ 2 * dist (L.orthogonalProjectionOnto z) (L.orthogonalProjectionOnto y) := by
  obtain ⟨v,w,he,hv,hw,hh,_⟩ := h.witness hy (L.sub_starProjection_mem_orthogonal (z-y))
  have ho := L.inner_left_of_mem_orthogonal (L.starProjection_apply_mem (z-y)) hv
  rw [inner_sub_right,ho,sub_zero] at he
  have h1 := inner_comparison (a := z-y) hw
  have h2 := (hh z hz).trans (mul_le_mul_of_nonneg_right (h.small y hy z hz) (norm_nonneg _))
  have h3 := norm_le_norm_add_norm_sub (L.starProjection (z-y)) (z-y)
  rw [norm_sub_rev (L.starProjection (z-y))] at h3
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  change ‖z-y‖ ≤ 2 * ‖L.starProjection (z-y)‖
  linarith

private theorem NormalControl.tangent_ker (h : NormalControl A L C) (hy : y ∈ A)
    {t : E} (ht : t ∈ posTangentConeAt A y) (hp : L.orthogonalProjectionOnto t = 0) :
    t = 0 := by
  obtain ⟨v,w,he,_,hw,_,hh⟩ := h.witness hy (L.orthogonalProjectionOnto_eq_zero_iff.mp hp)
  have h1 := inner_comparison (a := t) hw
  rw [he,hh t ht,abs_zero] at h1
  exact norm_eq_zero.mp (by linarith [norm_nonneg t])

private theorem NormalControl.tangent_error (h : NormalControl A L C) (hy : y ∈ A) (hz : z ∈ A)
    {t : E} (ht : t ∈ posTangentConeAt A y)
    (hp : L.orthogonalProjectionOnto t = L.orthogonalProjectionOnto (z-y)) :
    ‖z-y-t‖ ≤ 2*C*Real.sqrt ‖z-y‖*‖z-y‖ := by
  have he : z-y-t ∈ Lᗮ := L.orthogonalProjectionOnto_eq_zero_iff.mp (by rw [map_sub,hp,sub_self])
  obtain ⟨v,w,hv,_,hw,hz',hh⟩ := h.witness hy he
  have h1 := inner_comparison (a := z-y-t) hw
  rw [hv,inner_sub_right,hh t ht,sub_zero] at h1
  linarith [hz' z hz,norm_nonneg (z-y-t)]

private theorem NormalControl.lift (h : NormalControl A L C) (hy : y ∈ A)
    (ht : ∃ T : Submodule ℝ E, Module.finrank ℝ T = 2 ∧
      (T : Set E) ⊆ posTangentConeAt A y) :
    ∃ D : L →L[ℝ] E, ∀ a : L, L.orthogonalProjectionOnto (D a) = a ∧
      D a ∈ posTangentConeAt A y := by
  obtain ⟨T,hT,ht⟩ := ht
  let π := (L.orthogonalProjectionOnto.comp T.subtypeL).toLinearMap
  have hi : Injective π := by
    intro u v he
    have hh : π (u-v) = 0 := by rw [map_sub,he,sub_self]
    exact sub_eq_zero.mp (Subtype.ext (h.tangent_ker hy (ht (u-v).property) hh))
  have hs : Surjective π :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hT.trans h.dim.symm)).mp hi
  let e := (LinearEquiv.ofBijective π ⟨hi,hs⟩).toContinuousLinearEquiv
  refine ⟨T.subtypeL.comp (e.symm : L →L[ℝ] T),fun a ↦ ⟨?_,ht (e.symm a).property⟩⟩
  exact e.apply_symm_apply a

end SurfaceHeight

end LeanGeometry.Ilmanen1995

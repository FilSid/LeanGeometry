module

import all LeanGeometry.Ilmanen1995.CriticalSurfaceDensityEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth truncated reciprocal tests and the normal curvature error -/

namespace LeanGeometry.Ilmanen1995

open Filter Set Topology
open scoped ContDiff
namespace ProperImmersedSurfaceSlice

private noncomputable def posCut (d x : ℝ) : ℝ :=
  ((max 0 x)^2 - (max 0 (x - 2*d))^2) / (4*d)

private noncomputable def posSlope (d x : ℝ) : ℝ :=
  (max 0 x - max 0 (x-2*d)) / (2*d)

variable {a b d x : ℝ}

private theorem posCut_deriv (d x : ℝ) : HasDerivAt (posCut d) (posSlope d x) x := by
  have h := ((hasDerivAt_posPartSq x).sub ((hasDerivAt_posPartSq (x - 2*d)).comp x
    ((hasDerivAt_id' x).sub_const (2*d)))).div_const (4*d)
  convert h using 1
  · rfl
  unfold posSlope
  ring

private theorem posCut_smooth (d : ℝ) : ContDiff ℝ 1 (posCut d) :=
  (contDiff_posPartSq.sub (contDiff_posPartSq.comp (contDiff_id.sub contDiff_const))).div_const _

private theorem posCut_of_le (hd : 0 < d) (hx : x ≤ 0) :
    posCut d x = 0 ∧ posSlope d x = 0 := by
  simp [posCut,posSlope,max_eq_left hx,max_eq_left (show x - 2*d ≤ 0 by linarith)]

private theorem posCut_of_ge (hd : 0 < d) (hx : 2*d ≤ x) :
    posCut d x = x-d ∧ posSlope d x = 1 := by
  simp only [posCut,posSlope,max_eq_right (sub_nonneg.mpr hx),max_eq_right (by linarith : 0 ≤ x)]
  constructor <;> field_simp <;> ring

private theorem posCut_bounds (hd : 0 < d) (x : ℝ) :
    0 ≤ posCut d x ∧ x-d ≤ posCut d x ∧ posCut d x ≤ max 0 x ∧ posSlope d x ∈ Icc 0 1 := by
  rcases le_total x 0 with hx|hx
  · rw [(posCut_of_le hd hx).1,(posCut_of_le hd hx).2,max_eq_left hx]
    simp [show x-d ≤ 0 by linarith]
  rcases le_total (2*d) x with hu|hu
  · rw [(posCut_of_ge hd hu).1,(posCut_of_ge hd hu).2,max_eq_right hx]
    exact ⟨by linarith,le_rfl,by linarith,zero_le_one,le_rfl⟩
  simp only [posCut,posSlope,max_eq_left (sub_nonpos.mpr hu),max_eq_right hx,show (0:ℝ)^2 = 0 from by norm_num,
    sub_zero,mem_Icc]
  exact ⟨by positivity,(le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (x-2*d)]),
    (div_le_iff₀ (by positivity)).mpr (by nlinarith),by positivity,
    (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private noncomputable def coreRad (a d x : ℝ) : ℝ := x + posCut d (a+2*d-x)

private theorem coreRad_pos (ha : 0 < a) (hd : 0 < d) (x : ℝ) :
    0 < coreRad a d x := by
  unfold coreRad
  linarith only [ha,hd,(posCut_bounds hd (a+2*d-x)).2.1]

private noncomputable def reciprocalTest (a b d x : ℝ) : ℝ :=
  posCut d (1 / coreRad a d x - 1/b)

private theorem reciprocalTest_smooth (ha : 0 < a) (hd : 0 < d) :
    ContDiff ℝ 1 (reciprocalTest a b d) := by
  have ht : ContDiff ℝ 1 (coreRad a d) :=
    contDiff_id.add ((posCut_smooth d).comp (contDiff_const.sub contDiff_id))
  exact (posCut_smooth d).comp
    ((contDiff_const.div ht (fun x ↦ (coreRad_pos ha hd x).ne')).sub contDiff_const)

private theorem reciprocalTest_data (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (x : ℝ) :
    let t := coreRad a d x
    let f := reciprocalTest a b d
    0 < t ∧ x ≤ t ∧ f x ∈ Icc 0 (1/t) ∧ 1/t - 1/b - d ≤ f x ∧
      deriv f x ∈ Icc (-(1/t^2)) 0 ∧ (x ≤ a → t = a+d ∧ deriv f x = 0) ∧
      (b ≤ x → f x = 0 ∧ deriv f x = 0) := by
  intro t f
  let u := a+2*d-x
  let v := 1/t-1/b
  have ht := coreRad_pos ha hd x
  have hc : x ≤ t := le_add_of_nonneg_right (posCut_bounds hd u).1
  have h₁ := posCut_bounds hd u
  have h₂ := posCut_bounds hd v
  have hu : HasDerivAt (coreRad a d) (1 - posSlope d u) x := by
    have h := (hasDerivAt_id' x).add ((posCut_deriv d u).comp x
      ((hasDerivAt_id' x).const_sub (a+2*d)))
    rw [show 1 - posSlope d u = 1 + posSlope d u * -1 by ring]
    exact h
  have hf : deriv f x = -(posSlope d v * (1-posSlope d u))/t^2 := by
    have h := ((posCut_deriv d v).comp x (((hasDerivAt_const x (1 : ℝ)).div hu ht.ne').sub_const (1/b))).deriv
    change deriv f x = _ at h
    rw [h]
    unfold t
    ring
  have htp : 0 < t := ht
  have hz : 0 ≤ 1/t := by positivity
  refine ⟨ht,hc,⟨h₂.1,h₂.2.2.1.trans (max_le hz (sub_le_self _ (by positivity)))⟩,
    ?_,?_,?_,?_⟩
  · exact h₂.2.1
  · rw [hf,mem_Icc,← neg_div]
    have hprod := mul_le_mul h₂.2.2.2.2 (sub_le_self 1 h₁.2.2.2.1)
      (sub_nonneg.mpr h₁.2.2.2.2) zero_le_one
    exact ⟨div_le_div_of_nonneg_right (by linarith) (sq_nonneg _),
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (mul_nonneg h₂.2.2.2.1 (sub_nonneg.mpr h₁.2.2.2.2))) (sq_nonneg _)⟩
  · intro hx
    have hh := posCut_of_ge hd (show 2*d ≤ u by unfold u; linarith)
    rw [hf,hh.2]
    change x + posCut d u = _ ∧ _
    rw [hh.1]
    exact ⟨by unfold u; ring,by simp⟩
  · intro hx
    have hh := posCut_of_le hd (show v ≤ 0 from sub_nonpos.mpr (one_div_le_one_div_of_le hb
      (hx.trans hc)))
    rw [hf,hh.2]
    exact ⟨hh.1,by simp⟩

private theorem reciprocalTest_lower {n : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hn : n^2 ≤ x) :
    let f := reciprocalTest a b d
    let P := f x + (x-n^2)*deriv f x + (1/b+d)
    (f x*n)^2 ≤ P ∧ (if x < a then 1/(a+d) else 0) ≤ P := by
  intro f P
  let t := coreRad a d x
  obtain ⟨ht,hx,hf,hl,hD,hC,_⟩ := reciprocalTest_data ha hb hd x
  have ht' : 0 < t := ht
  have hi : 1/t - 1/b - d ≤ f x := hl
  have hs : -(1/t^2) ≤ deriv f x := hD.1
  have hP : (f x*n)^2 ≤ P := by
    calc
      _ ≤ (1/t)^2 * n^2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf.1 hf.2 _) (sq_nonneg _)
      _ ≤ 1/t + (x-n^2) * (-(1/t^2)) := by
        field_simp
        linarith only [show x ≤ t from hx]
      _ ≤ P := by
        unfold P
        linarith only [hi,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hn)]
  refine ⟨hP,?_⟩
  split
  · rename_i h
    obtain ⟨h₁,h₂⟩ := hC h.le
    change t = a+d at h₁
    change deriv f x = 0 at h₂
    rw [h₁] at hi
    unfold P
    rw [h₂]
    linarith
  exact (sq_nonneg _).trans hP

private theorem reciprocalTest_curvature {H n pair η : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hη : 0 < η) (hη' : η ≤ 2)
    (hn : n^2 ≤ x) (hp : -H*n ≤ pair) :
    let v := reciprocalTest a b d x
    (2-η)*(if x < a then 1/(a+d) else 0) - (2*(1/b+d) + H^2 / (4*η)) ≤
      2*(v + (x-n^2)*deriv (reciprocalTest a b d) x) + v*pair := by
  dsimp only
  let f := reciprocalTest a b d
  have hh := reciprocalTest_lower ha hb hd hn
  have hf : 0 ≤ f x := (reciprocalTest_data ha hb hd x).2.2.1.1
  have hY : H*(f x*n) ≤ η*(f x*n)^2 + H^2/(4*η) := by
    field_simp
    nlinarith only [sq_nonneg (H - 2*η*(f x*n))]
  unfold f at *
  linarith only [hY,mul_le_mul_of_nonneg_left hp hf,mul_le_mul_of_nonneg_left hh.1 hη.le,
    mul_le_mul_of_nonneg_left hh.2 (sub_nonneg.mpr hη')]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995

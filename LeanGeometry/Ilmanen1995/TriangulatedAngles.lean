module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Angle sums of oriented vertex fans

Order the actual tangent rays by their oriented angle from the initial ray.
Positive area form on consecutive directions identifies the counterclockwise
gap with the usual Euclidean angle. The nonclosing gaps telescope. An
interior fan closes around the initial ray and a boundary fan ends at its
opposite.
-/

namespace LeanGeometry.Ilmanen1995

open Set
open scoped BigOperators

/-- The representative of an oriented angle in the interval `[0, 2π)`. -/
@[expose] public noncomputable def angleNonnegativeRepresentative (a : Real.Angle) : ℝ :=
  if a.toReal < 0 then a.toReal + 2 * Real.pi else a.toReal

/-- The chosen nonnegative representative lies in one half-open turn. -/
public theorem angleNonnegativeRepresentative_mem_Ico (a : Real.Angle) :
    angleNonnegativeRepresentative a ∈ Ico 0 (2 * Real.pi) := by
  unfold angleNonnegativeRepresentative
  by_cases h : a.toReal < 0
  · rw [ite_eq_left h]
    exact ⟨by linarith [Real.Angle.neg_pi_lt_toReal a, Real.pi_pos], by linarith⟩
  · rw [ite_eq_right h]
    exact ⟨le_of_not_gt h, by linarith [Real.Angle.toReal_le_pi a, Real.pi_pos]⟩

/-- Taking the representative preserves the oriented angle. -/
public theorem angleNonnegativeRepresentative_coe (a : Real.Angle) :
    (angleNonnegativeRepresentative a : Real.Angle) = a := by
  unfold angleNonnegativeRepresentative
  by_cases h : a.toReal < 0
  · rw [ite_eq_left h, Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_two_pi, add_zero]
  · rw [ite_eq_right h, Real.Angle.coe_toReal]

private theorem angleNonnegativeRepresentative_zero :
    angleNonnegativeRepresentative 0 = 0 := by
  simp [angleNonnegativeRepresentative]

private theorem angleNonnegativeRepresentative_pi :
    angleNonnegativeRepresentative (Real.pi : Real.Angle) = Real.pi := by
  simp [angleNonnegativeRepresentative, Real.pi_pos.le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2))

/-- An endomorphism of an oriented Euclidean plane multiplies signed areas by
its determinant. This computes the orientation of adjacent mapped rays. -/
public theorem areaForm_map_pair_eq_det_mul (L : E →ₗ[ℝ] E) (u v : E) :
    o.areaForm (L u) (L v) = LinearMap.det L * o.areaForm u v := by
  classical
  have hdim : Module.finrank ℝ E = 2 := Fact.out
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by rw [hdim]; decide)
  let b := Module.finBasisOfFinrankEq ℝ E hdim
  have hm : (![L u, L v] : Fin 2 → E) = L ∘ ![u, v] := by
    funext i
    fin_cases i <;> rfl
  rw [o.areaForm_to_volumeForm, o.areaForm_to_volumeForm, hm, o.volumeForm.eq_smul_basis_det b]
  simp only [smul_apply, b.det_comp, smul_eq_mul]
  ring

/-- A positive determinant preserves the strict positive orientation of a
pair of tangent rays. -/
public theorem areaForm_map_pair_pos_iff {L : E →ₗ[ℝ] E} (hL : 0 < LinearMap.det L) (u v : E) :
    0 < o.areaForm (L u) (L v) ↔ 0 < o.areaForm u v := by
  rw [areaForm_map_pair_eq_det_mul o L u v]
  exact ⟨fun h ↦ pos_of_mul_pos_right h hL.le, mul_pos hL⟩

private theorem angle_eq_gap_of_areaForm_pos {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hpos : 0 < o.areaForm u v) {a : ℝ} (ha : a ∈ Ico 0 (2 * Real.pi))
    (hangle : (a : Real.Angle) = o.oangle u v) :
    InnerProductGeometry.angle u v = a := by
  have him : (o.kahler u v).im = o.areaForm u v := by
    simp [o.kahler_apply_apply, Complex.real_smul]
  have hsin : 0 < Real.sin a := by
    rw [← Real.Angle.sin_coe, hangle, Orientation.oangle, Real.Angle.sin_coe, Complex.sin_arg, him]
    exact div_pos hpos (norm_pos_iff.mpr (o.kahler_ne_zero hu hv))
  have hle : a ≤ Real.pi := by
    by_contra! hh
    have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hh)
      (show a - Real.pi < Real.pi by linarith [ha.2])
    rw [Real.sin_sub_pi] at h
    linarith
  rw [o.angle_eq_abs_oangle_toReal hu hv, ← hangle,
    Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [ha.1, Real.pi_pos], hle⟩, abs_of_nonneg ha.1]

/-- In an oriented open fan, the sum of genuine successive angles equals
the counterclockwise sector from its first ray to its last ray. -/
public theorem sum_fan_angles_eq_last_phase {m : ℕ} (v : Fin (m + 2) → E)
    (hv : ∀ i, v i ≠ 0)
    (horder : StrictMono fun i ↦ angleNonnegativeRepresentative (o.oangle (v 0) (v i)))
    (hpos : ∀ i : Fin (m + 1), 0 < o.areaForm (v i.castSucc) (v i.succ)) :
    (∑ i : Fin (m + 1), InnerProductGeometry.angle (v i.castSucc) (v i.succ)) =
      angleNonnegativeRepresentative (o.oangle (v 0) (v (Fin.last (m + 1)))) := by
  let θ (i : Fin (m + 2)) := angleNonnegativeRepresentative (o.oangle (v 0) (v i))
  have hθ (i) : θ i ∈ Ico 0 (2 * Real.pi) := angleNonnegativeRepresentative_mem_Ico _
  have hcoe (i) : (θ i : Real.Angle) = o.oangle (v 0) (v i) :=
    angleNonnegativeRepresentative_coe _
  have hzero : θ 0 = 0 := by simp [θ, angleNonnegativeRepresentative_zero]
  have hAngle (i : Fin (m + 1)) :
      InnerProductGeometry.angle (v i.castSucc) (v i.succ) = θ i.succ - θ i.castSucc := by
    apply angle_eq_gap_of_areaForm_pos o (hv _) (hv _) (hpos i)
    · exact ⟨sub_nonneg.mpr (horder Fin.castSucc_lt_succ).le,
        (sub_le_self _ (hθ i.castSucc).1).trans_lt (hθ i.succ).2⟩
    · rw [Real.Angle.coe_sub, hcoe, hcoe, o.oangle_sub_left (hv 0) (hv i.castSucc) (hv i.succ)]
  simp_rw [hAngle]
  rw [Finset.sum_sub_distrib]
  have h₁ := Fin.sum_univ_succ θ
  have h₂ := Fin.sum_univ_castSucc θ
  change _ = θ (Fin.last (m + 1))
  linarith only [h₁, h₂, hzero]

/-- For an interior fan, positive successive sectors and strict angular
ordering of the tangent rays give total Euclidean angle `2π`, including
the closing sector. The first vector in the list is the direction from which
the ordering is measured. -/
public theorem sum_interior_fan_angles_eq_two_pi {m : ℕ} (v : Fin (m + 2) → E)
    (hv : ∀ i, v i ≠ 0)
    (horder : StrictMono fun i ↦ angleNonnegativeRepresentative (o.oangle (v 0) (v i)))
    (hpos : ∀ i : Fin (m + 1), 0 < o.areaForm (v i.castSucc) (v i.succ))
    (hclose : 0 < o.areaForm (v (Fin.last (m + 1))) (v 0)) :
    (∑ i : Fin (m + 1), InnerProductGeometry.angle (v i.castSucc) (v i.succ)) +
      InnerProductGeometry.angle (v (Fin.last (m + 1))) (v 0) = 2 * Real.pi := by
  rw [sum_fan_angles_eq_last_phase o v hv horder hpos]
  let θ := angleNonnegativeRepresentative (o.oangle (v 0) (v (Fin.last (m + 1))))
  have hθ : θ ∈ Ico 0 (2 * Real.pi) := angleNonnegativeRepresentative_mem_Ico _
  have hzero : angleNonnegativeRepresentative (o.oangle (v 0) (v 0)) = 0 := by
    rw [o.oangle_self, angleNonnegativeRepresentative_zero]
  have hLastPos : 0 < θ := by
    have h := horder (show (0 : Fin (m + 2)) < Fin.last (m + 1) from
      Nat.zero_lt_succ m)
    exact hzero ▸ h
  have hAngle : InnerProductGeometry.angle (v (Fin.last (m + 1))) (v 0) = 2 * Real.pi - θ := by
    apply angle_eq_gap_of_areaForm_pos o (hv _) (hv _) hclose
    · exact ⟨sub_nonneg.mpr hθ.2.le, sub_lt_self _ hLastPos⟩
    · rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, zero_sub, angleNonnegativeRepresentative_coe]
      exact (o.oangle_rev _ _).symm
  change θ + _ = _
  rw [hAngle]
  ring

/-- A boundary fan whose last tangent ray is opposite the first has total
Euclidean angle `π`. Strict angular ordering and positive orientation of
each consecutive sector rule out a wrapped traversal. -/
public theorem sum_boundary_fan_angles_eq_pi {m : ℕ} (v : Fin (m + 2) → E)
    (hv : ∀ i, v i ≠ 0)
    (horder : StrictMono fun i ↦ angleNonnegativeRepresentative (o.oangle (v 0) (v i)))
    (hpos : ∀ i : Fin (m + 1), 0 < o.areaForm (v i.castSucc) (v i.succ))
    (hOpp : SameRay ℝ (-v 0) (v (Fin.last (m + 1)))) :
    (∑ i : Fin (m + 1), InnerProductGeometry.angle (v i.castSucc) (v i.succ)) = Real.pi := by
  have hOppAngle : o.oangle (-v 0) (v (Fin.last (m + 1))) = 0 :=
    o.oangle_eq_zero_iff_sameRay.mpr hOpp
  have hEnd := (o.oangle_add (hv 0) (neg_ne_zero.mpr (hv 0)) (hv (Fin.last (m + 1)))).symm
  rw [hOppAngle, add_zero, o.oangle_neg_right (hv 0) (hv 0), o.oangle_self, zero_add] at hEnd
  rw [sum_fan_angles_eq_last_phase o v hv horder hpos, hEnd, angleNonnegativeRepresentative_pi]

end LeanGeometry.Ilmanen1995

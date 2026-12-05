module

public import LeanGeometry.Ilmanen1995.BoundaryTurning
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
import Mathlib.Tactic.Linarith

/-! # Invariance of the boundary turning index under deformation

A continuous deformation preserving the corner-angle congruences preserves
the total signed turning. The real-valued total stays in the discrete set
of integer multiples of the period.
-/

namespace LeanGeometry.Ilmanen1995

open Set
open scoped BigOperators

private theorem int_not_half_int (k m : ℤ) : (k : ℝ) + 1 / 2 ≠ (m : ℝ) := by
  intro h
  have hRe : 2 * (k : ℝ) + 1 = 2 * (m : ℝ) := by linarith
  have hInt : 2 * k + 1 = 2 * m := by exact_mod_cast hRe
  omega

/-- A real-valued continuous function on a closed interval with values
in the integer multiples of a positive period has equal endpoint values. -/
public theorem eq_endpoints_of_continuousOn_mem_int_mul
    {f : ℝ → ℝ} {a b period : ℝ} (hab : a ≤ b) (hperiod : 0 < period)
    (hf : ContinuousOn f (Icc a b))
    (hInt : ∀ t ∈ Icc a b, ∃ n : ℤ, f t = (n : ℝ) * period) :
    f b = f a := by
  obtain ⟨k, hk⟩ := hInt a (left_mem_Icc.mpr hab)
  obtain ⟨l, hl⟩ := hInt b (right_mem_Icc.mpr hab)
  have hConnected :
      Icc (min (f a) (f b)) (max (f a) (f b)) ⊆ f '' Icc a b := by
    rcases le_total (f a) (f b) with h | h
    · simpa only [min_eq_left h, max_eq_right h] using intermediate_value_Icc hab hf
    · simpa only [min_eq_right h, max_eq_left h] using intermediate_value_Icc' hab hf
  have hNoGap {k l : ℤ} (hkl : k < l) (hlo : min (f a) (f b) = (k : ℝ) * period)
      (hhi : max (f a) (f b) = (l : ℝ) * period) : False := by
    have hCast : (k : ℝ) + 1 ≤ (l : ℝ) := by
      exact_mod_cast (show k + 1 ≤ l by omega)
    have hBetween : ((k : ℝ) + 1 / 2) * period ∈ Icc (min (f a) (f b)) (max (f a) (f b)) := by
      rw [hlo, hhi]
      refine ⟨mul_le_mul_of_nonneg_right ?_ hperiod.le, mul_le_mul_of_nonneg_right ?_ hperiod.le⟩
      · linarith
      · linarith
    obtain ⟨x, hx, hfx⟩ := hConnected hBetween
    obtain ⟨m, hm⟩ := hInt x hx
    have hEq : ((k : ℝ) + 1 / 2) * period = (m : ℝ) * period := hfx.symm.trans hm
    exact int_not_half_int k m (mul_right_cancel₀ hperiod.ne' hEq)
  rcases lt_trichotomy k l with h | h | h
  · have hkl : f a ≤ f b := by
      rw [hk, hl]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hperiod.le
    exact (hNoGap h ((min_eq_left hkl).trans hk) ((max_eq_right hkl).trans hl)).elim
  · rw [hk, hl, h]
  · have hkl : f b ≤ f a := by
      rw [hk, hl]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hperiod.le
    exact (hNoGap h ((min_eq_right hkl).trans hl) ((max_eq_left hkl).trans hk)).elim

/-- The total signed turning is unchanged along a continuous deformation
of edge phases and corner angles that preserves their congruences. -/
public theorem sum_tangentAngle_changes_add_corners_eq_of_homotopy
    {ι : Type*} [Fintype ι] (next : Equiv.Perm ι) {a b : ℝ} (hab : a ≤ b)
    (start finish corner : ℝ → ι → ℝ)
    (hStart : ∀ i, ContinuousOn (fun t ↦ start t i) (Icc a b))
    (hFinish : ∀ i, ContinuousOn (fun t ↦ finish t i) (Icc a b))
    (hCorner : ∀ i, ContinuousOn (fun t ↦ corner t i) (Icc a b))
    (hMatch : ∀ t ∈ Icc a b, ∀ i,
      (corner t i : Real.Angle) = ((start t (next i) - finish t i : ℝ) : Real.Angle)) :
    (∑ i, (finish b i - start b i + corner b i)) =
      ∑ i, (finish a i - start a i + corner a i) := by
  apply eq_endpoints_of_continuousOn_mem_int_mul hab (show 0 < 2 * Real.pi by positivity)
  · exact continuousOn_finsetSum _ (fun i _ ↦ ((hFinish i).sub (hStart i)).add (hCorner i))
  · intro t ht
    exact sum_tangentAngle_changes_add_corners_eq_int_mul_two_pi
      next (start t) (finish t) (corner t) (hMatch t ht)

private theorem toReal_oangle_pos_of_areaForm_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2))
    {u v : E} (h : 0 < o.areaForm u v) :
    0 < (o.oangle u v).toReal := by
  have hu : u ≠ 0 := by rintro rfl; simp at h
  have hv : v ≠ 0 := by rintro rfl; simp at h
  have him : (o.kahler u v).im = o.areaForm u v := by
    simp [o.kahler_apply_apply, Complex.real_smul]
  have hsin : 0 < Real.Angle.sin (o.oangle u v) := by
    rw [Orientation.oangle, Real.Angle.sin_coe, Complex.sin_arg, him]
    exact div_pos h (norm_pos_iff.mpr (o.kahler_ne_zero hu hv))
  exact (Real.Angle.toReal_mem_Ioo_iff_sign_pos.mpr (by
    rw [Real.Angle.sign, sign_eq_one_iff]
    exact hsin)).1

/-- The three exterior angles of a positively oriented Euclidean
triangle have total signed turning `2π`. Here `u` and `v` are two
consecutive edge vectors, and the third is forced by closure. -/
public theorem triangle_exterior_turns_sum_eq_two_pi {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2))
    {u v : E} (h : 0 < o.areaForm u v) :
    (o.oangle u v).toReal + (o.oangle v (-(u + v))).toReal +
      (o.oangle (-(u + v)) u).toReal = 2 * Real.pi := by
  let w := -(u + v)
  change (o.oangle u v).toReal + (o.oangle v w).toReal + (o.oangle w u).toReal = _
  have hVw : o.areaForm v w = o.areaForm u v := by
    simp [w, ← o.areaForm_swap u v]
  have hWu : o.areaForm w u = o.areaForm u v := by
    simp [w, LinearMap.add_apply, LinearMap.neg_apply, ← o.areaForm_swap u v]
  have hu : u ≠ 0 := by rintro rfl; simp at h
  have hv : v ≠ 0 := by rintro rfl; simp at h
  have hw : w ≠ 0 := by
    intro hw
    simp [hw] at hVw
    linarith
  have hMod : (((o.oangle u v).toReal + (o.oangle v w).toReal +
      (o.oangle w u).toReal : ℝ) : Real.Angle) = 0 := by
    simp only [Real.Angle.coe_add, Real.Angle.coe_toReal, o.oangle_add_cyc3 hu hv hw]
  obtain ⟨n, hn⟩ := Real.Angle.coe_eq_zero_iff.mp hMod
  rw [zsmul_eq_mul] at hn
  have hAllPos : 0 < (o.oangle u v).toReal + (o.oangle v w).toReal + (o.oangle w u).toReal :=
    add_pos (add_pos (toReal_oangle_pos_of_areaForm_pos o h)
      (toReal_oangle_pos_of_areaForm_pos o (hVw.symm ▸ h)))
      (toReal_oangle_pos_of_areaForm_pos o (hWu.symm ▸ h))
  have hAllLt : (o.oangle u v).toReal + (o.oangle v w).toReal + (o.oangle w u).toReal <
      2 * (2 * Real.pi) := by
    linarith [Real.Angle.toReal_le_pi (o.oangle u v), Real.Angle.toReal_le_pi (o.oangle v w),
      Real.Angle.toReal_le_pi (o.oangle w u), Real.pi_pos]
  have hPos : 0 < 2 * Real.pi := by positivity
  have hnPos : (0 : ℝ) < n := pos_of_mul_pos_left (hn.symm ▸ hAllPos) hPos.le
  have hnLt : (n : ℝ) < 2 := by
    by_contra! hGe
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hGe hPos.le)) (hn.symm ▸ hAllLt)
  have hnPos' : (0 : ℤ) < n := by exact_mod_cast hnPos
  have hnLt' : n < (2 : ℤ) := by exact_mod_cast hnLt
  have hnOne : n = 1 := by omega
  simpa [hnOne] using hn.symm

end LeanGeometry.Ilmanen1995

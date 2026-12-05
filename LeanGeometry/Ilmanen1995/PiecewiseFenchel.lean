module

public import LeanGeometry.Ilmanen1995.Fenchel
import all LeanGeometry.Ilmanen1995.Fenchel
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Fenchel's bound with finitely many changes of regular coordinates -/

namespace LeanGeometry.Ilmanen1995

open Function Set Filter MeasureTheory InnerProductGeometry
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A continuous unit tangent with finitely many derivative exceptions
has angular displacement bounded by its integrated speed. The actual
angular triangle inequality joins the bounds at each exception. -/
public theorem angle_le_integral_norm_deriv_of_finite_exceptions
    {T V : ℝ → E} {a b : ℝ} (hab : a ≤ b) (marks : Finset ℝ)
    (hT : ContinuousOn T (Icc a b)) (hUnit : ∀ x ∈ Icc a b, ‖T x‖ = 1)
    (hV : ∀ x ∈ Ioo a b, x ∉ marks → HasDerivAt T (V x) x)
    (hInt : IntervalIntegrable (fun x ↦ ‖V x‖) volume a b) :
    angle (T a) (T b) ≤ ∫ x in a..b, ‖V x‖ := by
  classical
  induction marks using Finset.induction_on generalizing a b with
  | empty =>
    exact angle_le_integral_norm_deriv_of_norm_eq_one hab hT
      (fun x hx ↦ hV x hx (by simp)) hUnit hInt
  | @insert c marks _ ih =>
    by_cases hc : c ∈ Ioo a b
    · have hLeft : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2.le
      have hRight : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1.le
      have hIntLeft : IntervalIntegrable (fun x ↦ ‖V x‖) volume a c := hInt.mono_set (by
        simpa only [uIcc_of_le hc.1.le,uIcc_of_le hab] using hLeft)
      have hIntRight : IntervalIntegrable (fun x ↦ ‖V x‖) volume c b := hInt.mono_set (by
        simpa only [uIcc_of_le hc.2.le,uIcc_of_le hab] using hRight)
      have hAngleLeft := ih hc.1.le (hT.mono hLeft) (fun x hx ↦ hUnit x (hLeft hx))
        (fun x hx hm ↦ hV x ⟨hx.1,hx.2.trans hc.2⟩
          (by simp only [Finset.mem_insert,not_or]; exact ⟨hx.2.ne,hm⟩)) hIntLeft
      have hAngleRight := ih hc.2.le (hT.mono hRight) (fun x hx ↦ hUnit x (hRight hx))
        (fun x hx hm ↦ hV x ⟨hc.1.trans hx.1,hx.2⟩
          (by simp only [Finset.mem_insert,not_or]; exact ⟨hx.1.ne',hm⟩)) hIntRight
      rw [← intervalIntegral.integral_add_adjacent_intervals hIntLeft hIntRight]
      exact (angle_le_angle_add_angle _ _ _).trans (add_le_add hAngleLeft hAngleRight)
    · apply ih hab hT hUnit _ hInt
      intro x hx hm
      exact hV x hx (by
        simp only [Finset.mem_insert,not_or]
        exact ⟨fun heq ↦ hc (heq ▸ hx),hm⟩)

/-- Fenchel's `2π` estimate for a continuous cyclic unit tangent which is
regularly differentiated between finitely many joins. The positive speed
may jump at those joins, and the vanishing weighted tangent mean is the
closed ambient curve condition. -/
public theorem two_pi_le_integral_norm_deriv_of_piecewise_closed_unit_path [CompleteSpace E]
    {T V : ℝ → E} {speed : ℝ → ℝ} {a b : ℝ} (hab : a < b) (marks : Finset ℝ)
    (hT : ContinuousOn T (Icc a b)) (hUnit : ∀ x ∈ Icc a b, ‖T x‖ = 1)
    (hV : ∀ x ∈ Ioo a b, x ∉ marks → HasDerivAt T (V x) x)
    (hVInt : IntervalIntegrable (fun x ↦ ‖V x‖) volume a b) (hClosed : T b = T a)
    (hSpeed : IntervalIntegrable speed volume a b) (hPos : ∀ x ∈ Ioo a b, 0 < speed x)
    (hMean : (∫ x in a..b, speed x • T x) = 0) :
    2 * Real.pi ≤ ∫ x in a..b, ‖V x‖ := by
  by_contra! hLength
  let L : ℝ := ∫ x in a..b, ‖V x‖
  have hLen : L < 2 * Real.pi := hLength
  have hL₀ : 0 ≤ L := intervalIntegral.integral_nonneg_of_forall hab.le (fun _ ↦ norm_nonneg _)
  let C : ℝ → ℝ := fun x ↦ ∫ s in a..x, ‖V s‖
  have hInt {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      IntervalIntegrable (fun s ↦ ‖V s‖) volume x y := hVInt.mono_set (by
    simpa only [uIcc_of_le hxy,uIcc_of_le hab.le] using Icc_subset_Icc hx hy)
  have hC : ContinuousOn C (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hVInt left_mem_uIcc
  obtain ⟨m, hm, hHalf⟩ := intermediate_value_Icc hab.le hC
    (show L / 2 ∈ Icc (C a) (C b) from
      ⟨by dsimp [C]; rw [intervalIntegral.integral_same]; linarith,
        by change L / 2 ≤ L; linarith⟩)
  have hRest : (∫ x in m..b, ‖V x‖) = L / 2 := by
    have hAdd := intervalIntegral.integral_add_adjacent_intervals
      (hInt le_rfl hm.1 hm.2) (hInt hm.1 hm.2 le_rfl)
    change (∫ x in a..m, ‖V x‖) = L / 2 at hHalf
    change (∫ x in a..m, ‖V x‖) + (∫ x in m..b, ‖V x‖) = L at hAdd
    linarith
  have hAngle {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      angle (T x) (T y) ≤ ∫ u in x..y, ‖V u‖ :=
    angle_le_integral_norm_deriv_of_finite_exceptions hxy marks (hT.mono (Icc_subset_Icc hx hy))
      (fun u hu ↦ hUnit u ⟨hx.trans hu.1, hu.2.trans hy⟩)
      (fun u hu ↦ hV _ ⟨hx.trans_lt hu.1, hu.2.trans_le hy⟩) (hInt hx hxy hy)
  have hAll x (hx : x ∈ Icc a b) : angle (T a) (T x) + angle (T m) (T x) < Real.pi := by
    by_cases hxm : x ≤ m
    · have h₁ := hAngle le_rfl hx.1 hx.2
      have h₂ := hAngle hx.1 hxm hm.2
      rw [angle_comm (T x) (T m)] at h₂
      have hAdd := intervalIntegral.integral_add_adjacent_intervals
        (hInt le_rfl hx.1 hx.2) (hInt hx.1 hxm hm.2)
      change (∫ x in a..m, ‖V x‖) = L / 2 at hHalf
      linarith
    · have h₁ := hAngle hx.1 hx.2 le_rfl
      rw [angle_comm (T x) (T b), hClosed] at h₁
      have h₂ := hAngle hm.1 (le_of_not_ge hxm) hx.2
      have hAdd := intervalIntegral.integral_add_adjacent_intervals
        (hInt hm.1 (le_of_not_ge hxm) hx.2) (hInt hx.1 hx.2 le_rfl)
      linarith
  let p := T a + T m
  have hDot x (hx : x ∈ Icc a b) : 0 < ⟪p, T x⟫_ℝ :=
    inner_add_pos_of_angle_add_lt_pi (hUnit _ (left_mem_Icc.mpr hab.le)) (hUnit _ hm)
      (hUnit x hx) (hAll x hx)
  let f : ℝ → ℝ := fun x ↦ speed x * ⟪p, T x⟫_ℝ
  have hf : IntervalIntegrable f volume a b := hSpeed.mul_continuousOn (by
    rw [uIcc_of_le hab.le]
    exact continuousOn_const.inner hT)
  have hPositive := intervalIntegral.intervalIntegral_pos_of_pos_on hf
    (fun x hx ↦ mul_pos (hPos x hx) (hDot x (Ioo_subset_Icc_self hx))) hab
  have hW : IntervalIntegrable (fun x ↦ speed x • T x) volume a b :=
    hSpeed.smul_continuousOn (uIcc_of_le hab.le ▸ hT)
  have hIntZero : (∫ x in a..b, f x) = 0 := by
    calc
      (∫ x in a..b, f x) = ∫ x in a..b, (innerSL ℝ p) (speed x • T x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        simp [f]
      _ = (innerSL ℝ p) (∫ x in a..b, speed x • T x) :=
        (innerSL ℝ p).intervalIntegral_comp_comm hW
      _ = 0 := by rw [hMean, map_zero]
  exact (ne_of_gt hPositive) hIntZero

end LeanGeometry.Ilmanen1995

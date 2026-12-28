module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Complex.Basic

/-! # Compact support after a cutoff on a projection

A projection of the singular set need not detect all regular points.
Only one implication is required for compact support. Extra zeros of
the polynomial will have to be addressed in the measure argument.
-/

public section
namespace LeanGeometry.Kahler

open Real Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]

/-- A test supported over a compact ambient set becomes compactly
supported on the regular part after multiplying by this cutoff. -/
theorem hasCompactSupport_projection {j : X → Y} (hj : IsInducing j)
    {K : Set Y} (hK : IsCompact K) {t : X → ℝ} (ht : ∀ x, t x ≠ 0 → j x ∈ K)
    {m : ℕ} {U : Y → Fin m → ℂ} (hU : Continuous U)
    (P : MvPolynomial (Fin m) ℂ) (hP : ∀ y, y ∉ range j → MvPolynomial.eval (U y) P = 0)
    (k : ℕ) :
    HasCompactSupport (fun x ↦
      smoothTransition (((k : ℝ) + 1) * ‖MvPolynomial.eval (U (j x)) P‖ ^ 2 - 1) * t x) := by
  let h (y : Y) := ((k : ℝ) + 1) * ‖MvPolynomial.eval (U y) P‖ ^ 2 - 1
  have hc : Continuous h :=
    (continuous_const.mul ((P.continuous_eval.comp hU).norm.pow 2)).sub continuous_const
  have hs : IsCompact (K ∩ {y | 0 ≤ h y}) :=
    hK.inter_right (isClosed_le continuous_const hc)
  have hr : K ∩ {y | 0 ≤ h y} ⊆ range j := by
    intro y hy
    by_contra hn
    have h' : 0 ≤ h y := hy.2
    simp [h,hP y hn] at h'
    exact not_le_of_gt zero_lt_one h'
  apply HasCompactSupport.of_support_subset_isCompact (hj.isCompact_preimage' hs hr)
  intro x hx
  have hm : smoothTransition (h (j x)) ≠ 0 := left_ne_zero_of_mul hx
  rw [Ne,smoothTransition.zero_iff_nonpos,not_le] at hm
  exact ⟨ht x (right_ne_zero_of_mul hx),hm.le⟩

end LeanGeometry.Kahler

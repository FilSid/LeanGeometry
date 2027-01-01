module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Analysis.Real.Sqrt

/-!
# Separate real suprema in the graph estimate (Ilmanen 1995, (23))

The four evaluation points must be independent. Holding three fixed gives a real
upper bound for the fourth quantity. Taking one supremum at a time preserves the
same total budget, without assuming that any supremum is attained.
-/

namespace LeanGeometry.Ilmanen1995

open Set

/-- A scaled four-point estimate bounds all four ranges and passes to separate
real suprema. Even for signed functions, the square controls both sides of `C`.
No compactness or regularity of the index type is required. -/
public theorem scaledFourPoint_bddAbove_and_ciSup_le
    {ι : Type*} [Nonempty ι] {A B C D : ι → ℝ} {r η : ℝ} (hr : 0 < r)
    (h : ∀ a b c d, A a / r + B b + r * C c ^ 2 + r * D d ≤ η) :
    BddAbove (range A) ∧ BddAbove (range B) ∧ BddAbove (range C) ∧ BddAbove (range D) ∧
      iSup A / r + iSup B + r * iSup C ^ 2 + r * iSup D ≤ η := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hd (a b c d : ι) : D d ≤ (η - (A a / r + B b + r * C c ^ 2)) / r := by
    rw [le_div_iff₀' hr, le_sub_iff_add_le']
    exact h a b c d
  have bd : BddAbove (range D) := ⟨_, forall_mem_range.mpr (hd i i i)⟩
  have hc (a b c : ι) : C c ^ 2 ≤ (η - r * iSup D - (A a / r + B b)) / r := by
    rw [le_div_iff₀' hr, le_sub_iff_add_le', le_sub_iff_add_le,
      ← le_sub_iff_add_le', ← le_div_iff₀' hr]
    exact ciSup_le (hd a b c)
  have bc : BddAbove (range C) :=
    ⟨_, forall_mem_range.mpr fun c ↦ Real.le_sqrt_of_sq_le (hc i i c)⟩
  have hb (a b : ι) : B b ≤ η - r * iSup D - r * iSup C ^ 2 - A a / r := by
    rw [le_sub_iff_add_le', le_sub_iff_add_le, ← le_sub_iff_add_le', ← le_div_iff₀' hr]
    apply (Real.sq_le ((sq_nonneg _).trans (hc a b i))).mpr
    exact ⟨(Real.neg_sqrt_le_of_sq_le (hc a b i)).trans (le_ciSup bc i),
      ciSup_le fun c ↦ Real.le_sqrt_of_sq_le (hc a b c)⟩
  have bb : BddAbove (range B) := ⟨_, forall_mem_range.mpr (hb i)⟩
  have ha (a : ι) : A a ≤ (η - r * iSup D - r * iSup C ^ 2 - iSup B) * r := by
    rw [← div_le_iff₀ hr, le_sub_iff_add_le, ← le_sub_iff_add_le']
    exact ciSup_le (hb a)
  have ba : BddAbove (range A) := ⟨_, forall_mem_range.mpr ha⟩
  refine ⟨ba, bb, bc, bd, ?_⟩
  rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, ← le_sub_iff_add_le, div_le_iff₀ hr]
  exact ciSup_le ha

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ω : Set X} {H : X → Y} {r η : ℝ}

/-- The height, first derivative and Hessian have bounded norm ranges on `Ω`,
and their real suprema satisfy the four-term estimate with no loss in `η`. -/
public theorem graph_bddAbove_and_ciSup_le_of_fourPoint_le
    (hΩ : Ω.Nonempty) (hr : 0 < r)
    (h : ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ c ∈ Ω, ∀ d ∈ Ω,
      ‖H a‖ / r + ‖fderiv ℝ H b‖ + r * ‖fderiv ℝ H c‖ ^ 2 +
        r * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) d) ≤ η) :
    BddAbove (range fun x : Ω ↦ ‖H x‖) ∧
    BddAbove (range fun x : Ω ↦ ‖fderiv ℝ H x‖) ∧
    BddAbove (range fun x : Ω ↦ ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) x)) ∧
      (⨆ x : Ω, ‖H x‖) / r + (⨆ x : Ω, ‖fderiv ℝ H x‖) +
        r * (⨆ x : Ω, ‖fderiv ℝ H x‖) ^ 2 +
        r * (⨆ x : Ω, ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) x)) ≤ η := by
  let : Nonempty Ω := hΩ.to_subtype
  obtain ⟨hA, hB, _, hD, hs⟩ := scaledFourPoint_bddAbove_and_ciSup_le
    (A := fun x : Ω ↦ ‖H x‖) (B := fun x : Ω ↦ ‖fderiv ℝ H x‖)
    (C := fun x : Ω ↦ ‖fderiv ℝ H x‖)
    (D := fun x : Ω ↦ ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) x))
    (η := η) hr (fun a b c d ↦ h a a.property b b.property c c.property d d.property)
  exact ⟨hA, hB, hD, hs⟩

/-- Supremum form of the graph estimate from independent pointwise evaluations. -/
public theorem graph_ciSup_le_of_fourPoint_le
    (hΩ : Ω.Nonempty) (hr : 0 < r)
    (h : ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ c ∈ Ω, ∀ d ∈ Ω,
      ‖H a‖ / r + ‖fderiv ℝ H b‖ + r * ‖fderiv ℝ H c‖ ^ 2 +
        r * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) d) ≤ η) :
    (⨆ x : Ω, ‖H x‖) / r + (⨆ x : Ω, ‖fderiv ℝ H x‖) +
      r * (⨆ x : Ω, ‖fderiv ℝ H x‖) ^ 2 +
      r * (⨆ x : Ω, ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) x)) ≤ η :=
  (graph_bddAbove_and_ciSup_le_of_fourPoint_le hΩ hr h).2.2.2

end LeanGeometry.Ilmanen1995

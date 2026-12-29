module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth functions transforming by a cyclic character

For a free smooth action of a finite cyclic group on a compact manifold,
each character admits a finite family of equivariant complex functions
whose squared norms sum to one. Project a smooth cutoff separating one
point of an orbit from the others, take a finite subcover by the nonzero
loci, then normalize by a positive invariant function.
-/

public section
namespace LeanGeometry

open Set
open scoped Manifold ContDiff

variable {N : Type*} [TopologicalSpace N] {D : N ≃ₜ N} {χ : ℂ}

/-- A cyclic shift permutes the summands, with one common character factor. -/
private theorem cyclic_sum_apply (hχ : χ ^ orderOf D = 1) (hχ₀ : χ ≠ 0)
    (b : N → ℝ) (x : N) :
    (∑ j ∈ Finset.range (orderOf D), b ((D ^ j) (D x)) • (χ⁻¹ ^ j)) =
      χ * ∑ j ∈ Finset.range (orderOf D), b ((D ^ j) x) • (χ⁻¹ ^ j) := by
  let a := fun j : ℕ ↦ b ((D ^ j) x) • (χ⁻¹ ^ j)
  have ha : a (orderOf D) = a 0 := by
    simp only [a, pow_orderOf_eq_one, inv_pow, hχ, inv_one, pow_zero]
  have shift : (∑ j ∈ Finset.range (orderOf D), a (j + 1)) =
      ∑ j ∈ Finset.range (orderOf D), a j := by
    apply add_right_cancel (b := a 0)
    rw [← Finset.sum_range_succ', Finset.sum_range_succ, ha]
  change _ = χ * ∑ j ∈ Finset.range (orderOf D), a j
  rw [← shift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [a]
  rw [pow_succ D, Homeomorph.mul_apply, pow_succ' χ⁻¹, mul_smul_comm,
    mul_inv_cancel_left₀ hχ₀]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H N]

private theorem cyclic_contMDiff_pow (hD : ContMDiff I I ∞ D) (j : ℕ) :
    ContMDiff I I ∞ (D ^ j : N ≃ₜ N) := by
  induction j with
  | zero =>
    rw [pow_zero]
    exact contMDiff_id
  | succ j ih =>
    rw [pow_succ']
    exact hD.comp ih

private theorem exists_character_at [FiniteDimensional ℝ E] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] (hD : ContMDiff I I ∞ D) (hp : 0 < orderOf D)
    (hfree : ∀ j : ℕ, ¬ orderOf D ∣ j → ∀ y, (D ^ j) y ≠ y)
    (hχ : χ ^ orderOf D = 1) (x : N) :
    ∃ g : N → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ g ∧ (∀ y, g (D y) = χ * g y) ∧ g x = 1 := by
  let s := (fun j : ℕ ↦ (D ^ j) x) '' Ioo 0 (orderOf D)
  have hs : IsClosed s := ((finite_Ioo _ _).image _).isClosed
  have hd : Disjoint s {x} := by
    apply disjoint_singleton_right.mpr
    rintro ⟨j, hj, he⟩
    exact hfree j (Nat.not_dvd_of_pos_of_lt hj.1 hj.2) x he
  obtain ⟨b, hb₀, hb₁, -⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed I hs isClosed_singleton hd (n := ⊤)
  let g := fun y ↦ ∑ j ∈ Finset.range (orderOf D), b ((D ^ j) y) • (χ⁻¹ ^ j)
  have hχ₀ : χ ≠ 0 := norm_ne_zero_iff.mp (by
    rw [Complex.norm_eq_one_of_pow_eq_one hχ hp.ne']
    exact one_ne_zero)
  refine ⟨g, ?_, cyclic_sum_apply hχ hχ₀ b, ?_⟩
  · refine ContMDiff.sum (f := fun j y ↦ b ((D ^ j) y) • (χ⁻¹ ^ j)) (fun j _ ↦ ?_)
    exact (b.contMDiff.comp (cyclic_contMDiff_pow hD j)).smul
      (contMDiff_const (I' := 𝓘(ℝ, ℂ)))
  · dsimp only [g]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp)]
    · have hx : b x = 1 := hb₁ (mem_singleton x)
      rw [pow_zero, Homeomorph.one_apply, hx, one_smul, pow_zero]
    · intro j hj hj₀
      have hz : b ((D ^ j) x) = 0 :=
        hb₀ ⟨j, ⟨Nat.pos_of_ne_zero hj₀, Finset.mem_range.mp hj⟩, rfl⟩
      rw [hz, zero_smul]

private theorem normalize_character {k : ℕ} (g : Fin k → N → ℂ)
    (hg : ∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (g i))
    (he : ∀ i x, g i (D x) = χ * g i x) (hχ : ‖χ‖ = 1)
    (hne : ∀ x, ∃ i, g i x ≠ 0) :
    ∃ h : Fin k → N → ℂ, (∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (h i)) ∧
      (∀ i x, h i (D x) = χ * h i x) ∧ ∀ x, ∑ i, ‖h i x‖ ^ 2 = 1 := by
  let a := fun x ↦ ∑ i, ‖g i x‖ ^ 2
  have ha (x) : 0 < a x := by
    obtain ⟨i, hi⟩ := hne x
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)⟩
  have hD (x) : a (D x) = a x := by
    simp only [a, he, norm_mul, hχ, one_mul]
  have hs : ContMDiff I 𝓘(ℝ) ∞ a := by
    refine ContMDiff.sum (f := fun i x ↦ ‖g i x‖ ^ 2) fun i _ ↦ ?_
    exact (contDiff_norm_sq ℝ).contMDiff.comp (hg i)
  have hr : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.sqrt (a x)) :=
    fun x ↦ (Real.contDiffAt_sqrt (ha x).ne').contMDiffAt.comp x (hs x)
  refine ⟨fun i x ↦ (Real.sqrt (a x))⁻¹ • g i x, fun i ↦ ?_, fun i x ↦ ?_, fun x ↦ ?_⟩
  · exact (hr.inv₀ fun x ↦ (Real.sqrt_pos.mpr (ha x)).ne').smul (hg i)
  · simp only [hD, he, mul_smul_comm]
  · simp only [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      inv_pow, Real.sq_sqrt (ha x).le, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (ha x).ne'

/-- A finite family of smooth complex functions of prescribed cyclic
character, normalized to have pointwise sum of squared norms one.
The action may have any positive finite order. -/
theorem exists_normalized_smooth_cyclic_character [FiniteDimensional ℝ E]
    [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
    (hD : ContMDiff I I ∞ D) (hp : 0 < orderOf D)
    (hfree : ∀ j : ℕ, ¬ orderOf D ∣ j → ∀ y, (D ^ j) y ≠ y) (hχ : χ ^ orderOf D = 1) :
    ∃ k : ℕ, 0 < k ∧ ∃ h : Fin k → N → ℂ, (∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (h i)) ∧
      (∀ i x, h i (D x) = χ * h i x) ∧ ∀ x, ∑ i, ‖h i x‖ ^ 2 = 1 := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨1, Nat.one_pos, fun _ _ ↦ 0, fun _ ↦ contMDiff_const,
      fun _ x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  obtain ⟨x₀⟩ := hN
  choose g hg he hg₁ using exists_character_at hD hp hfree hχ
  let U := fun x ↦ {y | g x y ≠ 0}
  have ho (x) : IsOpen (U x) := isOpen_ne_fun (hg x).continuous continuous_const
  have hc : univ ⊆ ⋃ x, U x :=
    fun x _ ↦ mem_iUnion.mpr ⟨x, (hg₁ x).trans_ne one_ne_zero⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  obtain ⟨z, hz, -⟩ := mem_iUnion₂.mp (hs (mem_univ x₀))
  refine ⟨s.card, Finset.card_pos.mpr ⟨z, hz⟩, ?_⟩
  refine normalize_character (fun i ↦ g (s.equivFin.symm i).val) (fun i ↦ hg _)
    (fun i ↦ he _) (Complex.norm_eq_one_of_pow_eq_one hχ hp.ne') ?_
  intro x
  obtain ⟨y, hy, h⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  refine ⟨s.equivFin ⟨y, hy⟩, ?_⟩
  rw [Equiv.symm_apply_apply]
  exact h

end LeanGeometry

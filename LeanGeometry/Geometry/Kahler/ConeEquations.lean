module

public import LeanGeometry.Geometry.Kahler.ConeContraction
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Fintype.Sigma

/-! # Homogeneous polynomial equations for an invariant subset

The real weights of the coordinates need not be integral or distinct.
Group monomials in each defining equation by their actual weight. On
an orbit in the common zero set the resulting sum of characters is
identically zero. Dedekind independence then forces every homogeneous
part to vanish there.
-/

public section
namespace Flow

open MvPolynomial

private theorem separate_exponents (s : Finset ℝ) (a : ℝ → ℂ)
    (h : ∀ t : ℝ, ∑ b ∈ s, (Real.exp (b * t) : ℂ) * a b = 0) :
    ∀ b ∈ s, a b = 0 := by
  let χ (b : ℝ) : Multiplicative ℝ →* ℂ := {
    toFun := fun t ↦ (Real.exp (b * t.toAdd) : ℂ)
    map_one' := by simp
    map_mul' := fun t u ↦ by
      change (Real.exp (b * (t.toAdd + u.toAdd)) : ℂ) = _
      rw [mul_add, Real.exp_add, Complex.ofReal_mul] }
  have hi : Function.Injective χ := by
    intro b c hbc
    have he := DFunLike.congr_fun hbc (Multiplicative.ofAdd (1 : ℝ))
    change (Real.exp (b * 1) : ℂ) = (Real.exp (c * 1) : ℂ) at he
    rw [mul_one, mul_one] at he
    exact Real.exp_injective (Complex.ofReal_injective he)
  have hl := (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp χ hi
  apply linearIndependent_iff'.mp hl s a
  funext t
  simpa [χ, Finset.sum_apply, mul_comm] using h t.toAdd

variable {d : ℕ}
local notation "P" => MvPolynomial (Fin d) ℂ

private noncomputable def weight (β : Fin d → ℝ) (u : Fin d →₀ ℕ) : ℝ :=
  u.sum fun k m ↦ (m : ℝ) * β k

private noncomputable def piece (β : Fin d → ℝ) (p : P) (b : ℝ) : P :=
  ∑ u ∈ p.support with weight β u = b, monomial u (p.coeff u)

private theorem sum_piece (β : Fin d → ℝ) (p : P) :
    ∑ b ∈ p.support.image (weight β), piece β p b = p := by
  unfold piece
  rw [Finset.sum_fiberwise_of_maps_to (fun _ ↦ Finset.mem_image_of_mem (weight β)),
    support_sum_monomial_coeff]

private theorem eval_piece (β : Fin d → ℝ) (p : P) (b t : ℝ)
    {x z : Fin d → ℂ} (h : ∀ k, z k = (Real.exp (β k * t) : ℂ) * x k) :
    eval z (piece β p b) = (Real.exp (b * t) : ℂ) * eval x (piece β p b) := by
  unfold piece
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [← (Finset.mem_filter.mp hu).2, eval_monomial, eval_monomial]
  simp only [h, weight, Finsupp.sum, Finsupp.prod, Finset.sum_mul, Real.exp_sum,
    mul_pow, Finset.prod_mul_distrib, Complex.ofReal_prod, ← Complex.ofReal_pow,
    ← Real.exp_nat_mul, mul_assoc]
  exact mul_left_comm _ _ _

/-- Replace polynomial non-simultaneous vanishing by a finite family of
homogeneous non-simultaneous vanishing conditions on the same locus.
Only invariance of the locus is required of the original equations. -/
theorem exists_homogeneous_equations {Y : Type*} [TopologicalSpace Y] (Ψ : Flow ℝ Y)
    {q : Y → Fin d → ℂ} {β : Fin d → ℝ}
    (hscale : ∀ y t k, q (Ψ t y) k = (Real.exp (β k * t) : ℂ) * q y k)
    {R : Set Y} (hR : IsInvariant Ψ R)
    {ι : Type*} [Fintype ι] (h : ι → P)
    (heq : ∀ y, y ∈ R ↔ ∃ i, eval (q y) (h i) ≠ 0) :
    ∃ (N : ℕ) (H : Fin N → P) (α : Fin N → ℝ),
      (∀ y, y ∈ R ↔ ∃ i, eval (q y) (H i) ≠ 0) ∧
      ∀ y t i, eval (q (Ψ t y)) (H i) = (Real.exp (α i * t) : ℂ) * eval (q y) (H i) := by
  let S (i : ι) := (h i).support.image (weight β)
  let I := Σ i, ↥(S i)
  let H (p : I) := piece β (h p.1) p.2.val
  let α (p : I) := p.2.val
  have hs (y : Y) (t : ℝ) (i : ι) :
      ∑ b ∈ S i, (Real.exp (b * t) : ℂ) * eval (q y) (piece β (h i) b) =
        eval (q (Ψ t y)) (h i) := by
    simp_rw [← eval_piece β (h i) _ t (hscale y t), ← map_sum]
    exact congrArg (eval (q (Ψ t y))) (sum_piece β (h i))
  have hr (y : Y) : y ∈ R ↔ ∃ p : I, eval (q y) (H p) ≠ 0 := by
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := (heq y).mp hy
      by_contra! hall
      apply hi
      rw [← sum_piece β (h i), map_sum]
      exact Finset.sum_eq_zero fun b hb ↦ hall ⟨i, b, hb⟩
    · rintro ⟨⟨i, b, hb⟩, hp⟩
      by_contra hn
      apply hp
      refine separate_exponents (S i) (fun c ↦ eval (q y) (piece β (h i) c)) ?_ b hb
      intro t
      rw [hs y t i]
      by_contra he
      have hh : Ψ (-t) (Ψ t y) ∈ R := hR (-t) ((heq _).mpr ⟨i, he⟩)
      rw [← Ψ.map_add, neg_add_cancel, Ψ.map_zero_apply] at hh
      exact hn hh
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, H ∘ e, α ∘ e, ?_, fun y t i ↦ eval_piece β _ _ t (hscale y t)⟩
  intro y
  rw [hr]
  exact e.surjective.exists (p := fun p ↦ eval (q y) (H p) ≠ 0)

end Flow

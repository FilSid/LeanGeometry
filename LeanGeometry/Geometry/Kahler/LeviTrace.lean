module

public import LeanGeometry.Geometry.Kahler.PositiveForms
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # A finite directional formula for the complex trace

Use fixed directions independent of the point. The coefficients
are real and smooth whenever the inverse metric is smooth. Thus each
weak directional Hessian may be tested separately, without taking a
derivative in a varying direction.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex
open scoped ContDiff

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "Idx" => (Fin n × Fin n × Fin 4)

private theorem polarize_sub {A : M} (hA : A.IsHermitian) (u v : V) :
    (star (u + v) ⬝ᵥ (A *ᵥ (u + v))).re - (star (u - v) ⬝ᵥ (A *ᵥ (u - v))).re =
      4 * (star u ⬝ᵥ (A *ᵥ v)).re := by
  rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    ← star_hermitian_pairing hA u v, Complex.star_def]
  simp only [add_re,sub_re,conj_re]
  ring

private noncomputable def dir (k : Idx) : V :=
  let u : V := Pi.single k.2.1 1
  let v : V := Pi.single k.1 1
  ![u + v, u - v, u + I • v, u - I • v] k.2.2

private noncomputable def weight (A : M) (k : Idx) : ℝ :=
  let a := A k.1 k.2.1
  ![a.re / 4, -(a.re / 4), a.im / 4, -(a.im / 4)] k.2.2

private theorem entry (A B : M) (hb : B.IsHermitian) (i j : Fin n) :
    (∑ l : Fin 4, weight A (i,j,l) *
      (star (dir (i,j,l)) ⬝ᵥ (B *ᵥ dir (i,j,l))).re) = (A i j * B j i).re := by
  let u : V := Pi.single j 1
  let v : V := Pi.single i 1
  have he : star u ⬝ᵥ (B *ᵥ v) = B j i := by
    simp [u,v,Pi.star_single]
  have hr := polarize_sub hb u v
  have hi := polarize_sub hb u (I • v)
  rw [he] at hr
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_re, he] at hi
  rw [Fin.sum_univ_four, Complex.mul_re]
  change (A i j).re / 4 * (star (u + v) ⬝ᵥ (B *ᵥ (u + v))).re +
    -((A i j).re / 4) * (star (u - v) ⬝ᵥ (B *ᵥ (u - v))).re +
    (A i j).im / 4 * (star (u + I • v) ⬝ᵥ (B *ᵥ (u + I • v))).re +
    -((A i j).im / 4) * (star (u - I • v) ⬝ᵥ (B *ᵥ (u - I • v))).re = _
  linear_combination (A i j).re / 4 * hr + (A i j).im / 4 * hi

/-- For any smooth matrix field, contraction with every Hermitian
matrix is a sum of evaluations in a common finite list of directions.
The directions are fixed before the matrix field is chosen. -/
theorem exists_trace_directions {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ∃ v : Idx → V, ∀ (A : E → M) (U : Set E),
      (∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) U) →
      ∃ c : Idx → E → ℝ, (∀ k, ContDiffOn ℝ ∞ (c k) U) ∧
        ∀ x (B : M), B.IsHermitian →
          (∑ k, c k x * (star (v k) ⬝ᵥ (B *ᵥ v k)).re) = (A x * B).trace.re := by
  refine ⟨dir,fun A U hA ↦ ⟨fun k x ↦ weight (A x) k,?_,?_⟩⟩
  · rintro ⟨i,j,l⟩
    have hr := (Complex.reCLM.contDiff.comp_contDiffOn (hA i j)).div_const (4 : ℝ)
    have hi := (Complex.imCLM.contDiff.comp_contDiffOn (hA i j)).div_const (4 : ℝ)
    fin_cases l
    · exact hr
    · exact hr.neg
    · exact hi
    · exact hi.neg
  intro x B hb
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, entry _ _ hb, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Complex.re_sum]

end LeanGeometry.Kahler

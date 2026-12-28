module

public import LeanGeometry.Geometry.Kahler.MixedDet
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-! # Spanning ambient tests by squared linear forms

Polarization of the Hermitian rank-one matrices gives every ordered
outer product over the complex numbers. Applying the argument separately
in each slot works for any finite family, including the empty one.
-/

public section
namespace LeanGeometry.Kahler

open Matrix Complex Set Submodule

variable {d : ℕ}
local notation "V" => (Fin d → ℂ)
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- Each complex matrix belongs to the complex span of the matrices
of squared linear forms. -/
theorem mem_span_vecMulVec_star_self (A : Mat) :
    A ∈ span ℂ (range (fun a : V ↦ vecMulVec (star a) a)) := by
  let R := fun a : V ↦ vecMulVec (star a) a
  let S := span ℂ (range R)
  have hm (v : V) : R v ∈ S := subset_span (mem_range_self v)
  have h (a b : V) : vecMulVec (star a) b ∈ S := by
    have he : vecMulVec (star a) b =
        (4 : ℂ)⁻¹ • (R (a + b) - R (a - b) - I • (R (a + I • b) - R (a - I • b))) := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [R, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, Pi.star_apply,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def, map_add,
        map_sub, map_mul, conj_I]
      ring_nf
      rw [I_sq]
      ring
    rw [he]
    exact S.smul_mem _ (S.sub_mem (S.sub_mem (hm _) (hm _)) (S.smul_mem _ (S.sub_mem (hm _) (hm _))))
  have he : A = ∑ i, vecMulVec (star (Pi.single i (1 : ℂ))) (A i) := by
    ext i j
    simp [Matrix.sum_apply, vecMulVec_apply, Pi.star_single, Pi.single_apply]
  rw [he]
  exact S.sum_mem fun i _ ↦ h _ _

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N]

/-- Any multilinear construction on matrices, including the wedge of
ambient forms multiplied by a fixed scalar test, is spanned by its
values on tuples of Hermitian rank-one matrices. -/
theorem multilinear_mem_span_rank_one (T : (ι → Mat) →ₘₗ[ℂ] M) (A : ι → Mat) :
    T A ∈ span ℂ (range (fun u : ι → V ↦ T (fun i ↦ vecMulVec (star (u i)) (u i)))) := by
  classical
  let R := fun a : V ↦ vecMulVec (star a) a
  let S := span ℂ (range (fun u : ι → V ↦ T (fun i ↦ R (u i))))
  have h (s : Finset ι) : ∀ B : ι → Mat, (∀ i, i ∉ s → B i ∈ range R) → T B ∈ S := by
    induction s using Finset.induction_on with
    | empty =>
      intro B hB
      choose u hu using fun i ↦ hB i (Finset.notMem_empty _)
      exact subset_span ⟨u, congrArg T (funext hu)⟩
    | @insert i s hi ih =>
      intro B hB
      have hs : span ℂ (range R) ≤ S.comap (T.toLinearMap B i) := by
        refine span_le.mpr ?_
        rintro _ ⟨a, rfl⟩
        change T (Function.update B i (R a)) ∈ S
        apply ih
        intro j hj
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
          exact mem_range_self _
        · rw [Function.update_of_ne hji]
          exact hB j (by simp [hji, hj])
      have ht := hs (mem_span_vecMulVec_star_self (B i))
      change T (Function.update B i (B i)) ∈ S at ht
      rwa [Function.update_eq_self] at ht
  exact h Finset.univ A (by simp)

/-- Equality of two complex linear functionals on the rank-one tests
implies equality on every test produced by the same multilinear map. -/
theorem linearMap_eq_of_rank_one (T : (ι → Mat) →ₘₗ[ℂ] M) (L R : M →ₗ[ℂ] N)
    (h : ∀ u : ι → V, L (T (fun i ↦ vecMulVec (star (u i)) (u i))) =
      R (T (fun i ↦ vecMulVec (star (u i)) (u i)))) (A : ι → Mat) :
    L (T A) = R (T A) := by
  refine LinearMap.eqOn_span ?_ (multilinear_mem_span_rank_one T A)
  rintro _ ⟨u, rfl⟩
  exact h u

end LeanGeometry.Kahler

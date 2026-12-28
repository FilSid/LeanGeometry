module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Varying several slots of a multilinear integral

The input space can be a module of smooth forms without a chosen
topology. A finite expansion in a scalar parameter gives the usual
sum over the differentiated slots without differentiating under an
integral sign.
-/

public section
namespace LeanGeometry.Kahler

open Function
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E]

omit [Fintype ι] in
/-- A scalar in a chosen set of slots contributes a power equal to the
number of those slots. -/
theorem multilinear_piecewise_smul {𝕜 : Type*} [Field 𝕜] [Module 𝕜 E]
    (T : (ι → E) →ₘₗ[𝕜] 𝕜) (S : Finset ι) (t : 𝕜) (A B : ι → E) :
    T (S.piecewise (t • B) A) = t ^ S.card * T (S.piecewise B A) := by
  have he : S.piecewise (t • B) A =
      S.piecewise (fun i ↦ t • S.piecewise B A i) (S.piecewise B A) := by
    funext i
    by_cases hi : i ∈ S <;> simp [Finset.piecewise,hi]
  rw [he,T.map_piecewise_smul (fun _ ↦ t) (S.piecewise B A) S]
  simp

/-- Differentiation of a scalar-valued multilinear map along an affine
line in the space of its inputs, with no norm assumption on that space. -/
theorem hasDerivAt_multilinear_line [Module ℝ E] (T : (ι → E) →ₘₗ[ℝ] ℝ)
    (A B : ι → E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ T (A + s • B))
      (∑ i, T (update (A + t • B) i (B i))) t := by
  let C := A + t • B
  let R := Finset.univ.filter fun S : Finset ι ↦ 2 ≤ S.card
  have he (s : ℝ) : T (A + s • B) = T C + (s - t) * T.linearDeriv C B +
      ∑ S ∈ R, (s - t) ^ S.card * T (S.piecewise B C) := by
    rw [show A + s • B = C + (s - t) • B by
      rw [sub_smul,show C = A + t • B from rfl,add_assoc,add_sub_cancel]]
    rw [T.map_add_eq_map_add_linearDeriv_add]
    simp only [R,map_smul,smul_eq_mul,multilinear_piecewise_smul]
  have hs : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id' t).sub_const _
  have hz : HasDerivAt (fun s : ℝ ↦ ∑ S ∈ R, (s - t) ^ S.card * T (S.piecewise B C)) 0 t := by
    have h (S : Finset ι) (hS : S ∈ R) :
        HasDerivAt (fun s : ℝ ↦ (s - t) ^ S.card * T (S.piecewise B C)) 0 t := by
      have hc := (Finset.mem_filter.mp hS).2
      have hn : S.card - 1 ≠ 0 := by omega
      simpa only [Pi.pow_apply,sub_self, zero_pow hn, mul_zero,zero_mul] using
        (hs.pow S.card).mul_const (T (S.piecewise B C))
    simpa only [Finset.sum_const_zero] using HasDerivAt.fun_sum h
  rw [funext he, ← MultilinearMap.linearDeriv_apply]
  simpa only [one_mul,add_zero] using ((hs.mul_const (T.linearDeriv C B)).const_add (T C)).fun_add hz

end LeanGeometry.Kahler

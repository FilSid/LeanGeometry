module

public import LeanGeometry.Analysis.PDE.HolderDet
public import LeanGeometry.Analysis.PDE.HolderDescent
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The joint linearization in KAWA (3.8)–(3.10)

The domain is a normed variation space. One needs bounded linear time,
initial and complex Hessian data on it. The matrices are given on the
disjoint union of coordinate cylinders. Congruence on overlaps suffices:
the scalar logarithm and the derivative descend to the base cylinder.
No global trivialization of the tangent bundle is required.
-/

public section
namespace KAWA
open Filter Matrix LeanGeometry
open scoped Topology ComplexOrder Matrix.Norms.Elementwise

variable {P Q X : Type*} {a b : Q → P} {d : Q → ℝ} {π : P → X} {n : ℕ}
  {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "G" => (holderGraph a b d)
local notation "H" => (holderGraph (π ∘ a) (π ∘ b) d)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem ratio_congr {A B C D J : M} (h : 0 < A.det.re)
    (hA : A = Jᴴ * C * J) (hB : B = Jᴴ * D * J) :
    (A+B).det.re / A.det.re = (C+D).det.re / C.det.re := by
  have he (F : M) : (Jᴴ * F * J).det.re = Complex.normSq J.det * F.det.re := by
    rw [det_mul,det_mul,det_conjTranspose,Complex.star_def,mul_right_comm,
      ← Complex.normSq_eq_conj_mul_self,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  rw [hA, he] at h
  have hn : Complex.normSq J.det ≠ 0 := left_ne_zero_of_mul h.ne'
  rw [hA,hB,← Matrix.add_mul,← Matrix.mul_add,he,he,mul_div_mul_left _ _ hn]

/-- Increments of the joint residual and initial trace, centered at a trial
potential with zero trace and forcing R. The first component is
R + ∂ₜw − log(det(A + B w)/det A), where B is the matrix variation.
The derivative is ∂ₜw − tr(A⁻¹ B w) paired with the initial trace. -/
theorem exists_strict_parabolic_residual (hπ : Function.Surjective π)
    (A : P → M) (B : P → E →L[ℝ] M) (hA : ∀ p, (A p).PosDef)
    {c : ℝ} (hc : 0 < c) (hd : ∀ p, c ≤ (A p).det.re)
    (ha : ∀ i j, ∃ u v : G, ∀ p, u.val.1 p = (A p i j).re ∧ v.val.1 p = (A p i j).im)
    (hb : ∀ i j, ∃ L S : E →L[ℝ] G, ∀ w p,
      (L w).val.1 p = (B p w i j).re ∧ (S w).val.1 p = (B p w i j).im)
    (htr : ∀ p q, π p = π q → ∃ J : M, A p = Jᴴ * A q * J ∧
      ∀ w, B p w = Jᴴ * B q w * J)
    (R : H) (T : E →L[ℝ] H) (I : E →L[ℝ] Z) :
    ∃ (F : E → H × Z) (D : E →L[ℝ] H × Z),
      F 0 = (R,0) ∧ HasStrictFDerivAt F D 0 ∧
      (∀ w, (D w).2 = I w ∧ ∀ p, (D w).1.val.1 (π p) =
        (T w).val.1 (π p) - ((A p)⁻¹ * B p w).trace.re) ∧
      ∀ᶠ w in 𝓝 0, (F w).2 = I w ∧ ∀ p, 0 < (A p + B p w).det.re ∧
        (F w).1.val.1 (π p) = R.val.1 (π p) +
          ((T w).val.1 (π p) - Real.log ((A p + B p w).det.re / (A p).det.re)) := by
  obtain ⟨f,L,hf,hL,he⟩ := holderGraph.exists_strict_log_det_ratio A B hc hd
    (fun p ↦ (Complex.pos_iff.mp (hA p).det_pos).2.symm) ha hb
  have hov : ∀ᶠ w in 𝓝 0, ∀ p q, π p = π q → (f w).val.1 p = (f w).val.1 q := by
    filter_upwards [he] with w hw
    intro p q hpq
    obtain ⟨J,hJ,hJ'⟩ := htr p q hpq
    rw [(hw p).2,(hw q).2,ratio_congr (hc.trans_le (hd p)) hJ (hJ' w)]
  obtain ⟨g,S,hg,hS,hg'⟩ := holderGraph.exists_strict_descent hπ hf hov
  have hz : g 0 = 0 := by
    apply holderGraph.ext
    intro x
    obtain ⟨p,rfl⟩ := hπ x
    rw [hg'.self_of_nhds p,(he.self_of_nhds p).2,map_zero,add_zero,
      div_self (hc.trans_le (hd p)).ne', Real.log_one]
    rfl
  refine ⟨_,_,?_,((T.hasStrictFDerivAt.sub hg).const_add R).prodMk I.hasStrictFDerivAt,?_,?_⟩
  · simp only [Pi.sub_apply,map_zero,hz,sub_zero,add_zero]
  · intro w
    refine ⟨rfl, fun p ↦ ?_⟩
    exact congrArg ((T w).val.1 (π p) - ·) ((hS w p).trans (hL w p))
  filter_upwards [he,hg'] with w hw hv
  refine ⟨rfl,fun p ↦ ⟨(hw p).1,?_⟩⟩
  exact congrArg (fun y ↦ R.val.1 (π p) + ((T w).val.1 (π p) - y))
    ((hv p).trans (hw p).2)

end KAWA

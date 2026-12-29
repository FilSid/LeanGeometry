module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for positive definite matrices on compact sets

The quadratic forms of a continuous family of positive definite complex
matrices are uniformly comparable with the squared Euclidean norm on a
compact set. The Kronecker product version controls all entries of a
matrix-valued input in the quadratic form with two metric factors.
-/

public section

namespace LeanGeometry

open Matrix Metric Set
open scoped ComplexOrder Kronecker

variable {X ι κ : Type*} [TopologicalSpace X] [Fintype ι] [Fintype κ]

/-- The quadratic forms of a continuous positive definite matrix field on a compact
set are uniformly bounded above and below by positive multiples of the squared
Euclidean norm. -/
theorem _root_.IsCompact.exists_pos_bounds_re_dotProduct_mulVec
    {K : Set X} (hK : IsCompact K) {A : X → Matrix ι ι ℂ}
    (hA : ContinuousOn A K) (hpos : ∀ x ∈ K, (A x).PosDef) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x ∈ K, ∀ v : ι → ℂ,
      c * (∑ i, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ A x *ᵥ v).re ∧
        (star v ⬝ᵥ A x *ᵥ v).re ≤ C * (∑ i, ‖v i‖ ^ 2) := by
  let E := EuclideanSpace ℂ ι
  let S := K ×ˢ Metric.sphere (0 : E) 1
  let Q (x : X) (v : E) : ℝ :=
    (star (WithLp.ofLp v) ⬝ᵥ A x *ᵥ WithLp.ofLp v).re
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hQ : ContinuousOn (fun p : X × E ↦ Q p.1 p.2) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmatOn : ContinuousOn (fun p : X × E ↦ A p.1) S :=
      hA.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hmat : Continuous (fun p : S ↦ A p.1.1) := hmatOn.domRestrict
    have hvec : Continuous (fun p : S ↦ WithLp.ofLp p.1.2) :=
      (PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp continuous_subtype_val)
    exact Complex.continuous_re.comp (hvec.star.dotProduct (hmat.matrix_mulVec hvec))
  have hQpos (p : X × E) (hp : p ∈ S) : 0 < Q p.1 p.2 := by
    have hn : p.2 ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩
    exact (hpos p.1 hp.1).re_dotProduct_pos (by simpa only [ne_eq, WithLp.ofLp_eq_zero] using hn)
  obtain ⟨c, hc, hcQ⟩ := hS.exists_forall_le' hQ hQpos
  obtain ⟨C, hCQ⟩ := hS.exists_bound_of_continuousOn hQ
  refine ⟨c, hc, max C 1, zero_lt_one.trans_le (le_max_right _ _), fun x hx v ↦ ?_⟩
  have hscale (r : ℝ) (w : E) : Q x (r • w) = r ^ 2 * Q x w := by
    have he : WithLp.ofLp (r • w) = r • WithLp.ofLp w := rfl
    simp only [Q, he, star_smul, star_trivial, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  let w : E := WithLp.toLp 2 v
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr fun h ↦ hv (congrArg WithLp.ofLp h)
  have hw_sq : ‖w‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 _ w
  have hu : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, hwn.ne']
  have hpair : (x, ‖w‖⁻¹ • w) ∈ S := ⟨hx, hu⟩
  have hlo : c ≤ Q x (‖w‖⁻¹ • w) := hcQ _ hpair
  have hup : Q x (‖w‖⁻¹ • w) ≤ max C 1 :=
    (le_abs_self _).trans ((hCQ _ hpair).trans (le_max_left _ _))
  rw [hscale, inv_pow, le_inv_mul_iff₀ (sq_pos_of_pos hwn)] at hlo
  rw [hscale, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hwn)] at hup
  simpa only [Q, hw_sq, w, WithLp.ofLp_toLp, mul_comm _ c,
    mul_comm _ (max C 1)] using And.intro hlo hup

/-- Flattening the two coordinate indices gives the quadratic form of the Kronecker
product, with conjugation on the first input vector. -/
theorem star_dotProduct_kronecker_mulVec (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (D : ι → κ → ℂ) :
    let v : ι × κ → ℂ := fun p ↦ D p.1 p.2
    star v ⬝ᵥ (A ⊗ₖ B) *ᵥ v = ∑ i, ∑ j, A i j * (star (D i) ⬝ᵥ B *ᵥ D j) := by
  classical
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Uniform two-sided quadratic bounds for two continuous positive definite metric
factors over a common compact set. -/
theorem _root_.IsCompact.exists_pos_bounds_kronecker
    {K : Set X} (hK : IsCompact K) {A : X → Matrix ι ι ℂ} {B : X → Matrix κ κ ℂ}
    (hA : ContinuousOn A K) (hB : ContinuousOn B K)
    (hApos : ∀ x ∈ K, (A x).PosDef) (hBpos : ∀ x ∈ K, (B x).PosDef) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x ∈ K, ∀ D : ι → κ → ℂ,
      let q := (∑ i, ∑ j, A x i j * (star (D i) ⬝ᵥ B x *ᵥ D j)).re
      c * (∑ i, ∑ k, ‖D i k‖ ^ 2) ≤ q ∧ q ≤ C * (∑ i, ∑ k, ‖D i k‖ ^ 2) := by
  have hAB : ContinuousOn (fun x ↦ A x ⊗ₖ B x) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_matrix fun i j ↦
      (hA.domRestrict.matrix_elem i.1 j.1).mul (hB.domRestrict.matrix_elem i.2 j.2)
  obtain ⟨c, hc, C, hC, hbound⟩ := hK.exists_pos_bounds_re_dotProduct_mulVec
    hAB (fun x hx ↦ (hApos x hx).kronecker (hBpos x hx))
  refine ⟨c, hc, C, hC, fun x hx D ↦ ?_⟩
  simpa only [Fintype.sum_prod_type, star_dotProduct_kronecker_mulVec] using
    hbound x hx (fun p : ι × κ ↦ D p.1 p.2)

end LeanGeometry

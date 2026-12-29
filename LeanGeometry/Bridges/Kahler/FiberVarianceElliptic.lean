module

public import LeanGeometry.Bridges.Kahler.FiberVarianceAdjoint
public import LeanGeometry.Bridges.Kahler.FiberVarianceRepresentative
import TauCeti.Analysis.Distribution.WaveFrontSet.EllipticRegularity
import Mathlib.Tactic.Abel

/-! # Regularity of a weak adjoint equation with complex drift

The second-order part is a sum of real directional squares. The
coefficient of each first-order derivative may be complex, represented
as a finite sum of constant complex factors times smooth real weights.
Differentiating the coefficients preserves the real principal symbol.
-/

public section
namespace LeanGeometry.Kahler

open Distribution TopologicalSpace LineDeriv Finset Set MeasureTheory
open scoped Distributions ContDiff RealInnerProductSpace

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U : Opens (EuclideanSpace ℂ (Fin n))}
local notation "Idx" => (ι ⊕ ι ⊕ ι ⊕ κ ⊕ κ)

/-- The adjoint of a sum of weighted directional squares with a
lower-order complex drift has smooth null distributions on its
ellipticity locus. -/
theorem singularSupport_eq_empty_of_adjoint_tests (T : 𝓓'(U, ℂ))
    (v : ι → E) (a : ι → E → ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (w : κ → E) (b : κ → E → ℝ) (hb : ∀ j, ContDiff ℝ ∞ (b j))
    (d : κ → ℂ)
    (hp : ∀ x ∈ U, ∀ ξ : E, ξ ≠ 0 → 0 < ∑ i, a i x * ⟪v i, ξ⟫ ^ 2)
    (ht : ∀ η : 𝓓(U, ℝ), (∑ i, T (TestFunction.smulLeftCLM (ha i) (∂_{v i} (∂_{v i} η)))) +
      (∑ j, d j * T (TestFunction.smulLeftCLM (hb j) (∂_{w j} η))) = 0) :
    T.singularSupport = ∅ := by
  let k : Idx → ℕ := Sum.elim (fun _ ↦ 2) (Sum.elim (fun _ ↦ 1)
    (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))))
  let c : Idx → ℂ := Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 2)
    (Sum.elim (fun _ ↦ 1) (Sum.elim (-d) (-d))))
  let u : Idx → E := Sum.elim v (Sum.elim v (Sum.elim v (Sum.elim w w)))
  let m (i : Idx) : Fin (k i) → E := fun _ ↦ u i
  let A : Idx → E → ℝ := Sum.elim a (Sum.elim (fun i x ↦ fderiv ℝ (a i) x (v i))
    (Sum.elim (fun i x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (a i) y (v i)) x (v i))
      (Sum.elim b (fun j x ↦ fderiv ℝ (b j) x (w j)))))
  have hA (i : Idx) : ContDiff ℝ ∞ (A i) := by
    rcases i with i | i | i | j | j
    · exact ha i
    · exact smooth_directional_coefficient (ha i) (v i)
    · exact smooth_directional_coefficient (smooth_directional_coefficient (ha i) (v i)) (v i)
    · exact hb j
    · exact smooth_directional_coefficient (hb j) (w j)
  have hk (i : Idx) (_ : i ∈ Finset.univ) : k i ≤ 2 := by
    rcases i with i | i | i | j | j <;> simp [k]
  have hs (x : E) (hx : x ∈ U) (ξ : E) (hξ : ξ ≠ 0) :
      TauCeti.principalSymbol Finset.univ (fun i y ↦ c i * A i y) m 2 x ξ ≠ 0 := by
    have hn := Complex.ofReal_ne_zero.mpr (hp x hx ξ hξ).ne'
    convert hn using 1
    simp [TauCeti.principalSymbol_def, TauCeti.constCoeffPrincipalSymbol_def, Finset.sum_filter,
      Fintype.sum_sum_type, k, m, c, A, u, sq]
  have hr := singularSupport_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero
    Finset.univ c hA m hk hs T
  let W (i : Idx) := c i • smulLeftCLM (hA i) (∂^{m i} T)
  let P (i : ι) := ∂_{v i} (∂_{v i} (smulLeftCLM (ha i) T))
  let Q (j : κ) := -d j • ∂_{w j} (smulLeftCLM (hb j) T)
  have he (i : ι) :
      W (.inl i) + W (.inr (.inl i)) + W (.inr (.inr (.inl i))) = P i := by
    change (1 : ℂ) • smulLeftCLM (ha i) (∂^{fun _ : Fin 2 ↦ v i} T) +
      (2 : ℂ) • smulLeftCLM (smooth_directional_coefficient (ha i) (v i))
        (∂^{fun _ : Fin 1 ↦ v i} T) +
      (1 : ℂ) • smulLeftCLM
        (smooth_directional_coefficient (smooth_directional_coefficient (ha i) (v i)) (v i))
        (∂^{fun _ : Fin 0 ↦ v i} T) = _
    simp [P, second_lineDeriv_mul_distribution, iteratedLineDerivOp_succ_left, Fin.tail_def]
  have hf (j : κ) :
      W (.inr (.inr (.inr (.inl j)))) + W (.inr (.inr (.inr (.inr j)))) = Q j := by
    change -d j • smulLeftCLM (hb j) (∂^{fun _ : Fin 1 ↦ w j} T) +
      -d j • smulLeftCLM (smooth_directional_coefficient (hb j) (w j))
        (∂^{fun _ : Fin 0 ↦ w j} T) = _
    simp only [Q, lineDeriv_mul_distribution, smul_add, iteratedLineDerivOp_one,
      iteratedLineDerivOp_fin_zero]
  have hw : ∑ i, W i = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hs' : (∑ i, P i) + (∑ j, Q j) = 0 := by
      ext η
      simpa [P, Q, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Distribution.lineDerivOp_apply_apply]
        using ht η
    rw [← hs']
    simp only [← he, ← hf, Finset.sum_add_distrib]
    abel
  change (∑ i, W i).singularSupport = T.singularSupport at hr
  rw [hw, singularSupport_zero] at hr
  exact hr.symm

end LeanGeometry.Kahler

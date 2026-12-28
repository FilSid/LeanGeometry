module

public import LeanGeometry.Bridges.Kahler.LeviDistribution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! # Testing the variable-coefficient trace equation

The directional equation holds on a larger open set. Each compact
test on the smaller set is multiplied by its own coefficient before
taking derivatives, so all differentiations act on smooth functions.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory TopologicalSpace LineDeriv Distribution
open scoped Distributions ContDiff

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U W : Opens (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℝ}

/-- A constant contraction of locally integrable weak Levi coefficients
is a constant right-hand side for a second order operator on distributions. -/
theorem levi_distribution_sum (hW : W ≤ U) (hf : ContinuousOn f U)
    (v : ι → E) (L : ι → E → ℝ) (hi : ∀ i, LocallyIntegrableOn (L i) U volume)
    (ht : ∀ i (φ : 𝓓(U, ℝ)), (∫ x, weakLevi φ (v i) x * f x) = ∫ x, φ x * L i x)
    (a : ι → E → ℝ) {b : ℝ}
    (hs : ∀ᵐ x ∂volume.restrict W, ∑ i, a i x * L i x = b)
    (η : 𝓓(W, ℝ)) (ψ : ι → 𝓓(W, ℝ)) (he : ∀ i x, ψ i x = a i x * η x) :
    let T := ofFun W (fun x ↦ (f x : ℂ)) volume ⊤
    (∑ i, (∂^{fun _ : Fin 2 ↦ v i} T + ∂^{fun _ : Fin 2 ↦ Complex.I • v i} T) (ψ i)) =
      ofFun W (fun _ ↦ ((2 * b : ℝ) : ℂ)) volume ⊤ η := by
  intro T
  have heq (i : ι) :
      (∂^{fun _ : Fin 2 ↦ v i} T + ∂^{fun _ : Fin 2 ↦ Complex.I • v i} T) (ψ i) =
      ((2 * ∫ x, ψ i x * L i x : ℝ) : ℂ) := by
    have htest : (∫ x, weakLevi (ψ i) (v i) x * f x) = ∫ x, ψ i x * L i x :=
      ht i ⟨ψ i,(ψ i).contDiff,(ψ i).hasCompactSupport,(ψ i).tsupport_subset.trans hW⟩
    exact (levi_distribution_apply (hf.mono hW) (v i) (ψ i)).trans
      (congrArg (fun t : ℝ ↦ ((2 * t : ℝ) : ℂ)) htest)
  have hinter (i : ι) : Integrable (fun x ↦ ψ i x * L i x) :=
    (ψ i).integrable_smul ((hi i).mono_set hW)
  have hb : LocallyIntegrableOn (fun _ : E ↦ ((2 * b : ℝ) : ℂ)) W volume :=
    continuousOn_const.locallyIntegrableOn W.isOpen.measurableSet
  simp_rw [heq]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, ← integral_finsetSum _ (fun i _ ↦ hinter i),
    ← integral_const_mul, ← integral_complex_ofReal, ofFun_apply hb]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' W.isOpen.measurableSet).mp hs] with x hx
  by_cases h : x ∈ W
  · have hs' : ∑ i, ψ i x * L i x = η x * b := by
      rw [← hx h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [he]; ring
    rw [hs',Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul]
    ring
  simp [he,η.zero_on_compl h]

end LeanGeometry.Kahler

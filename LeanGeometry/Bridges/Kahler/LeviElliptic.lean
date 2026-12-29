module

public import LeanGeometry.Bridges.Kahler.LeviDistribution
import LeanGeometry.Bridges.Kahler.SmoothDistribution
import TauCeti.Analysis.Distribution.WaveFrontSet.EllipticRegularity
import TauCeti.Analysis.Distribution.SmulLeft

/-! # Elliptic regularity for the directional Levi equation

The principal symbol is a real sum of pairs of squares. A constant
right-hand side has empty singular support, and the ellipticity theorem
therefore excludes the singular support of the original distribution.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory TopologicalSpace LineDeriv Distribution
open scoped Distributions ContDiff RealInnerProductSpace

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U : Opens (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℝ}

/-- Smoothness of a continuous solution to the elliptic equation
tested along each direction and its rotation by complex multiplication. -/
theorem contDiffOn_of_levi_distribution_sum {ι : Type*} [Fintype ι] (hf : ContinuousOn f U)
    (v : ι → E) (c : ι → E → ℝ) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hp : ∀ x ∈ U, ∀ ξ : E, ξ ≠ 0 →
      0 < ∑ i, c i x * (⟪v i, ξ⟫ ^ 2 + ⟪Complex.I • v i, ξ⟫ ^ 2))
    {b : ℝ} (ht : ∀ (η : 𝓓(U, ℝ)) (ψ : ι → 𝓓(U, ℝ)), (∀ i x, ψ i x = c i x * η x) →
      let T := ofFun U (fun x ↦ (f x : ℂ)) volume ⊤
      (∑ i, (∂^{fun _ : Fin 2 ↦ v i} T + ∂^{fun _ : Fin 2 ↦ Complex.I • v i} T) (ψ i)) =
        ofFun U (fun _ ↦ ((2 * b : ℝ) : ℂ)) volume ⊤ η) :
    ContDiffOn ℝ ∞ f U := by
  let T := ofFun U (fun x ↦ (f x : ℂ)) volume ⊤
  let m := fun j : ι × Bool ↦ fun _ : Fin 2 ↦ if j.2 then v j.1 else Complex.I • v j.1
  let a := fun j : ι × Bool ↦ c j.1
  have ha (j : ι × Bool) : ContDiff ℝ ∞ (a j) := hc _
  have hs (x : E) (hx : x ∈ U) (ξ : E) (hξ : ξ ≠ 0) :
      TauCeti.principalSymbol Finset.univ (fun j y ↦ (1 : ℂ) * a j y) m 2 x ξ ≠ 0 := by
    have hne := Complex.ofReal_ne_zero.mpr (hp x hx ξ hξ).ne'
    convert hne using 1
    simp only [TauCeti.principalSymbol_def, TauCeti.constCoeffPrincipalSymbol_def,
      Finset.filter_true,
      Fintype.sum_prod_type, Fintype.sum_bool, m, a, ite_true, Bool.false_eq_true, ite_false,
      Fin.prod_univ_two, one_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add,
      sq, mul_add]
  have hr := singularSupport_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero
    Finset.univ (fun _ ↦ (1 : ℂ)) ha m (M := 2) (fun _ _ ↦ le_rfl) hs T
  have he : (∑ j, (1 : ℂ) • smulLeftCLM (ha j) (∂^{m j} T)) =
      ofFun U (fun _ ↦ ((2 * b : ℝ) : ℂ)) volume ⊤ := by
    ext η
    let ψ (i : ι) : 𝓓(U, ℝ) := TestFunction.smulLeftCLM (hc i) η
    have hψ (i : ι) (x : E) : ψ i x = c i x * η x :=
      TestFunction.smulLeftCLM_apply (hc i) η x
    rw [Fintype.sum_prod_type, FunLike.coe_sum, Finset.sum_apply, ← ht η ψ hψ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool, one_smul, one_smul]
    simp only [add_apply, Distribution.smulLeftCLM_apply]
    rfl
  rw [he, singularSupport_ofFun_eq_empty contDiffOn_const] at hr
  exact contDiffOn_of_singularSupport_eq_empty hf hr.symm

end LeanGeometry.Kahler

module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Sum

/-! # Character expansions from the Laurent algebra of a split torus

The coordinate ring of a split complex torus is the group algebra of
its lattice. Evaluation of a coaction tensor is a finite character
sum. The restriction of every Laurent character to an exponential
curve has a real weight, even when some exponents are negative.
-/

public section
namespace LeanGeometry.Kahler

open scoped TensorProduct

variable {l : ℕ}
local notation "G" => (Fin l → ℂˣ)
local notation "K" => (Fin l → ℤ)
local notation "L" => AddMonoidAlgebra ℂ K

/-- Evaluation of a Laurent polynomial at a torus point. -/
@[expose] noncomputable def laurentEval (g : G) : L →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ K {
    toFun := fun k ↦ ∏ i, (g i : ℂ) ^ k.toAdd i
    map_one' := by simp
    map_mul' := fun k p ↦ by
      change (∏ i, (g i : ℂ) ^ (k.toAdd i + p.toAdd i)) = _
      simp only [zpow_add₀ (Units.ne_zero _), Finset.prod_mul_distrib] }

private noncomputable def character (k : K) : G →* ℂ where
  toFun g := ∏ i, (g i : ℂ) ^ k i
  map_one' := by simp
  map_mul' g h := by simp [mul_zpow, Finset.prod_mul_distrib]

variable (M : Type*) [AddCommGroup M] [Module ℂ M]

/-- Apply a point of the split torus to the Laurent factor of a
coaction tensor. The module of sections is allowed to be infinite
dimensional over the ground field. -/
@[expose] noncomputable def splitTorusEval (g : G) : M ⊗[ℂ] L →ₗ[ℂ] M :=
  (TensorProduct.rid ℂ M).toLinearMap.comp ((laurentEval g).toLinearMap.lTensor M)

variable {M}

private theorem exists_monomial_sum (x : M ⊗[ℂ] L) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → K) (v : ι → M),
      ∀ g, splitTorusEval M g x = ∑ i, character (k i) g • v i := by
  induction x using TensorProduct.inductionOn with
  | tmul s p =>
    refine ⟨↥p.coeff.support, inferInstance, Subtype.val, fun i ↦ p.coeff i • s, fun g ↦ ?_⟩
    change laurentEval g p • s = _
    rw [Finset.sum_coe_sort (s := p.coeff.support)
        (f := fun k ↦ character k g • (p.coeff k • s)), laurentEval,
      AddMonoidAlgebra.lift_apply, Finsupp.sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (p.coeff k * character k g) • s = _
    rw [mul_comm, mul_smul]
  | add x y hx hy =>
    obtain ⟨ι, _, k, u, hu⟩ := hx
    obtain ⟨κ, _, p, v, hv⟩ := hy
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim k p, Sum.elim u v, fun g ↦ ?_⟩
    rw [map_add, hu, hv, Fintype.sum_sum_type]
    rfl

/-- Group the finitely many monomials of a coaction tensor by their
characters. Each restricted weight is the pairing with the real
generator of the given complex one-parameter subgroup. -/
theorem exists_character_expansion (x : M ⊗[ℂ] L) (δ : ℂ → G) (w : Fin l → ℝ)
    (hδ : ∀ z i, (δ z i : ℂ) = Complex.exp (w i * z)) :
    ∃ (S : Finset (G →* ℂ)) (u : (G →* ℂ) → M),
      (∀ g, splitTorusEval M g x = ∑ ξ ∈ S, ξ g • u ξ) ∧
      (∀ ξ ∈ S, ∃ r : ℝ, ∀ z, ξ (δ z) = Complex.exp (r * z)) := by
  classical
  obtain ⟨ι, _, k, v, hv⟩ := exists_monomial_sum x
  let χ := character ∘ k
  let S := Finset.univ.image χ
  let u (ξ : G →* ℂ) := ∑ i with χ i = ξ, v i
  refine ⟨S, u, fun g ↦ ?_, fun ξ hξ ↦ ?_⟩
  · rw [hv]
    symm
    calc
      _ = ∑ ξ ∈ S, ∑ i with χ i = ξ, χ i g • v i := by
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        unfold u
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image_of_mem χ
        (Finset.mem_univ i)) _
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hξ
    refine ⟨∑ j, (k i j : ℝ) * w j, fun z ↦ ?_⟩
    change (∏ j, (δ z j : ℂ) ^ k i j) = _
    simp only [hδ, ← Complex.exp_int_mul, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_intCast, Finset.sum_mul, Complex.exp_sum, mul_assoc]

/-- A Laurent coaction inducing the section action gives the finite
orbit expansion used for extracting anticanonical eigensections. -/
theorem section_orbits_of_laurent (B : G →* Module.End ℂ M)
    (ρ : M →ₗ[ℂ] M ⊗[ℂ] L) (hρ : ∀ g s, B g s = splitTorusEval M g (ρ s))
    (δ : ℂ → G) (w : Fin l → ℝ) (hδ : ∀ z i, (δ z i : ℂ) = Complex.exp (w i * z)) :
    ∀ s : M, ∃ (S : Finset (G →* ℂ)) (u : (G →* ℂ) → M),
      (∀ g, B g s = ∑ ξ ∈ S, ξ g • u ξ) ∧
      (∀ ξ ∈ S, ∃ r : ℝ, ∀ t : ℝ, ξ (δ t) = (Real.exp (r * t) : ℂ)) := by
  intro s
  obtain ⟨S, u, hu, hr⟩ := exists_character_expansion (ρ s) δ w hδ
  refine ⟨S, u, fun g ↦ (hρ g s).trans (hu g), fun ξ hξ ↦ ?_⟩
  obtain ⟨r, h⟩ := hr ξ hξ
  exact ⟨r, fun t ↦ by rw [h, Complex.ofReal_exp, Complex.ofReal_mul]⟩

end LeanGeometry.Kahler

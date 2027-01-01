module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.RepresentationTheory.Continuous.Basic

/-! # Derivatives of orbit sums supported on a finite set of group elements -/

namespace LeanGeometry

/-- If the directional derivatives vanish outside `S`, their common coefficient
on `S` factors out of the coordinate sum. -/
public theorem fderiv_sum_eq_mul_sum_apply {H : Type*} [Group H] [Fintype H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) (F : H → (Fin n → ℂ) → ℂ)
    (S : Finset H) (c : ℂ) (j : Fin n) (x v : Fin n → ℂ)
    (hF : ∀ g, DifferentiableAt ℂ (F g) x)
    (hs : ∀ g ∈ S, fderiv ℂ (F g) x v = c * (ρ g v) j)
    (h₀ : ∀ g ∉ S, fderiv ℂ (F g) x v = 0) :
    fderiv ℂ (fun z ↦ ∑ g : H, F g z) x v = c * ((∑ g ∈ S, ρ g v) j) := by
  rw [fderiv_fun_sum (A := F) (u := Finset.univ) (fun g _ ↦ hF g),
    _root_.sum_apply, Finset.sum_apply, Finset.mul_sum]
  calc
    _ = ∑ g ∈ S, fderiv ℂ (F g) x v :=
      (Finset.sum_subset (Finset.subset_univ S) (fun g _ hg ↦ h₀ g hg)).symm
    _ = _ := Finset.sum_congr rfl hs

end LeanGeometry

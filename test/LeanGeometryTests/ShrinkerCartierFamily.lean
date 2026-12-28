module

import LeanGeometry.Geometry.Kahler.CartierFamily
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] {G : Type*} [CommGroup G]
    {R M : Type*} [CommRing R] [Algebra ℂ R]
    [AddCommGroup M] [Module ℂ M] [Module R M]

variable [IsScalarTower ℂ R M] [Module.Invertible R M]
    {m : ℕ} {j : X → Y} {Φ : Flow ℝ X} {Ψ : Flow ℝ Y}
    {χ : Y → R →ₐ[ℂ] ℂ} {δ : ℝ → G} {B : G →* Module.End ℂ M}

example (C : CartierCharts (n := n) m j Φ Ψ χ δ B)
    (A : G →* (R →ₐ[ℂ] R)) (o : Y)
    (hc : ∀ a, Continuous (fun y ↦ χ y a))
    (hact : ∀ y t a, χ (Ψ t y) a = χ y (A (δ t) a))
    (hsemi : ∀ g (a : R) s, B g (a • s) = A g a • B g s)
    (horbit : ∀ s : M, ∃ (S : Finset (G →* ℂ)) (u : (G →* ℂ) → M),
      (∀ g, B g s = ∑ ξ ∈ S, ξ g • u ξ) ∧
      (∀ ξ ∈ S, ∃ r : ℝ, ∀ t, ξ (δ t) = (Real.exp (r * t) : ℂ))) :
    ∃ (N : ℕ) (r : Fin N → ℝ) (D : AnticanonicalFamily (n := n)
      m j Φ Ψ o (fun y ↦ CartierFiber M (χ y)) r),
      (∀ i, ∃ s : M, ∀ y, D.σ i y = CartierFiber.eval M (χ y) s) ∧
      (∀ e y s, D.T e y (CartierFiber.eval M (χ y) s) = C.coeff e y s) :=
  C.exists_anticanonicalFamily A o hc hact hsemi horbit

assert_no_sorry LeanGeometry.Kahler.CartierCharts
assert_no_sorry LeanGeometry.Kahler.CartierCharts.exists_anticanonicalFamily

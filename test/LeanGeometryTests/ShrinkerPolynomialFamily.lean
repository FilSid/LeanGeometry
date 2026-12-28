module

import LeanGeometry.Geometry.Kahler.ConePolynomialFamily
import LeanGeometry.Geometry.Kahler.ConeLogPotential
import Mathlib.Util.AssertNoSorry

/-! Arbitrary defining equations supply a single homogeneous family for
the smooth logarithmic potential and its drift estimate. -/

open LeanGeometry.Kahler KAWA MvPolynomial Set
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR) {Y : Type*} [TopologicalSpace Y]
    (Ψ : Flow ℝ Y) (Φ : Flow ℝ X) (j : X → Y) (hequiv : ∀ t x, j (Φ t x) = Ψ t (j x))
    {d : ℕ} {q : Y → Fin d → ℂ} {β : Fin d → ℝ}
    (hscale : ∀ y t k, q (Ψ t y) k = (Real.exp (β k * t) : ℂ) * q y k)
    (hq : Continuous q)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((q ∘ j) ∘ e.val.symm) z)
    {ι : Type*} [Fintype ι] (h : ι → MvPolynomial (Fin d) ℂ)
    (heq : ∀ y, y ∈ range j ↔ ∃ i, eval (q y) (h i) ≠ 0) :
    ∃ (N : ℕ) (H : Y → Fin N → ℂ) (α : Fin N → ℝ) (ℓ : FunR),
      Continuous H ∧ (∀ y, H y ≠ 0 ↔ y ∈ range j) ∧
      (∀ x t k, H (j (Φ t x)) k = (Real.exp (α k * t) : ℂ) * H (j x) k) ∧
      (∀ x, ℓ x = Real.log (∑ i, ‖H (j x) i‖ ^ 2)) ∧
      ∀ x, -hw.gradientPair f ℓ x ≤ hw.driftLaplacian f ℓ x := by
  obtain ⟨N, H, α, hc, hr, hh, hs⟩ := Ψ.exists_homogeneous_family Φ j hequiv hscale hq ha h heq
  have hn (x : X) : 0 < ∑ i, ‖H (j x) i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ((hr _).mpr (mem_range_self x))
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i,
      pow_pos (norm_pos_iff.mpr hi) 2⟩
  obtain ⟨ℓ, he, hd⟩ := hw.exists_log_potential f (H ∘ j) hh hn
  exact ⟨N, H, α, ℓ, hc, hr, hs, he, hd⟩

assert_no_sorry Flow.exists_homogeneous_family

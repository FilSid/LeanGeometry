module

import LeanGeometry.Analysis.NormalizeCutoffs
import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranch
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open scoped ContDiff

assert_no_sorry exists_sum_eq_one_of_nonneg_cover

namespace IsPositiveForm.CircleQuotientChart

open KAWA MulAction
open scoped Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ}

local notation "E₀" => (Fin (n - 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

example {ι : Type*} [Fintype ι] (φ : ι → Q → ℝ) (K : ι → Set Q)
    (hr : ∀ i b, φ i b ∈ Set.Icc 0 1) (hc : ∀ b, ∃ i, φ i b = 1)
    (hK : ∀ i b, b ∉ K i → φ i b = 0)
    (hφ : ∀ (x : hw.circleLevel u hgen t) (C : hw.CircleQuotientChart u hgen t x) i,
      ContDiffOn ℝ ∞ (φ i ∘ C.proj) (C.U : Set E₀)) :
    ∃ ψ : ι → Q → ℝ, (∀ i b, 0 ≤ ψ i b) ∧ (∀ i b, b ∉ K i → ψ i b = 0) ∧
      (∀ b, ∑ i, ψ i b = 1) ∧
      ∀ (x : hw.circleLevel u hgen t) (C : hw.CircleQuotientChart u hgen t x) i,
        ContDiffOn ℝ ∞ (ψ i ∘ C.proj) (C.U : Set E₀) := by
  obtain ⟨ψ, hn, hz, hs, hd⟩ :=
    exists_sum_eq_one_of_nonneg_cover (E := E₀) φ K (fun i b ↦ (hr i b).1) hc hK
  exact ⟨ψ, hn, hz, hs, fun x C ↦ hd C.proj _ (hφ x C)⟩

end IsPositiveForm.CircleQuotientChart
end LeanGeometry.Kahler

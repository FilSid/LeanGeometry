module

import LeanGeometry.Geometry.Kahler.LogWeights
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Real
open scoped Manifold ContDiff

variable {ι : Type*} [Fintype ι] {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f ℓ : FunR)
    (Φ : Flow ℝ X) (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (h : X → ι → ℂ) (α : ι → ℝ) (hp : ∀ x, 0 < ∑ i, ‖h x i‖ ^ 2)
    (hl : ∀ x, ℓ x = log (∑ i, ‖h x i‖ ^ 2))
    (hs : ∀ x t i, h (Φ t x) i = (exp (α i * t) : ℂ) * h x i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |hw.gradientPair f ℓ x| ≤ C :=
  ⟨∑ i, |2 * α i|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    hw.abs_gradientPair_log_le f ℓ Φ hflow h α hp hl hs⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.abs_gradientPair_log_le

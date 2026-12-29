module

import LeanGeometry.Bridges.Kahler.DriftCoordinate
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f u : FunR)
    {h : X → ℂ} {rate : ℝ} (hu : ∀ x, u x = (h x).re)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (h ∘ e.val.symm) z (hw.chartGradient f e z) = (rate : ℂ) * h (e.val.symm z)) :
    (∀ x, hw.gradientPair f u x = rate * u x) ∧
    (∀ x, hw.driftLaplacian f u x = -rate * u x) :=
  hw.driftLaplacian_re_eq_neg_mul f u hu hh hRate

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.driftLaplacian_re_eq_neg_mul

example
    (hw : IsPositiveForm w) (f : FunR) (h : X → ℂ) {rate : ℝ}
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (h ∘ e.val.symm) z (hw.chartGradient f e z) = (rate : ℂ) * h (e.val.symm z)) :
    ∃ u v : FunR, (∀ x, u x = (h x).re) ∧ (∀ x, v x = (h x).im) ∧
      ((∀ x, hw.gradientPair f u x = rate * u x) ∧
        (∀ x, hw.driftLaplacian f u x = -rate * u x)) ∧
      ((∀ x, hw.gradientPair f v x = rate * v x) ∧
        (∀ x, hw.driftLaplacian f v x = -rate * v x)) :=
  hw.exists_holomorphic_drift_eigenfunction_components f h hh hRate

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_holomorphic_drift_eigenfunction_components

variable [T2Space X] [SigmaCompactSpace X]

example (hw : IsPositiveForm w) (f : FunR) (h : X → ℂ)
    (hf : ∀ t, IsCompact {x | f x ≤ t}) {c d rate : ℝ} (hd : 0 < d)
    (hLf : ∀ x, hw.driftLaplacian f f x = c - d * f x)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (h ∘ e.val.symm) z (hw.chartGradient f e z) = (rate : ℂ) * h (e.val.symm z)) :
    ∃ u v : FunR, (∀ x, u x = (h x).re) ∧ (∀ x, v x = (h x).im) ∧
      let estimate (p : FunR) :=
        Integrable (fun x ↦ p x ^ 2) (hw.weightedVolume f) ∧
        Integrable (fun x ↦ f x * p x ^ 2) (hw.weightedVolume f) ∧
        d * (∫ x, f x * p x ^ 2 ∂(hw.weightedVolume f)) ≤
          (c + 2 * rate) * (∫ x, p x ^ 2 ∂(hw.weightedVolume f)) ∧
        Integrable (hw.gradientSq p) (hw.weightedVolume f) ∧
        (∫ x, hw.gradientSq p x ∂(hw.weightedVolume f)) =
          rate * (∫ x, p x ^ 2 ∂(hw.weightedVolume f))
      estimate u ∧ estimate v :=
  hw.exists_integrable_components_of_holomorphic_drift_eigenfunction f h hf hd hLf hh hRate

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_integrable_components_of_holomorphic_drift_eigenfunction

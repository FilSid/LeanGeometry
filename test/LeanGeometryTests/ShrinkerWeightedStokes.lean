module

import LeanGeometry.Bridges.Kahler.WeightedStokes
import Mathlib.Util.AssertNoSorry

open KAWA MeasureTheory LeanGeometry.Kahler
open scoped Manifold ContDiff
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (f p : FunR) :
    (hw.weightedVolume f).IsOpenPosMeasure ∧
    ∀ t : FunR, HasCompactSupport t →
      (∫ x, t x * hw.driftLaplacian f p x + hw.gradientPair t p x ∂(hw.weightedVolume f)) = 0 :=
  ⟨hw.weightedVolume_isOpenPosMeasure f, hw.integral_driftLaplacian f p⟩

example [PreconnectedSpace X] (hw : IsPositiveForm w) {f φ : FunR}
    (hs : hw.ricci + ddC n X f = w) (hp : ddC n X φ = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (Complex.I • hw.chartGradient f e z) = 0) :
    ∃ d : ℝ, ∀ t : FunR, HasCompactSupport t →
      (∫ x, t x * d + hw.gradientPair t (φ - f) x ∂(hw.weightedVolume f)) = 0 := by
  obtain ⟨_,d,_,hd⟩ := hw.exists_const_driftLaplacian hs hp ha hi
  refine ⟨d, fun t ht ↦ ?_⟩
  simpa only [hd] using hw.integral_driftLaplacian f (φ - f) t ht

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.weightedVolume
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.weightedVolume_isOpenPosMeasure
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_driftLaplacian

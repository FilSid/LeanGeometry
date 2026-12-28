module

import LeanGeometry.Geometry.Kahler.ConeLocalEnergy
import Mathlib.Util.AssertNoSorry

/-! # Local energy of the difference of two potentials -/

open KAWA LeanGeometry.Kahler Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (p q r : FunR) (x : X) :
    hw.gradientPair (p * q) r x = p x * hw.gradientPair q r x + q x * hw.gradientPair p r x :=
  hw.gradientPair_mul_left p q r x

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

example (hw : IsPositiveForm w) (p q : FunR) (hp : HasCompactSupport p) :
    Integrable (hw.gradientPair p q) μ ∧ Integrable (hw.gradientSq p) μ :=
  ⟨(hw.gradientPair_continuous p q).integrable_of_hasCompactSupport
    (hw.gradientPair_hasCompactSupport p q hp),
   (hw.gradientSq_continuous p).integrable_of_hasCompactSupport (hw.gradientSq_hasCompactSupport p hp)⟩

-- Both the larger support bound and the uniform total energy bound can
-- depend on the chosen inner sublevel.
example (hw : IsPositiveForm w) (f φ : FunR) {d : ℝ}
    (hu : ∀ B : ℝ, ∃ C, ∀ x, f x ≤ B → |φ x - f x| ≤ C)
    (hcut : ∀ b : ℝ, ∃ (B M : ℝ) (χ : ℕ → FunR),
      (∀ j, HasCompactSupport (χ j)) ∧ (∀ j x, χ j x ∈ Icc (0 : ℝ) 1) ∧
      (∀ j x, χ j x ≠ 0 → f x ≤ B) ∧
      (∀ x, f x ≤ b → Tendsto (fun j ↦ χ j x) atTop (𝓝 1)) ∧
      (∀ j, (∫ x, hw.gradientSq (χ j) x ∂μ) ≤ M))
    (htest : ∀ T : FunR, HasCompactSupport T →
      (∫ x, T x * d + hw.gradientPair T (φ - f) x ∂μ) = 0) :
    ∀ b : ℝ, IntegrableOn (hw.gradientSq (φ - f)) {x | f x ≤ b} μ := by
  intro b
  obtain ⟨B, M, χ, hc, hχ, hs, hl, hM⟩ := hcut b
  obtain ⟨C, hC⟩ := hu B
  exact hw.integrableOn_gradientSq_of_cutoffs f (φ - f) hC χ hc hχ hs hl hM htest

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientPair_hasCompactSupport
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientSq_hasCompactSupport
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientPair_mul_left
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integrableOn_gradientSq_of_cutoffs

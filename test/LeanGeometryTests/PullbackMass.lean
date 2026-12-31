module

import LeanGeometry.Analysis.PullbackMass
import LeanGeometry.Analysis.PotentialMoments
import LeanGeometry.Bridges.Kahler.ConeVolume
import LeanGeometry.Geometry.Kahler.ConePositivity
import Mathlib.Util.AssertNoSorry

/-! The mass identity and its use on the regular locus in Xu–Zhang §4. -/

open LeanGeometry MeasureTheory Set Function
open Real (exp)

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {Φ : ℝ → X → X} {J : ℝ → X → ℝ} {f : X → ℝ} {κ : ℝ}

example
    (hΦ : Measurable (uncurry Φ)) (hJ : Measurable (uncurry J))
    (hn : ∀ s x, 0 ≤ J s x)
    (hmap : ∀ s, (μ.withDensity (fun x ↦ ENNReal.ofReal (J s x))).map (Φ s) = μ)
    (hd : ∀ s x, HasDerivAt (fun r ↦ J r x) ((κ - 2 * f (Φ s x)) * J s x) s)
    (hm : Measurable f) (hf : Integrable f μ) {t : ℝ} (ht : 0 ≤ t) :
    let D := fun s x ↦ (κ - 2 * f (Φ s x)) * J s x
    Integrable (uncurry D) ((volume.restrict (Ioc 0 t)).prod μ) ∧
      IntervalIntegrable (fun s ↦ ∫ x, D s x ∂μ) volume 0 t ∧
      0 = (∫ x, J t x - 1 ∂μ) ∧
      (∫ x, J t x - 1 ∂μ) = (∫ s in 0..t, ∫ x, D s x ∂μ) ∧
      (∫ s in 0..t, ∫ x, D s x ∂μ) = t * (κ * μ.real univ - 2 * ∫ x, f x ∂μ) :=
  pullback_mass_identity hΦ hJ hn hmap hd hm hf ht

example
    (hΦ : Measurable (uncurry Φ)) (hJ : Measurable (uncurry J))
    (hn : ∀ s x, 0 ≤ J s x)
    (hmap : ∀ s, (μ.withDensity (fun x ↦ ENNReal.ofReal (J s x))).map (Φ s) = μ)
    (hd : ∀ s x, HasDerivAt (fun r ↦ J r x) ((κ - 2 * f (Φ s x)) * J s x) s)
    (hm : Measurable f) (hf : Integrable f μ) {n : ℝ}
    (hmean : (∫ x, f x ∂μ) = n * μ.real univ) (hμ : μ ≠ 0) : κ = 2 * n :=
  eq_two_mul_of_pullback_mass hΦ hJ hn hmap hd hm hf hmean hμ

end

open KAWA LeanGeometry.Kahler
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

-- Use the same reference volume for the potential, the pairing and the character.
example (hw : IsPositiveForm w) (f : FunR) (Ω : PositiveVolume n X)
    [IsFiniteMeasure (hw.weightedVolume f)] (hμ : hw.weightedVolume f ≠ 0)
    {κ : ℝ} (Φ : Flow ℝ X)
    (hΩ : ∀ s, (hw.measureOfVolume Ω).map (Φ (-s)) =
      ENNReal.ofReal (exp (κ * s)) • hw.measureOfVolume Ω)
    (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (hp : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (hw.conePotential f Ω ∘ e.val.symm) z (hw.chartGradient f e z) =
        2 * f (e.val.symm z))
    (hf : ∀ x, 0 ≤ f x)
    (htest : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∃ b, ∀ t, b ≤ t → η t = 0) →
      (∫ x, η (f x) * (2 * n - 2 * f x) + deriv η (f x) * (2 * f x)
        ∂(hw.weightedVolume f)) = 0) :
    κ = 2 * n := by
  have hm := f.contMDiff.continuous.measurable
  obtain ⟨hi, he, _⟩ := potential_moments_of_smooth_tests (Nat.cast_nonneg n) hm hf htest
  exact eq_two_mul_of_volume_character Φ hΩ (hw.weightedVolume_eq_withDensity f Ω)
    (hw.conePotential f Ω).contMDiff.continuous.measurable
    (hw.hasDerivAt_gradient_flow Φ hflow (hw.conePotential f Ω) (fun y ↦ 2 * f y) hp)
    hm hi he hμ

assert_no_sorry LeanGeometry.pullback_mass_identity
assert_no_sorry LeanGeometry.eq_two_mul_of_pullback_mass
assert_no_sorry LeanGeometry.eq_two_mul_of_volume_character

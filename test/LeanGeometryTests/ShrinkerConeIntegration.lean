module

import LeanGeometry.Bridges.Kahler.ConeIntegration
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter MeasureTheory Set Real
open scoped Manifold ContDiff Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example [ConnectedSpace X]
    (hw : IsPositiveForm w) {f φ : FunR} {L C : ℝ}
    (hs : hw.ricci + ddC n X f = w) (hp : ddC n X φ = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (Complex.I • hw.chartGradient f e z) = 0)
    (Φ : Flow ℝ X) (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (hb : ∀ x, ∀ᶠ t in atBot, φ (Φ t x) ∈ Icc L C)
    (hlow : ∃ a, ∀ x, a ≤ f x)
    (hu : ∀ b : ℝ, ∃ D, ∀ x, f x ≤ b → |φ x - f x| ≤ D)
    (hm : IsFiniteMeasure (hw.weightedVolume f))
    (hG : Integrable (hw.gradientSq f) (hw.weightedVolume f))
    (hcut :
      ∀ b : ℝ, ∃ (B M : ℝ) (χ : ℕ → FunR),
    (∀ j, HasCompactSupport (χ j)) ∧ (∀ j x, χ j x ∈ Icc (0 : ℝ) 1) ∧
    (∀ j x, χ j x ≠ 0 → f x ≤ B) ∧
    (∀ x, f x ≤ b → Tendsto (fun j ↦ χ j x) atTop (𝓝 1)) ∧
    (∀ j, (∫ x, hw.gradientSq (χ j) x ∂(hw.weightedVolume f)) ≤ M) ∧
    Tendsto (fun j ↦ ∫ x in {x | f x ≤ b}, hw.gradientSq (χ j) x ∂(hw.weightedVolume f))
      atTop (𝓝 0)) :
    (∀ x, hw.driftLaplacian f (φ - f) x = 0) ∧
    (∃ b : ℝ, ∀ x, φ x = b + f x) ∧ hw.ricci = 0 ∧ ddC n X f = w ∧
    ∃ c : ℝ,
      let g : FunR := ContMDiffMap.const c + f
      ddC n X g = w ∧ (∀ (e : Chart n X) z, z ∈ e.val.target →
        hw.chartGradient g e z = hw.chartGradient f e z) ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x = 0 ↔ ∀ t, Φ t x = x) ∧
      (∀ x, hw.gradientSq g x = 2 * g x) ∧
      (∀ x t, g (Φ t x) = exp (2 * t) * g x) ∧
      let P := {x : X // 0 < g x}
      ∃ e : (Ioi (0 : ℝ) × {x : P // √(2 * g x.val) = 1}) ≃ₜ P,
        (∀ r p, (e (r,p)).val = Φ (log r.val) p.val.val) ∧
        (∀ x, (e.symm x).1.val = √(2 * g x.val)) ∧
        (∀ x, (e.symm x).2.val.val = Φ (-log (√(2 * g x.val))) x.val) :=
  hw.rigidity_of_cutoffs hs hp ha hi Φ hflow hb hlow hu hm hG hcut

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.HasSublevelCutoffs
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.rigidity_of_cutoffs

module

import LeanGeometry.Bridges.Kahler.ShrinkerAnalyticFibration
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Function
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "N(" Z ")" => {x // Z x = 0}
local notation "I(" j ")" => 𝓘(ℂ, V(j))

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (Φ : Flow ℝ X) (π : X → V(d)), d ≤ n ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      IsProperMap π ∧ Surjective π ∧ ContMDiff I(n) I(d) ω π ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (π ∘ e.val.symm) z) ∧
      (∀ x, Surjective (mfderiv I(n) I(d) π x)) ∧
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y})) ∧
      regularValues n d π id = univ ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
        fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
          (a : ℂ) * π (e.val.symm z) j) ∧
      (∀ t x, π (Φ t x) = diagonalFlow (fun _ ↦ (a : ℂ)) t (π x)) ∧
      ∃ (_ : CompactSpace N(π)) (_ : ConnectedSpace N(π))
        (_ : ChartedSpace V(n - d) N(π)) (_ : IsManifold I(n - d) ω N(π))
        (b : ↥(closedForms (n - d) N(π))) (_hb : IsPositiveForm b)
        (_P : V(n) ≃L[ℂ] (V(d) × V(n - d))) (T : V(d) × N(π) ≃ₜ X),
        (∀ y x, π (T (y,x)) = y) ∧ (∀ x, T (0,x) = x.val) ∧
        ContMDiff (I(d).prod I(n - d)) I(n) ω T ∧
        ContMDiff I(n) (I(d).prod I(n - d)) ω T.symm :=
  hs.exists_trivialized_homogeneous_submersion hR

assert_no_sorry IsKahlerRicciShrinker.exists_trivialized_homogeneous_submersion

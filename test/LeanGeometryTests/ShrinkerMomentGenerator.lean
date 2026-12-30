module

import LeanGeometry.Bridges.Kahler.ShrinkerMomentGeneratorFlow
import LeanGeometry.Bridges.Kahler.ShrinkerKillingFlow
import Mathlib.Util.AssertNoSorry

/-! The normalized Hamiltonian is constructed directly, including for
a second real flow in the actual isometric closure. -/

open LeanGeometry LeanGeometry.Kahler KAWA Set
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

section Flow
variable [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example {A : Chart n X → V → V} (hA : IsSmoothChartField A)
    (hhol : ∀ e z, z ∈ e.val.target → ContDiffAt ℂ ω (A e) z) (w : ↥(closedForms n X)) :
    ∃ b : ↥(closedForms n X), ∀ e z, z ∈ e.val.target → ∀ v p,
      b.val e z ![v,p] = fderiv ℝ (w.val e) z (A e z) ![v,p] +
        w.val e z ![fderiv ℝ (A e) z v,p] + w.val e z ![v,fderiv ℝ (A e) z p] :=
  hA.exists_lieDerivative_form hhol w

example (hw : IsPositiveForm w) (f : FunR) {A : Chart n X → V → V}
    (hA : IsSmoothChartField A) (hhol : ∀ e z, z ∈ e.val.target → ContDiffAt ℂ ω (A e) z) :
    ∃ D : FunR, ∀ e : Chart n X, ∀ z ∈ e.val.target,
      D (e.val.symm z) =
        fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (A e z) +
        2 * (LinearMap.toMatrix' (fderiv ℂ (A e) z).toLinearMap).trace.re -
        fderiv ℝ (f ∘ e.val.symm) z (A e z) :=
  hw.exists_drift_divergence f hA hhol

example (hw : IsPositiveForm w) (u : FunR) (Φ : Flow ℝ X) :
    (∀ x, hw.IsRotatedGradientCurveOn u (fun t ↦ Φ t x) univ) ↔
    ∀ (e : Chart n X) z, z ∈ e.val.target →
      HasDerivAt (fun t ↦ e.val (Φ t (e.val.symm z))) (Complex.I • hw.chartGradient u e z) 0 :=
  hw.rotatedGradientCurveOn_flow_iff_zero u Φ

variable [T3Space X]

-- No moment map or simple connectivity assumption.
example (hs : IsKahlerRicciShrinker w f a) {η : Chart n X → V → V} (hη : IsSmoothChartField η)
    (hhol : ∀ e z, z ∈ e.val.target → ContDiffAt ℂ ω (η e) z)
    (hi : ∀ e z, z ∈ e.val.target → fderiv ℝ (f ∘ e.val.symm) z (η e z) = 0)
    (hk : ∀ e z, z ∈ e.val.target → ∀ v p, (0 : ℝ) = fderiv ℝ (w.val e) z (η e z) ![v,p] +
      w.val e z ![fderiv ℝ (η e) z v,p] + w.val e z ![v,fderiv ℝ (η e) z p]) :
    ∃! u : FunR, (∀ e z, z ∈ e.val.target → η e z = Complex.I • hs.positive.chartGradient u e z) ∧
      ∀ x, hs.positive.momentOperator f a u x = 0 :=
  hs.existsUnique_moment_of_generator hη hhol hi hk

example (hs : IsKahlerRicciShrinker w f a)
    (Φ : Flow ℝ X) (hh : ∀ t, ContMDiff I I ω (Φ t)) (hf : ∀ t x, f (Φ t x) = f x)
    (hp : ∀ t (e : Chart n X) z, z ∈ e.val.target →
      ∀ u v, pullbackPairing w (Φ t) e z u v = w.val e z ![u,v]) :
    ∃! u : FunR, (∀ x, hs.positive.IsRotatedGradientCurveOn u (fun t ↦ Φ t x) univ) ∧
      ∀ x, hs.positive.momentOperator f a u x = 0 :=
  hs.existsUnique_moment_of_flow Φ hh hf hp

example (hs : IsKahlerRicciShrinker w f a)
    (Φ : Flow ℝ X) (hh : ∀ t, ContMDiff I I ω (Φ t)) (hf : ∀ t x, f (Φ t x) = f x)
    (hp : ∀ t (e : Chart n X) z, z ∈ e.val.target →
      ∀ u v, pullbackPairing w (Φ t) e z u v = w.val e z ![u,v]) :
    ∃! u : FunR, (∀ (e : Chart n X) z, z ∈ e.val.target →
      HasDerivAt (fun t ↦ e.val (Φ t (e.val.symm z))) (Complex.I • hs.positive.chartGradient u e z) 0) ∧
      ∀ x, hs.positive.momentOperator f a u x = 0 :=
  hs.existsUnique_moment_of_flow_zero Φ hh hf hp

-- A simultaneous client of the soliton flow and the Hamiltonian construction.
-- The alternative flow Ψ is assumed only continuous with time maps in the closure.
example [PreconnectedSpace X] (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)),
      CompactSpace (isometricFlowClosure Φ hi) ∧
      ∀ Ψ : Flow ℝ X, (∀ t, ∃ g : isometricFlowClosure Φ hi, Ψ t = (fun x : X ↦ g • x)) →
        ∃! u : FunR, (∀ (e : Chart n X) z, z ∈ e.val.target →
          HasDerivAt (fun t ↦ e.val (Ψ t (e.val.symm z)))
            (Complex.I • hs.positive.chartGradient u e z) 0) ∧
          ∀ x, hs.positive.momentOperator f a u x = 0 := by
  let := hs.positive.toEMetricSpace
  obtain ⟨Φ, hi, -, hγ, hh, hc, -⟩ := hs.exists_isometric_rotated_gradient_flow
  refine ⟨Φ, hi, hc, fun Ψ hΨ ↦ ?_⟩
  simp_rw [← hs.positive.rotatedGradientCurveOn_flow_iff_zero]
  exact hs.existsUnique_moment_of_closure_flow Φ hi hγ hh Ψ hΨ

end Flow

section Closure
variable [EMetricSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a) (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t))
    (hγ : ∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hh : ∀ t, ContMDiff I I ω (Φ t)) (Ψ : Flow ℝ X)
    (hΨ : ∀ t, ∃ g : isometricFlowClosure Φ hi, Ψ t = (fun x : X ↦ g • x)) :
    ∃! u : FunR, (∀ x, hs.positive.IsRotatedGradientCurveOn u (fun t ↦ Ψ t x) univ) ∧
      ∀ x, hs.positive.momentOperator f a u x = 0 :=
  hs.existsUnique_moment_of_closure_flow Φ hi hγ hh Ψ hΨ

-- Recover the very same f as the normalized component for the soliton generator.
example (hs : IsKahlerRicciShrinker w f a) (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t))
    (hγ : ∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hh : ∀ t, ContMDiff I I ω (Φ t)) (hf : ∀ x, hs.positive.momentOperator f a f x = 0)
    (u : FunR) (hu : ∀ x, hs.positive.IsRotatedGradientCurveOn u (fun t ↦ Φ t x) univ)
    (hm : ∀ x, hs.positive.momentOperator f a u x = 0) : u = f := by
  have h := hs.existsUnique_moment_of_closure_flow Φ hi hγ hh Φ
    (fun t ↦ ⟨isometricFlowClosure.time Φ hi (Multiplicative.ofAdd t), rfl⟩)
  exact h.unique ⟨hu, hm⟩ ⟨hγ, hf⟩

end Closure

assert_no_sorry LeanGeometry.Kahler.IsSmoothChartField.exists_lieDerivative_form
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_drift_divergence
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.existsUnique_moment_of_generator
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.rotatedGradientCurveOn_flow_iff_zero
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.existsUnique_moment_of_flow
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.existsUnique_moment_of_flow_zero
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.existsUnique_moment_of_closure_flow

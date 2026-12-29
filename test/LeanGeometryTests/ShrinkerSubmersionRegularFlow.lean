module

import LeanGeometry.Geometry.Kahler.SubmersionRegularFlow
import Mathlib.Util.AssertNoSorry

/-! Exact interface tests for unique analytic flow descent. -/

open LeanGeometry.Kahler
open KAWA Function Set
open scoped ContDiff Manifold

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X]

example {Z : X → V(d)} (hh : ContMDiff I(n) I(d) ω Z)
    (hs : ∀ x, Surjective (mfderiv I(n) I(d) Z x)) (Ψ : Flow ℝ V(d)) :
    IsInvariant Ψ (regularValues n d Z id) := isInvariant_regularValues_id hh hs Ψ

example {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {Z : X → V(d)} (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hh : ContMDiff I(n) I(d) ω Z) (honto : Surjective Z) (c : Fin d → ℂ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) i =
        c i * Z (e.val.symm z) i) :
    ∃! Ψ : Flow ℝ V(d), (∀ t x, Z (Φ t x) = Ψ t (Z x)) ∧
      (∀ t y i, Ψ t y i = Complex.exp (c i * t) * y i) ∧
      ∀ t y, HasHolomorphicGerm id (Ψ t) y :=
  hw.existsUnique_diagonal_descended_flow Φ hγ hh honto c hwgt

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.existsUnique_diagonal_descended_flow
assert_no_sorry LeanGeometry.Kahler.isInvariant_regularValues_id

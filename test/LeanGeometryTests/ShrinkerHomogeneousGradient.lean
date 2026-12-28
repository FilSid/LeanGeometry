module

import LeanGeometry.Geometry.Kahler.HomogeneousGradient
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Function Set Topology
open scoped Manifold ContDiff

variable {n d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {π : X → Y} {p : Y → Fin d → ℂ}
local notation "V" => (Fin n → ℂ)

example (hw : IsPositiveForm w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hπ : IsQuotientMap π) (hp : Injective p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ ((p ∘ π) ∘ e.val.symm) z)
    (c : Fin d → ℂ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ ((p ∘ π) ∘ e.val.symm) z (hw.chartGradient f e z) i = c i * p (π (e.val.symm z)) i) :
    ∃! Ψ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ t y i, p (Ψ t y) i = Complex.exp (c i * t) * p y i) ∧
      (∀ t y, HasHolomorphicGerm p (Ψ t) y) ∧ ∀ k, IsInvariant Ψ (regularValues n k π p) := by
  exact hw.existsUnique_homogeneous_gradient_quotient Φ hγ hΦ hπ hp hh c hwgt

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.existsUnique_homogeneous_gradient_quotient

module

import LeanGeometry.Geometry.Kahler.ConeMetric
import Mathlib.Util.AssertNoSorry

/-! Check form homogeneity on the regular locus and the radial pullback
with arbitrary, possibly distinct, tangent vectors to the unit level. -/

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    (hw : IsPositiveForm w) {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} (Φ : Flow ℝ X)
    (hp : ddC n X f = w) (hen : ∀ x, hw.gradientSq f x = 2 * f x)
    (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)

local notation "V" => (Fin n → ℂ)

include hp hen hflow

example (t : ℝ) (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hx : Φ t (e.val.symm z) ∈ q.val.source)
    (hh : ContDiffAt ℂ 2 (q.val ∘ Φ t ∘ e.val.symm) z) :
    let F := q.val ∘ Φ t ∘ e.val.symm
    ∀ u v, w.val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v] =
      Real.exp (2 * t) * w.val e z ![u,v] := by
  have hc : Continuous (Φ t) := Φ.continuous continuous_const continuous_id
  exact (pullback_eq_smul_of_potential hp _ hc
    (fun x ↦ (hw.potential_flow Φ hen hflow).2 x t) e q hz hx hh).2

example (e q : Chart n X) {z : V} (hz : z ∈ e.val.target) (hunit : 2 * f (e.val.symm z) = 1)
    {r : ℝ} (hr : 0 < r) (hx : Φ (Real.log r) (e.val.symm z) ∈ q.val.source)
    (hh : ContDiffAt ℂ 2 (q.val ∘ Φ (Real.log r) ∘ e.val.symm) z)
    (ha : DifferentiableAt ℝ (fun p : ℝ × V ↦ q.val (Φ p.1 (e.val.symm p.2))) (Real.log r,z))
    (a b : ℝ) (u v : V) (hu : fderiv ℝ (f ∘ e.val.symm) z u = 0)
    (hv : fderiv ℝ (f ∘ e.val.symm) z v = 0) :
    let F := fun p : ℝ × V ↦ q.val (Φ (Real.log p.1) (e.val.symm p.2))
    let L := fderiv ℝ F (r,z)
    w.val q (F (r,z)) ![L (a,u), Complex.I • L (b,v)] =
      a * b + r ^ 2 * w.val e z ![u, Complex.I • v] :=
  hw.radial_metric Φ hp hen hflow e q hz hunit hr hx hh ha a b u v hu hv

assert_no_sorry LeanGeometry.Kahler.pullback_eq_smul_of_potential
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.radial_metric

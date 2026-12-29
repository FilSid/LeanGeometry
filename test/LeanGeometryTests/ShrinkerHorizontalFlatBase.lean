module

import LeanGeometry.Geometry.Kahler.HorizontalFlatBase
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Complex
open scoped ContDiff Manifold RealInnerProductSpace

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "T" => euclideanModelEquiv n
local notation "B" => euclideanModelEquiv d

example (hw : IsPositiveForm w)
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hp : ∀ x, p x = H (Z x))
    (e : Chart n X) {z} (hz : z ∈ e.val.target) (u v : V(n))
    (hu : ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ u = u) :
    let D := fderiv ℂ (Z ∘ e.val.symm) z
    w.val e z ![u, I • v] = localDDC H (Z (e.val.symm z)) ![D u, I • D v] :=
  hw.pairing_eq_levi_of_horizontal Z hh p H hH hp e hz u v hu

example (hw : IsPositiveForm w)
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hp : ∀ x, p x = H (Z x))
    (L : V(d) → X) (hL : ∀ z, Z (L z) = z)
    (ht : ∀ (e : Chart n X) t, L t ∈ e.val.source →
      let z := e.val (L t)
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      let J := fderiv ℂ (e.val ∘ L) t
      (∀ v, D (J v) = v) ∧ (∀ v, P *ᵥ J v = J v) ∧
      ∀ q : Chart n X, L 0 ∈ q.val.source → ∀ u v,
        w.val e z ![J u, J v] =
          w.val q (q.val (L 0)) ![fderiv ℂ (q.val ∘ L) 0 u, fderiv ℂ (q.val ∘ L) 0 v]) :
    ∃ A : V(d) ≃L[ℂ] V(d),
      (∀ z u v, localDDC H z ![u, I • v] = ⟪B (A u), B (A v)⟫) ∧
      ∀ z u, localDDC H z ![u, I • u] = ∑ i, ‖A u i‖ ^ 2 :=
  hw.exists_flat_coordinates_of_horizontal_section Z hh p H hH hp L hL ht

example (hw : IsPositiveForm w)
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hp : ∀ x, p x = H (Z x))
    (hsq : ∀ x, hw.gradientSq p x = 2 * p x)
    (hg : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let Q := hw.chartGradient p e z
      ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ Q = Q ∧
      fderiv ℂ (Z ∘ e.val.symm) z Q = Z (e.val.symm z))
    (A : V(d) → V(d)) (hA : ∀ z u, localDDC H z ![u, I • u] = ∑ i, ‖A u i‖ ^ 2)
    (x : X) : 2 * p x = ∑ i, ‖A (Z x) i‖ ^ 2 :=
  hw.two_mul_eq_norm_sq_of_horizontal_gradient Z hh p H hH hp hsq hg A hA x

assert_no_sorry IsPositiveForm.pairing_eq_levi_of_horizontal
assert_no_sorry IsPositiveForm.exists_flat_coordinates_of_horizontal_section
assert_no_sorry IsPositiveForm.two_mul_eq_norm_sq_of_horizontal_gradient

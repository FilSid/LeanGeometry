module

import LeanGeometry.Geometry.Kahler.HorizontalLeviSubmersion
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Complex Filter Matrix Set
open scoped ContDiff Manifold Topology

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (hw : IsPositiveForm w)
    (Z : X → V(d)) (ho : Function.Surjective Z)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (p : FunR) (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hp : ∀ x, p x = H (Z x))
    (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P)
    (hD : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      ∀ v, D (P *ᵥ v) = D v) :
    (∀ q v, v ≠ 0 → 0 < localDDC H q ![v, I • v]) ∧
    (∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      (∀ v, P *ᵥ v = 0 ↔ D v = 0) ∧ BijOn D (range P.mulVec) univ ∧
      ∀ u v, P *ᵥ u = u →
        w.val e z ![u, I • v] = localDDC H (Z (e.val.symm z)) ![D u, I • D v]) ∧
    ∀ (e : Chart n X) (y : E), S y ∈ e.val.target →
      ∀ {U W : E → E}, DifferentiableAt ℝ U y → DifferentiableAt ℝ W y →
      (∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
        S (U x) = S (U x)) →
      (∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
        S (W x) = S (W x)) →
      let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
      let L := fderiv ℝ W y (U y) - fderiv ℝ U y (W y)
      let D := chartRealCovDeriv w e W y (U y)
      P *ᵥ S L = S L ∧ P *ᵥ S D = S D :=
  hw.levi_submersion_of_projection Z ho hh hsub p H hH hp hP hD

assert_no_sorry IsPositiveForm.levi_submersion_of_projection

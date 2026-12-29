module

import LeanGeometry.Geometry.Kahler.HorizontalTranslationOrderedMetric
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
variable {n m d : ℕ}

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(m) N] [IsManifold 𝓘(ℂ, V(n)) ω X]
    {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (hw : IsPositiveForm w)
    (s : Fin d → FunR) (σ : Fin n ≃ Fin d ⊕ Fin m) (φ : X ≃ₜ V(d) × N)
    (hs : ∀ x i, ((φ x).1 i).re = s i x)
    (h : ∀ (e : Chart n X) (g : Chart m N) z, z ∈ e.val.target →
      (φ (e.val.symm z)).2 ∈ g.val.source →
      let Z := fun y ↦ (φ (e.val.symm y)).1
      let p := fun y ↦ g.val (φ (e.val.symm y)).2
      let P := fun u ↦ ∑ i, fderiv ℂ Z z u i • hw.chartGradient (s i) e z
      ContDiffAt ℂ ω Z z ∧ ContDiffAt ℂ ω p z ∧
      (∀ i, fderiv ℂ Z z (hw.chartGradient (s i) e z) = Pi.single i 1) ∧
      ∀ u v, b.val g (p z) ![fderiv ℂ p z u,fderiv ℂ p z v] =
        w.val e z ![u - P u,v - P v]) : IsHolomorphicProduct w b σ φ :=
  isHolomorphicProduct_of_vertical_pairing hw s σ φ hs h

assert_no_sorry LeanGeometry.Kahler.isHolomorphicProduct_of_vertical_pairing

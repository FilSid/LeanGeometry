module

import LeanGeometry.Geometry.Kahler.ProductScalar
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)

-- In particular the product predicate allows the compact endpoint k = 0.
example {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] (w : ↥(closedForms n X)) :
    IsHolomorphicProduct w w (Equiv.emptySum (Fin 0) (Fin n)).symm
      (Homeomorph.uniqueProd (Fin 0 → ℂ) X).symm := by
  intro e g z hz hg
  exact ⟨chart_change_contDiffAt e g hz hg, metricMatrix_change w e g hz hg⟩

-- Recover constancy on the whole second factor, with the original value.
example {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(m) N] [T2Space N] [CompactSpace N]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N]
    {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
    {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
    (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w) (hb : IsKahler b)
    {c : ℝ} (hc : ∀ x, hw.scalar x = c) (y : N) :
    scalarCurvature b hb y = c := by
  have hp : IsPositiveForm b := hb
  have hh := h.scalar_eq hw hp (φ.symm (0,y))
  rw [hc, φ.apply_symm_apply, hp.scalar_eq] at hh
  exact hh.symm

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.scalar
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.scalar_eq
assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.scalar_eq

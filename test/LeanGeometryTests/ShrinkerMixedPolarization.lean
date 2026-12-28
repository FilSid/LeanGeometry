module

import LeanGeometry.Bridges.Kahler.MixedPolarization
import LeanGeometry.Geometry.Kahler.RicciDensity
import Mathlib.Util.AssertNoSorry

/-! # Polarization of a diagonal identity on Kähler forms -/

open KAWA LeanGeometry.Kahler

example {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    (F : (Fin n → ↥(closedForms (n + 1) X)) →ₘₗ[ℝ] ℝ)
    (hs : ∀ A (σ : Equiv.Perm (Fin n)), F (A ∘ σ) = F A)
    (hdiag : ∀ a, IsPositiveForm a → F (fun _ ↦ a) = 0)
    {w : ↥(closedForms (n + 1) X)} (hw : IsPositiveForm w)
    (A : Fin n → ↥(closedForms (n + 1) X)) (hA : ∀ i, IsPositiveForm (w + A i)) : F A = 0 := by
  refine eq_zero_of_diagonal_translate IsPositiveForm ?_ F hs hdiag hw A hA
  exact fun a b ha hb e z hz v hv ↦ add_pos (ha e z hz v hv) (hb e z hz v hv)

assert_no_sorry LeanGeometry.Kahler.eq_zero_of_diagonal_translate

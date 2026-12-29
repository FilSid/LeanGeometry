module

import LeanGeometry.Geometry.Kahler.SubmersionRegular
import Mathlib.Util.AssertNoSorry

/-! Exact interface tests for the affine regular base and diagonal action. -/

open LeanGeometry.Kahler
open KAWA Function Set
open scoped ContDiff Manifold

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X]

example : regularBase (id : V(d) → V(d)) d = univ := regularBase_id_eq_univ

example {Z : X → V(d)} (hh : ContMDiff I(n) I(d) ω Z)
    (hs : ∀ x, Surjective (mfderiv I(n) I(d) Z x)) :
    regularValues n d Z id = univ := regularValues_id_eq_univ hh hs

example {Z : X → V(d)} (hh : ContMDiff I(n) I(d) ω Z)
    (hs : ∀ x, Surjective (mfderiv I(n) I(d) Z x)) (y : V(d)) :
    y ∈ regularValues n d Z id := by
  rw [regularValues_id_eq_univ hh hs]
  exact mem_univ _

example (c : Fin d → ℂ) (t : ℝ) (y : V(d)) :
    HasHolomorphicGerm id (diagonalFlow c t) y := diagonalFlow_hasHolomorphicGerm c t y

example {Z : X → V(d)} (Φ : Flow ℝ X) (c : Fin d → ℂ)
    (hd : ∀ x i, HasDerivAt (fun t ↦ Z (Φ t x) i) (c i * Z x i) 0) :
    ∀ t x, Z (Φ t x) = diagonalFlow c t (Z x) := diagonalFlow_equivariant Φ c hd

example {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {Z : X → V(d)} (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hh : ContMDiff I(n) I(d) ω Z) (c : Fin d → ℂ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) i =
        c i * Z (e.val.symm z) i) :
    ∀ t x, Z (Φ t x) = diagonalFlow c t (Z x) :=
  hw.diagonalFlow_equivariant_of_gradient Φ hγ hh c hwgt

assert_no_sorry LeanGeometry.Kahler.regularBase_id_eq_univ
assert_no_sorry LeanGeometry.Kahler.regularValues_id_eq_univ
assert_no_sorry LeanGeometry.Kahler.diagonalFlow_hasHolomorphicGerm
assert_no_sorry LeanGeometry.Kahler.diagonalFlow_equivariant
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.diagonalFlow_equivariant_of_gradient

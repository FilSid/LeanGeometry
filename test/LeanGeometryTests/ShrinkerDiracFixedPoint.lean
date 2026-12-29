module

import LeanGeometry.Bridges.Kahler.DiracFixedPoint
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped ContDiff Manifold

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [CompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ} {E : X ≃ₜ X}
    (hE : ContMDiff I(n) I(n) ω E)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ u v, w.val e z ![u, v] =
        w.val q (H z) ![fderiv ℂ H z u, fderiv ℂ H z v])

example [PreconnectedSpace X] (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w) : ∀ x, f (E x) = f x :=
  hw.potential_comp_eq_of_ricci_add_ddC_eq hRic hE hi

variable [T2Space X] [ConnectedSpace X]

example (hw : IsPositiveForm w) (ha : 0 < a) (hRic : hw.ricci + ddC n X f = a • w)
    (hp : 1 < orderOf E) (hEi : ContMDiff I(n) I(n) ω E.symm) (hf : ∀ x, f (E x) = f x) :
    ¬ (∀ i : ℕ, ¬ orderOf E ∣ i → ∀ x, (E ^ i) x ≠ x) :=
  hw.not_free_of_ricci_add_ddC_eq_of_preserves_potential ha hRic hp hE hEi hf hi

example (hw : IsPositiveForm w) (ha : 0 < a) (hRic : hw.ricci + ddC n X f = a • w)
    (hp : 1 < orderOf E) (hEi : ContMDiff I(n) I(n) ω E.symm) :
    ¬ (∀ i : ℕ, ¬ orderOf E ∣ i → ∀ x, (E ^ i) x ≠ x) :=
  hw.not_free_of_ricci_add_ddC_eq ha hRic hp hE hEi hi

assert_no_sorry IsPositiveForm.potential_comp_eq_of_ricci_add_ddC_eq
assert_no_sorry IsPositiveForm.not_free_of_ricci_add_ddC_eq_of_preserves_potential
assert_no_sorry IsPositiveForm.not_free_of_ricci_add_ddC_eq

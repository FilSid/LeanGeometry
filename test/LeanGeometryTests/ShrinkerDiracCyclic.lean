module

import LeanGeometry.Bridges.Kahler.DiracCyclic
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.PolySection
open scoped ContDiff Manifold

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    {E : X ≃ₜ X}

example [Nonempty X] (hp : 1 < orderOf E)
    (hfree : ∀ i : ℕ, ¬ orderOf E ∣ i → ∀ y, (E ^ i) y ≠ y)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a d, w.val e z ![a, d] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z d])
    (hd : DenseRange (gradeDirac hw f 0))
    (hrel : TotallyBounded {u : ↥(grade hw f 0) | ‖u‖ ≤ 1 ∧ ‖gradeDirac hw f 0 u‖ ≤ 1})
    (hcoer : ∃ C : ℝ, ∀ u, ∃ c : ℂ,
      ‖u - c • (⟨vacuum hw f, vacuum_mem_grade hw f⟩ : ↥(grade hw f 0))‖ ≤
        C * ‖gradeDirac hw f 0 u‖) : False :=
  false_of_free_action hw f hp hfree hE hEi hf hi hd hrel hcoer

assert_no_sorry false_of_free_action

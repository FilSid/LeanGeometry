module

import LeanGeometry.Bridges.Kahler.DiracCoercivity
import LeanGeometry.Bridges.Kahler.DiracCyclic
import Mathlib.Util.AssertNoSorry

open KAWA MeasureTheory LeanGeometry.Kahler LeanGeometry.Kahler.PolySection
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (ha : 0 ≤ a)
    (hRic : hw.ricci + ddC n X f = a • w) (u : PolySection hw f) :
    (∫ x, (u.barPair u x).re ∂hw.weightedVolume f) ≤ ‖dirac hw f u‖ ^ 2 :=
  integral_barPair_le_norm_sq_dirac_of_ricci_add_ddC_eq hw ha hRic u

example (hs : IsKahlerRicciShrinker w f a) (u : PolySection hs.positive f) :
    (∫ x, (u.barPair u x).re ∂hs.positive.weightedVolume f) ≤ ‖dirac hs.positive f u‖ ^ 2 :=
  integral_barPair_le_norm_sq_dirac hs u

example (hw : IsPositiveForm w) (ha : 0 < a)
    (hRic : hw.ricci + ddC n X f = a • w) (u : PolySection hw f)
    (hu : ∀ x, u.scalar x = 0) :
    ‖u‖ ≤ (Real.sqrt a)⁻¹ * ‖dirac hw f u‖ :=
  norm_le_of_scalar_eq_zero_of_ricci_add_ddC_eq hw ha hRic u hu

example (hs : IsKahlerRicciShrinker w f a) (u : PolySection hs.positive f)
    (hu : ∀ x, u.scalar x = 0) :
    ‖u‖ ≤ (Real.sqrt a)⁻¹ * ‖dirac hs.positive f u‖ := norm_le_of_scalar_eq_zero hs u hu

example (hw : IsPositiveForm w) (ha : 0 < a)
    (hRic : hw.ricci + ddC n X f = a • w) (u : ↥(grade hw f 1)) :
    ‖u‖ ≤ (Real.sqrt a)⁻¹ * ‖gradeDirac hw f 1 u‖ :=
  odd_coercivity_of_ricci_add_ddC_eq hw ha hRic u

example (hs : IsKahlerRicciShrinker w f a) (u : ↥(grade hs.positive f 1)) :
    ‖u‖ ≤ (Real.sqrt a)⁻¹ * ‖gradeDirac hs.positive f 1 u‖ :=
  odd_coercivity hs u

variable [PreconnectedSpace X]

example (hw : IsPositiveForm w) (ha : 0 < a)
    (hRic : hw.ricci + ddC n X f = a • w) (u : PolySection hw f) :
    ∃ c : ℂ, ‖u - c • vacuum hw f‖ ≤ (Real.sqrt a)⁻¹ * ‖dirac hw f u‖ :=
  exists_norm_sub_vacuum_le_of_ricci_add_ddC_eq hw ha hRic u

example (hs : IsKahlerRicciShrinker w f a) (u : PolySection hs.positive f) :
    ∃ c : ℂ, ‖u - c • vacuum hs.positive f‖ ≤ (Real.sqrt a)⁻¹ * ‖dirac hs.positive f u‖ :=
  exists_norm_sub_vacuum_le hs u

example (hw : IsPositiveForm w) (ha : 0 < a)
    (hRic : hw.ricci + ddC n X f = a • w) :
    ∃ C : ℝ, ∀ u, ∃ c : ℂ,
      ‖u - c • (⟨vacuum hw f, vacuum_mem_grade hw f⟩ :
        ↥(grade hw f 0))‖ ≤ C * ‖gradeDirac hw f 0 u‖ :=
  exists_even_coercivity_of_ricci_add_ddC_eq hw ha hRic

example (hs : IsKahlerRicciShrinker w f a) :
    ∃ C : ℝ, ∀ u, ∃ c : ℂ,
      ‖u - c • (⟨vacuum hs.positive f, vacuum_mem_grade hs.positive f⟩ :
        ↥(grade hs.positive f 0))‖ ≤ C * ‖gradeDirac hs.positive f 0 u‖ :=
  exists_even_coercivity hs

-- This is the coercivity hypothesis used in the cyclic obstruction.
example [Nonempty X] (hs : IsKahlerRicciShrinker w f a) {E : X ≃ₜ X}
    (hp : 1 < orderOf E)
    (hfree : ∀ i : ℕ, ¬ orderOf E ∣ i → ∀ y, (E ^ i) y ≠ y)
    (hE : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω E)
    (hEi : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω E.symm)
    (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a d, w.val e z ![a, d] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z d])
    (hd : DenseRange (gradeDirac hs.positive f 0))
    (hrel : TotallyBounded {u : ↥(grade hs.positive f 0) |
      ‖u‖ ≤ 1 ∧ ‖gradeDirac hs.positive f 0 u‖ ≤ 1}) : False :=
  false_of_free_action hs.positive f hp hfree hE hEi hf hi hd hrel (exists_even_coercivity hs)

assert_no_sorry integral_barPair_le_norm_sq_dirac
assert_no_sorry norm_le_of_scalar_eq_zero
assert_no_sorry odd_coercivity
assert_no_sorry exists_norm_sub_vacuum_le
assert_no_sorry exists_even_coercivity

assert_no_sorry PolySection.integral_barPair_le_norm_sq_dirac_of_ricci_add_ddC_eq
assert_no_sorry PolySection.norm_le_of_scalar_eq_zero_of_ricci_add_ddC_eq
assert_no_sorry PolySection.odd_coercivity_of_ricci_add_ddC_eq
assert_no_sorry PolySection.exists_norm_sub_vacuum_le_of_ricci_add_ddC_eq
assert_no_sorry PolySection.exists_even_coercivity_of_ricci_add_ddC_eq

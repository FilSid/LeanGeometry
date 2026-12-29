module

import LeanGeometry.Geometry.Kahler.DiracPullbackOperator
import Mathlib.Util.AssertNoSorry

open KAWA Matrix LeanGeometry.Exterior LeanGeometry.Kahler LeanGeometry.Kahler.PolySection
open scoped ContDiff Manifold

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
local notation "FunC(" n "," X ")" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℂ), ℂ⟯

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {w : ↥(closedForms n X)} {hw : IsPositiveForm w}
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {E : X ≃ₜ X}

example (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm) :
    pullback hw f E hE hEi (vacuum hw f) = vacuum hw f :=
  pullback_vacuum hw f hE hEi

example (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    {h k : FunC(n, X)} (hk : ∀ x, k x = h (E x)) (u : PolySection hw f) :
    pullback hw f E hE hEi (multiplier hw f h u) =
      multiplier hw f k (pullback hw f E hE hEi u) :=
  pullback_multiplier hE hEi hk u

example (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a b, w.val e z ![a, b] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z b])
    (u v : PolySection hw f) (x : X) :
    (pullback hw f E hE hEi u).pair (pullback hw f E hE hEi v) x = u.pair v (E x) :=
  pair_pullback hE hEi hi u v x

example (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a b, w.val e z ![a, b] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z b])
    (u : PolySection hw f) :
    pullback hw f E hE hEi (dirac hw f u) = dirac hw f (pullback hw f E hE hEi u) :=
  pullback_dirac hE hEi hf hi u

example (b : ℕ) (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a b, w.val e z ![a, b] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z b])
    (u : ↥(grade hw f b)) :
    pullbackGrade hw f ((b + 1) % 2) E hE hEi (gradeDirac hw f b u) =
      gradeDirac hw f b (pullbackGrade hw f b E hE hEi u) :=
  pullbackGrade_gradeDirac b hE hEi hf hi u

assert_no_sorry pullback_vacuum
assert_no_sorry pullback_multiplier
assert_no_sorry pair_pullback
assert_no_sorry pullback_dirac
assert_no_sorry pullbackGrade_gradeDirac

module

import LeanGeometry.Bridges.Kahler.DiracPullbackNorm
import Mathlib.Util.AssertNoSorry

noncomputable section
open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.PolySection
open scoped ContDiff Manifold InnerProductSpace

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯}
    (b : ℕ) {E : X ≃ₜ X}
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a d, w.val e z ![a, d] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z d])

include hf hi in
example (u v : PolySection hw f) :
    ⟪pullback hw f E hE hEi u, pullback hw f E hE hEi v⟫_ℂ = ⟪u, v⟫_ℂ :=
  inner_pullback hE hEi hf hi u v

include hf hi in
example (u : PolySection hw f) : ‖pullback hw f E hE hEi u‖ = ‖u‖ :=
  norm_pullback hE hEi hf hi u

include hf hi in
example (u : ↥(grade hw f b)) : ‖pullbackGrade hw f b E hE hEi u‖ = ‖u‖ :=
  norm_pullbackGrade b hE hEi hf hi u

example : PolySection hw f →L[ℂ] PolySection hw f :=
  pullbackCLM hw f E hE hEi hf hi

example : ↥(grade hw f b) →L[ℂ] ↥(grade hw f b) :=
  gradePullback hw f b E hE hEi hf hi

example (u : PolySection hw f) :
    pullbackCLM hw f E hE hEi hf hi u = pullback hw f E hE hEi u :=
  pullbackCLM_apply hE hEi hf hi u

example (u : ↥(grade hw f b)) :
    gradePullback hw f b E hE hEi hf hi u = pullbackGrade hw f b E hE hEi u :=
  gradePullback_apply b hE hEi hf hi u

example (p : ℕ) (u : ↥(grade hw f b)) :
    (gradePullback hw f b E hE hEi hf hi ^ p) u = (pullbackGrade hw f b E hE hEi ^ p) u :=
  gradePullback_pow_apply b hE hEi hf hi p u

example {p : ℕ} (hp : E ^ p = 1) : gradePullback hw f b E hE hEi hf hi ^ p = 1 :=
  gradePullback_pow_eq_one hw f b hE hEi hf hi hp

assert_no_sorry inner_pullback
assert_no_sorry norm_pullback
assert_no_sorry norm_pullbackGrade
assert_no_sorry pullbackCLM
assert_no_sorry gradePullback
assert_no_sorry pullbackCLM_apply
assert_no_sorry gradePullback_apply
assert_no_sorry gradePullback_pow_apply
assert_no_sorry gradePullback_pow_eq_one

end

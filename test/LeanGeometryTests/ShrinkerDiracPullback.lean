module

import LeanGeometry.Geometry.Kahler.DiracPullback
import Mathlib.Util.AssertNoSorry

open KAWA Matrix LeanGeometry.Exterior LeanGeometry.Kahler LeanGeometry.Kahler.PolySection
open scoped ContDiff Manifold

noncomputable section

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {w : ↥(closedForms n X)} {hw : IsPositiveForm w}
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {E D : X ≃ₜ X} {z : V(n)}

example (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (E : X ≃ₜ X) (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm) :
    Module.End ℂ (PolySection hw f) :=
  pullback hw f E hE hEi

example (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) (u : PolySection hw f) (e q : Chart n X)
    (hz : z ∈ e.val.target) (hq : E (e.val.symm z) ∈ q.val.source) :
    let y := q.val (E (e.val.symm z))
    let K := LinearMap.toMatrix' (fderiv ℂ (e.val ∘ E.symm ∘ q.val.symm) y).toLinearMap
    (pullback hw f E hE hEi u).coeff e z = lift K *ᵥ u.coeff q y :=
  pullback_coeff hE hEi u e q hz hq

example (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) (u : PolySection hw f) (e q : Chart n X)
    (hz : z ∈ e.val.target) (hq : E (e.val.symm z) ∈ q.val.source) :
    let H := q.val ∘ E ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ H z).toLinearMap
    lift J *ᵥ (pullback hw f E hE hEi u).coeff e z = u.coeff q (H z) :=
  lift_mulVec_pullback_coeff hE hEi u e q hz hq

example (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) :
    pullback hw f 1 contMDiff_id contMDiff_id = 1 :=
  pullback_one hw f

example (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hD : ContMDiff I(n) I(n) ω D) (hDi : ContMDiff I(n) I(n) ω D.symm) :
    pullback hw f (E * D) (hE.comp hD) (hDi.comp hEi) =
      pullback hw f D hD hDi * pullback hw f E hE hEi :=
  pullback_mul hw f hE hEi hD hDi

example (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm) (p : ℕ)
    (hp : ContMDiff I(n) I(n) ω (E ^ p)) (hpi : ContMDiff I(n) I(n) ω (E ^ p).symm) :
    pullback hw f E hE hEi ^ p = pullback hw f (E ^ p) hp hpi :=
  pullback_pow hw f hE hEi p hp hpi

example (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm) {p : ℕ}
    (hp : E ^ p = 1) : pullback hw f E hE hEi ^ p = 1 :=
  pullback_pow_eq_one hw f hE hEi hp

example (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) {b : ℕ} {u : PolySection hw f}
    (hu : u ∈ grade hw f b) : pullback hw f E hE hEi u ∈ grade hw f b :=
  pullback_mem_grade hE hEi hu

example (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (b : ℕ) (E : X ≃ₜ X) (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm) :
    Module.End ℂ ↥(grade hw f b) :=
  pullbackGrade hw f b E hE hEi

example (b : ℕ) (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) (u : ↥(grade hw f b)) :
    (pullbackGrade hw f b E hE hEi u).val = pullback hw f E hE hEi u.val :=
  pullbackGrade_apply b hE hEi u

example (b : ℕ) (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) (p : ℕ) (u : ↥(grade hw f b)) :
    ((pullbackGrade hw f b E hE hEi ^ p) u).val = (pullback hw f E hE hEi ^ p) u.val :=
  pullbackGrade_pow_apply b hE hEi p u

example (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (b : ℕ) (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm) {p : ℕ}
    (hp : E ^ p = 1) : pullbackGrade hw f b E hE hEi ^ p = 1 :=
  pullbackGrade_pow_eq_one hw f b hE hEi hp

assert_no_sorry pullback
assert_no_sorry pullback_coeff
assert_no_sorry lift_mulVec_pullback_coeff
assert_no_sorry pullback_one
assert_no_sorry pullback_mul
assert_no_sorry pullback_pow
assert_no_sorry pullback_pow_eq_one
assert_no_sorry pullback_mem_grade
assert_no_sorry pullbackGrade
assert_no_sorry pullbackGrade_apply
assert_no_sorry pullbackGrade_pow_apply
assert_no_sorry pullbackGrade_pow_eq_one

end

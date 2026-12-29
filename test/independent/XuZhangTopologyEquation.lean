import LeanGeometry.Bridges.Kahler.DiracFixedPoint
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA IsManifold
open scoped ContDiff Manifold

namespace TopologyEquationReviewer

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯}
    {a : ℝ} {E : X ≃ₜ X}

private theorem in_coordinates (hol : ContMDiff I(n) I(n) ω E) (e q : Chart n X) {z : V(n)}
    (hz : z ∈ e.val.target) (hy : E (e.val.symm z) ∈ q.val.source) :
    ContDiffAt ℂ ω (q.val ∘ E ∘ e.val.symm) z := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact (contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas (I := I(n)) (n := ω)
    q.property) hy).comp z ((hol _).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas (I := I(n)) (n := ω)
        e.property) hz))

omit [IsManifold I(n) ω X] in
private theorem finite_inverse (hol : ContMDiff I(n) I(n) ω E) (ho : 1 < orderOf E) :
    ContMDiff I(n) I(n) ω E.symm := by
  have hp : ∀ i : ℕ, ContMDiff I(n) I(n) ω (E ^ i) := by
    intro i
    induction i with
    | zero => rw [pow_zero]; exact contMDiff_id
    | succ i ih => rw [pow_succ]; exact ih.comp hol
  have hi : E.symm = E ^ (orderOf E - 1) := by
    apply mul_right_cancel (b := E)
    change E⁻¹ * E = _
    rw [inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel ho.le, pow_orderOf_eq_one]
  rw [hi]
  exact hp _

section Action

variable [CompactSpace X]
variable (hw : IsPositiveForm w) (he : hw.ricci + ddC n X f = a • w)
    (hol : ContMDiff I(n) I(n) ω E)
    (iso : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      ∀ u v, w.val e z ![u, v] =
        let H := q.val ∘ E ∘ e.val.symm
        w.val q (H z) ![fderiv ℂ H z u, fderiv ℂ H z v])
include hw he hol iso

theorem potential_invariant [PreconnectedSpace X] : f ∘ E = (f : X → ℝ) :=
  funext (hw.potential_comp_eq_of_ricci_add_ddC_eq he hol fun e q z hz hy ↦
    ⟨in_coordinates hol e q hz hy, iso e q z hz hy⟩)

variable [T2Space X] [ConnectedSpace X]

theorem finite_action (ha : 0 < a) (ho : 1 < orderOf E) :
    (∀ x, f (E x) = f x) ∧ ∃ (i : ℕ) (x : X), 0 < i ∧ i < orderOf E ∧ (E ^ i) x = x := by
  refine ⟨congrFun (potential_invariant hw he hol iso), ?_⟩
  by_contra h
  refine hw.not_free_of_ricci_add_ddC_eq ha he ho hol (finite_inverse hol ho)
    (fun e q z hz hy ↦ ⟨in_coordinates hol e q hz hy, iso e q z hz hy⟩) ?_
  intro i hne x hfix
  exact h ⟨i % orderOf E, x, Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hne),
    Nat.mod_lt _ (lt_trans Nat.zero_lt_one ho), by rw [pow_mod_orderOf, hfix]⟩

theorem prime_action (ha : 0 < a) (hp : Nat.Prime (orderOf E)) :
    (∀ x, f (E x) = f x) ∧ ∃ x : X, E x = x := by
  obtain ⟨hinv, i, x, hpos, hlt, hfix⟩ := finite_action hw he hol iso ha hp.one_lt
  have hne : ¬ orderOf E ∣ i := fun h ↦ hlt.not_ge (Nat.le_of_dvd hpos h)
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (hp.coprime_iff_not_dvd.mpr hne).symm
  have hall (k : ℕ) : ((E ^ i) ^ k) x = x := by
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih => rw [pow_succ, Homeomorph.mul_apply, hfix, ih]
  exact ⟨hinv, x, by rw [← hm]; exact hall m⟩

end Action

assert_no_sorry IsPositiveForm.potential_comp_eq_of_ricci_add_ddC_eq
assert_no_sorry IsPositiveForm.not_free_of_ricci_add_ddC_eq_of_preserves_potential
assert_no_sorry IsPositiveForm.not_free_of_ricci_add_ddC_eq
assert_no_sorry potential_invariant
assert_no_sorry finite_action
assert_no_sorry prime_action
#print axioms IsPositiveForm.potential_comp_eq_of_ricci_add_ddC_eq
#print axioms IsPositiveForm.not_free_of_ricci_add_ddC_eq_of_preserves_potential
#print axioms IsPositiveForm.not_free_of_ricci_add_ddC_eq
#print axioms potential_invariant
#print axioms finite_action
#print axioms prime_action
end TopologyEquationReviewer

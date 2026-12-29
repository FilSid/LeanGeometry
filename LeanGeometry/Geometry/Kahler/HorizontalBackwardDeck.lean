module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardInvariant
public import LeanGeometry.Geometry.Kahler.HorizontalZeroFiber
public import Mathlib.GroupTheory.OrderOfElement
import LeanGeometry.Geometry.Kahler.HorizontalTranslationRestriction
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Deck transformations on the compact factor

Preservation of the rescaled potential guarantees that its zero fiber
is invariant, even when the deck transformation rotates the Euclidean
coordinates. The restricted action has the same order, preserves the
restricted potential and the induced Kähler form, and remains free.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
local notation "N(" Z ")" => {x // Z x = 0}
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n m d : ℕ} {X : Type*} [TopologicalSpace X]

private theorem exists_restriction {S : X → Prop} [Nonempty {x // S x}]
    (D : X ≃ₜ X) (hS : ∀ x, S x ↔ S (D x))
    (hfree : ∀ i : ℕ, ¬ orderOf D ∣ i → ∀ x, (D ^ i) x ≠ x) :
    ∃ E : {x // S x} ≃ₜ {x // S x}, (∀ i : ℕ, ∀ y, ((E ^ i) y).val = (D ^ i) y.val) ∧
      orderOf E = orderOf D ∧ ∀ i : ℕ, ¬ orderOf E ∣ i → ∀ y, (E ^ i) y ≠ y := by
  let E := D.subtype hS
  have he (i : ℕ) (y : {x // S x}) : ((E ^ i) y).val = (D ^ i) y.val := by
    induction i with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, ← ih]
      rfl
  have ho : orderOf E = orderOf D := by
    apply Nat.dvd_antisymm
    · apply orderOf_dvd_iff_pow_eq_one.mpr
      apply Homeomorph.ext
      intro y
      apply Subtype.ext
      rw [he, pow_orderOf_eq_one]
      rfl
    · by_contra hn
      obtain ⟨y⟩ := (inferInstance : Nonempty {x // S x})
      apply hfree _ hn y.val
      rw [← he, pow_orderOf_eq_one]
      rfl
  refine ⟨E,he,ho,fun i hi y hy ↦ hfree i (ho ▸ hi) y.val ?_⟩
  rw [← he, hy]

private theorem symm_pow_eq_pow {Y : Type*} [TopologicalSpace Y] (E : Y ≃ₜ Y)
    (hp : Nat.Prime (orderOf E)) (i : ℕ) : (E ^ i).symm = E ^ (orderOf E * i - i) := by
  change (E ^ i)⁻¹ = _
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, Nat.add_sub_of_le (Nat.le_mul_of_pos_left i hp.pos), pow_mul,
    pow_orderOf_eq_one, one_pow]

/-- Restriction of a free prime-order holomorphic isometric symmetry to
the nonempty central fiber. All powers preserve both the restricted
potential and the induced Kähler form. -/
theorem IsPositiveForm.exists_zero_fiber_deck
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T2Space X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {a c : ℝ} {G : X → ℝ} (hlim : TendstoLocallyUniformly
      (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + c)) G atTop)
    (ha : a ≠ 0) {Z : X → V(d)} (hn : ∀ x, 2 * G x = a * ∑ i, ‖Z x i‖ ^ 2)
    [Nonempty N(Z)] [ChartedSpace V(m) N(Z)] [IsManifold I(m) ω N(Z)]
    {P : V(n) ≃L[ℂ] (V(d) × V(m))} {b : ↥(closedForms m N(Z))}
    (A : Chart m N(Z) → OpenPartialHomeomorph X V(n))
    (hA : ∀ g, IsFiberSlice Z 0 P (A g) g.val)
    (hpair : ∀ (g : Chart m N(Z)) (q : Chart n X) (v : V(m)),
      v ∈ g.val.target → (g.val.symm v).val ∈ q.val.source →
      ∀ u t, b.val g v ![u,t] = w.val q (q.val (g.val.symm v).val)
        ![fderiv ℂ (fun y ↦ q.val (g.val.symm y).val) v u,
          fderiv ℂ (fun y ↦ q.val (g.val.symm y).val) v t])
    (D : X ≃ₜ X) (hprime : Nat.Prime (orderOf D))
    (hfree : ∀ i : ℕ, ¬ orderOf D ∣ i → ∀ x, (D ^ i) x ≠ x)
    (hf : ∀ (i : ℕ) x, f ((D ^ i) x) = f x)
    (hm : ∀ i : ℕ, ContMDiff I(n) I(n) ω (D ^ i))
    (hi : ∀ (i : ℕ) (e q : Chart n X) z, z ∈ e.val.target →
      (D ^ i) (e.val.symm z) ∈ q.val.source →
      let F := q.val ∘ (D ^ i) ∘ e.val.symm
      ContDiffAt ℂ ω F z ∧ ∀ u v, w.val e z ![u,v] =
        w.val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v]) :
    ∃ E : N(Z) ≃ₜ N(Z),
      (∀ i : ℕ, ∀ y, ((E ^ i) y).val = (D ^ i) y.val) ∧
      orderOf E = orderOf D ∧ Nat.Prime (orderOf E) ∧
      (∀ i : ℕ, ¬ orderOf E ∣ i → ∀ y, (E ^ i) y ≠ y) ∧
      (∀ (i : ℕ) y, f ((E ^ i) y).val = f y.val) ∧
      (∀ i : ℕ, ContMDiff I(m) I(m) ω (E ^ i) ∧ ContMDiff I(m) I(m) ω (E ^ i).symm) ∧
      ∀ (i : ℕ) (e q : Chart m N(Z)) z, z ∈ e.val.target →
        (E ^ i) (e.val.symm z) ∈ q.val.source →
        let F := q.val ∘ (E ^ i) ∘ e.val.symm
        ContDiffAt ℂ ω F z ∧ ∀ u v, b.val e z ![u,v] =
          b.val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v] := by
  have hg := (hw.rescaled_limit_eq_of_isometry f Φ hγ hlim (D ^ 1) (hf 1) (hi 1)).2
  rw [pow_one] at hg
  have hs (x : X) : Z x = 0 ↔ Z (D x) = 0 := by
    have he : ∑ i, ‖Z x i‖ ^ 2 = ∑ i, ‖Z (D x) i‖ ^ 2 :=
      mul_left_cancel₀ ha (by rw [← hn, ← hn, hg])
    have hzero (u : V(d)) : u = 0 ↔ ∑ i, ‖u i‖ ^ 2 = 0 := by
      rw [Finset.sum_sq_eq_zero_iff]
      simp only [funext_iff, Pi.zero_apply, Finset.mem_univ, forall_const, norm_eq_zero]
    rw [hzero, hzero, he]
  obtain ⟨E,he,ho,hfreeE⟩ := exists_restriction (S := fun x ↦ Z x = 0) D hs hfree
  have hp : Nat.Prime (orderOf E) := ho.symm ▸ hprime
  have hE (i : ℕ) : ContMDiff I(m) I(m) ω (E ^ i) := by
    apply contMDiff_zero_fiber_lift A hA
    rw [show Subtype.val ∘ (E ^ i) = (D ^ i) ∘ Subtype.val from funext (he i)]
    exact (hm i).comp (contMDiff_zero_fiber_inclusion A hA)
  refine ⟨E,he,ho,hp,hfreeE,?_,fun i ↦ ⟨hE i,?_⟩,?_⟩
  · intro i y
    rw [he,hf]
  · rw [symm_pow_eq_pow E hp i]
    exact hE _
  · exact fun i ↦ isometry_zero_fiber_of_isometry A hA hpair ⇑(D ^ i) ⇑(E ^ i)
      (he i) (hE i) (hi i)

end LeanGeometry.Kahler

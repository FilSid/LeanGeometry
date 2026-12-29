module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardDeck
import Mathlib.Util.AssertNoSorry

/-! Free holomorphic isometries restrict to the same order on the nonempty zero fiber. -/

open LeanGeometry.Kahler
open KAWA Filter Set
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
local notation "N(" Z ")" => {x // Z x = 0}
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n m d : ℕ} {X : Type*} [TopologicalSpace X]

example    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T2Space X]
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
          b.val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v] :=
  hw.exists_zero_fiber_deck f Φ hγ hlim ha hn A hA hpair D hprime hfree hf hm hi

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_zero_fiber_deck

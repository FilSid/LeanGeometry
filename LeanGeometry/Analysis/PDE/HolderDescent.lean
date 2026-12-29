module

public import LeanGeometry.Analysis.PDE.HolderLog
import all LeanGeometry.Analysis.PDE.HolderLog

/-!
# Descent of strict derivatives through overlapping charts

A quantity may have a formula in each chart without having global matrix
coefficients. If its *values* agree on overlaps in a neighborhood of the
base input, its strict derivative also descends, with the same error bound.
-/

public section
namespace LeanGeometry.holderGraph
open Filter
open scoped Topology

variable {P Q X : Type*} {a b : Q → P} {d : Q → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {π : P → X} (hπ : Function.Surjective π)
local notation "G" => (holderGraph a b d)
local notation "H" => (holderGraph (π ∘ a) (π ∘ b) d)

include hπ in
private theorem norm_down (u : G) (v : H) (h : ∀ p, v.val.1 (π p) = u.val.1 p) :
    ‖v‖ ≤ ‖u‖ := by
  have hu := (norm_le_iff u (norm_nonneg _)).mp le_rfl
  apply (norm_le_iff v (norm_nonneg _)).mpr
  constructor
  · intro x
    obtain ⟨p,rfl⟩ := hπ x
    rw [h]
    exact hu.1 p
  · intro q
    simp only [Function.comp_apply,h]
    exact hu.2 q

include hπ in
private theorem descend (u : G) (h : ∀ p q, π p = π q → u.val.1 p = u.val.1 q) :
    ∃ v : H, ∀ p, v.val.1 (π p) = u.val.1 p := by
  choose σ hσ using hπ
  let f := fun x ↦ u.val.1 (σ x)
  have he (p : P) : f (π p) = u.val.1 p := h _ _ (hσ _)
  have hu := (norm_le_iff u (norm_nonneg _)).mp le_rfl
  obtain ⟨v,hv⟩ := exists_of_bound (a := π ∘ a) (b := π ∘ b) (d := d) f
    (fun x ↦ hu.1 (σ x)) (fun q ↦ by simp only [Function.comp_apply,he]; exact hu.2 q)
  exact ⟨v,fun p ↦ (hv _).trans (he p)⟩

private theorem derivative_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : E → Y} {D : E →L[ℝ] Y} {x : E} (hd : HasStrictFDerivAt F D x)
    (L R : Y →L[ℝ] ℝ) (h : ∀ᶠ y in 𝓝 x, L (F y) = R (F y)) (w : E) :
    L (D w) = R (D w) := by
  have hp := L.hasFDerivAt.comp x hd.hasFDerivAt
  have hq := R.hasFDerivAt.comp x hd.hasFDerivAt
  exact DFunLike.congr_fun (hp.unique (hq.congr_of_eventuallyEq h)) w

include hπ in
/-- Descent through the map from disjoint coordinate cylinders to their union.
The pair indices, weights and constants are unchanged. -/
theorem exists_strict_descent {F : E → G} {D : E →L[ℝ] G} {x : E}
    (hd : HasStrictFDerivAt F D x)
    (hc : ∀ᶠ y in 𝓝 x, ∀ p q, π p = π q → (F y).val.1 p = (F y).val.1 q) :
    ∃ (f : E → H) (L : E →L[ℝ] H), HasStrictFDerivAt f L x ∧
      (∀ w p, (L w).val.1 (π p) = (D w).val.1 p) ∧
      ∀ᶠ y in 𝓝 x, ∀ p, (f y).val.1 (π p) = (F y).val.1 p := by
  have hs (w : E) : ∃ v : H, ∀ p, v.val.1 (π p) = (D w).val.1 p := by
    apply descend hπ
    intro p q he
    exact derivative_eq hd (evaluate p) (evaluate q) (hc.mono fun _ h ↦ h p q he) w
  choose L hL using hs
  let R : E →ₗ[ℝ] H :=
    { toFun := L
      map_add' := by
        intro u v
        apply ext
        intro z
        obtain ⟨p,rfl⟩ := hπ z
        change (L (u+v)).val.1 (π p) = (L u).val.1 (π p) + (L v).val.1 (π p)
        rw [hL,hL,hL,map_add]
        rfl
      map_smul' := by
        intro c u
        apply ext
        intro z
        obtain ⟨p,rfl⟩ := hπ z
        change (L (c • u)).val.1 (π p) = c * (L u).val.1 (π p)
        rw [hL,hL,map_smul]
        rfl }
  let T := R.mkContinuous ‖D‖ fun w ↦
    (norm_down hπ (D w) (L w) (hL w)).trans (D.le_opNorm w)
  have ha (y : E) : ∃ v : H, (∀ p q, π p = π q → (F y).val.1 p = (F y).val.1 q) →
      ∀ p, v.val.1 (π p) = (F y).val.1 p := by
    by_cases h : ∀ p q, π p = π q → (F y).val.1 p = (F y).val.1 q
    · obtain ⟨v,hv⟩ := descend hπ (F y) h
      exact ⟨v, fun _ ↦ hv⟩
    exact ⟨0,fun hh ↦ False.elim (h hh)⟩
  choose f hf using ha
  have hm := hc.mono fun y h ↦ hf y h
  refine ⟨f,T,?_,hL,hm⟩
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hd ⊢
  intro ε hε
  have h₁ : Tendsto Prod.fst (𝓝 (x,x)) (𝓝 x) := continuousAt_fst
  have h₂ : Tendsto Prod.snd (𝓝 (x,x)) (𝓝 x) := continuousAt_snd
  filter_upwards [hd hε, h₁.eventually hm, h₂.eventually hm] with y hy ha hb
  refine le_trans (norm_down hπ _ _ ?_) hy
  intro p
  change (f y.1).val.1 (π p) - (f y.2).val.1 (π p) - (L (y.1-y.2)).val.1 (π p) = _
  rw [ha p,hb p,hL]
  rfl

end LeanGeometry.holderGraph

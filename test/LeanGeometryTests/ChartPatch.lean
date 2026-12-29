module

import LeanGeometry.KahlerRicciFlow.ChartPatch
import LeanGeometry.Analysis.PDE.ParabolicExtension
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry Filter
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => Fin n → ℂ

example {α C : ℝ} (hα : 0 < α) (hl : α ≤ 1) (hC : 0 ≤ C)
    (a b : Chart n X) {K : Set V} (hk : IsCompact K) (hb : K ⊆ b.val.target)
    (ρ : X → ℝ) (hs : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ ρ) (ht : tsupport ρ ⊆ a.val.source) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u : V × ℝ → ℝ, (∀ p, ‖u p‖ ≤ C) →
      (∀ p q, ‖u p - u q‖ ≤ C * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) →
      ∀ z ∈ K, ∀ y ∈ K, ∀ t r : ℝ,
        ‖ρ (b.val.symm z) * u (a.val (b.val.symm z),t) -
          ρ (b.val.symm y) * u (a.val (b.val.symm y),r)‖ ≤
            L * (dist z y ^ 2 + |t - r|) ^ (α / 2) :=
  exists_chartPatch_bound hα hl hC a b hk hb ρ hs ht

-- A single constant in the test chart works for all smooth approximants.
example {α C : ℝ} (hα : 0 < α) (hl : α ≤ 1) (hC : 0 ≤ C)
    (a b : Chart n X) {K : Set V} (hk : IsCompact K) (hb : K ⊆ b.val.target)
    (ρ : X → ℝ) (hs : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ ρ) (ht : tsupport ρ ⊆ a.val.source)
    (s : Set (V × ℝ)) (f : ↥s → ℝ) (hf : ∀ p, ‖f p‖ ≤ C)
    (hd : ∀ p q, ‖f p - f q‖ ≤ C * (dist p.val.1 q.val.1 ^ 2 +
      |p.val.2 - q.val.2|) ^ (α / 2)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ u : ℕ → V × ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (u j)) ∧
      TendstoUniformly (fun j (p : ↥s) ↦ u j p.val) f atTop ∧
      ∀ j, ∀ z ∈ K, ∀ y ∈ K, ∀ t r : ℝ,
        ‖ρ (b.val.symm z) * u j (a.val (b.val.symm z),t) -
          ρ (b.val.symm y) * u j (a.val (b.val.symm y),r)‖ ≤
            L * (dist z y ^ 2 + |t - r|) ^ (α / 2) := by
  obtain ⟨L, hL, hp⟩ := exists_chartPatch_bound hα hl hC a b hk hb ρ hs ht
  obtain ⟨u, hu, hc, hH, hm⟩ :=
    exists_smooth_parabolic_approximation_on hα hl hC hC s f hf hd
  exact ⟨L, hL, u, hu, hm, fun j ↦ hp (u j) (hc j) (hH j)⟩

assert_no_sorry KAWA.exists_chartPatch_bound

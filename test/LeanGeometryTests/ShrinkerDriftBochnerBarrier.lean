module

import LeanGeometry.Bridges.Kahler.DriftBochnerBarrier
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (f F : FunR) {a rate κ : ℝ} (ha : 0 < a) (hrate : a < rate) (hF : ∀ x, 1 ≤ F x)
    (hgrad : ∀ x, hw.gradientSq F x ≤ 2 * a * F x)
    (hL : ∀ x, hw.driftLaplacian f F x = κ - 2 * a * F x) :
    ∃ (P : FunR) (R B : ℝ), 0 ≤ B ∧ (∀ x, 0 < P x) ∧
      (∀ x, R < F x → hw.driftLaplacian f P x ≤ (a - rate) * P x) ∧
      (∀ x, P x ^ 2 ≤ B * F x ^ (rate / a - 1)) :=
  hw.exists_driftBochnerBarrier f F ha hrate hF hgrad hL

example [T3Space X] [PreconnectedSpace X]
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ x, 0 ≤ hs.positive.scalar x) :
    ∃ (F : FunR) (b κ : ℝ), (∀ x, F x = f x + b) ∧ (∀ x, 1 ≤ F x) ∧
      (∀ x, hs.positive.gradientSq F x ≤ 2 * a * F x) ∧
      (∀ x, hs.positive.driftLaplacian f F x = κ - 2 * a * F x) :=
  hs.exists_drift_potential hR

-- Compact sublevels of the original potential give a compact exceptional set.
example [T3Space X] [PreconnectedSpace X]
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a rate : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ x, 0 ≤ hs.positive.scalar x) (hc : ∀ t, IsCompact {x | f x ≤ t})
    (hrate : a < rate) :
    ∃ (P : FunR) (K : Set X) (b B : ℝ), IsCompact K ∧ (∀ x, 1 ≤ f x + b) ∧
      (∀ x, 0 < P x) ∧ (∀ x ∉ K, hs.positive.driftLaplacian f P x ≤ (a - rate) * P x) ∧
      (∀ x, P x ^ 2 ≤ B * (f x + b) ^ (rate / a - 1)) := by
  obtain ⟨F, b, κ, he, hF, hg, hL⟩ := hs.exists_drift_potential hR
  obtain ⟨P, R, B, _, hP, hd, hb⟩ :=
    hs.positive.exists_driftBochnerBarrier f F hs.scale_pos hrate hF hg hL
  refine ⟨P, {x | f x ≤ R - b}, b, B, hc _, fun x ↦ (he x) ▸ hF x, hP, ?_, ?_⟩
  · intro x hx
    apply hd x
    rw [he]
    exact sub_lt_iff_lt_add.mp (lt_of_not_ge hx)
  intro x
  rw [← he]
  exact hb x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_driftBochnerBarrier
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_drift_potential

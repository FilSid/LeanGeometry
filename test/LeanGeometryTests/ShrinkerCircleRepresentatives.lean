module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRepresentatives
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter KAWA MulAction Set
open scoped Manifold ContDiff Distributions Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

local notation "F" => (E [⋀^Fin (m + m)]→L[ℝ] ℂ)
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))

example [T2Space X] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → hw.circleLevel u hgen t} {b : κ → hw.circleLevel u hgen t}
    (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
    (B : ∀ j, hw.CircleQuotientChart u hgen t (b j))
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) z, z ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q z v p = w.val q z ![v, p])
    {φ : ι → Q → ℝ} {ψ : κ → Q → ℝ} {K : ι → Set Q} {L : κ → Set Q}
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : ι → Q → Y) (R : ι → Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)
    (P' : κ → Q → Z) (R' : κ → Z → Z [⋀^Fin (m + m)]→L[ℝ] ℂ)
    (hk : ∀ i, IsCompact (K i)) (hl : ∀ j, IsCompact (L j))
    (hA : ∀ i, K i ⊆ (A i).V) (hB : ∀ j, L j ⊆ (B j).V)
    (ha : ∀ i q, q ∉ K i → φ i q = 0) (hb : ∀ j q, q ∉ L j → ψ j q = 0)
    (h₁ : ∀ q, ∑ i, φ i q = 1) (h₂ : ∀ q, ∑ j, ψ j q = 1)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i ∘ (A i).proj) ((A i).U : U₀))
    (hψ : ∀ j, ContDiffOn ℝ ∞ (ψ j ∘ (B j).proj) ((B j).U : U₀))
    (hP : ∀ i, ContDiffOn ℝ ∞ (P i ∘ (A i).proj) ((A i).U : U₀))
    (hP' : ∀ j, ContDiffOn ℝ ∞ (P' j ∘ (B j).proj) ((B j).U : U₀))
    (hR : ∀ i q, q ∈ (A i).V → ContDiffAt ℝ ∞ (R i) (P i q))
    (hR' : ∀ j q, q ∈ (B j).V → ContDiffAt ℝ ∞ (R' j) (P' j q))
    (he : ∀ i j (L : E → E) (z : E), z ∈ (A i).liftedOverlap (B j) →
      L z ∈ (B j).liftedOverlap (A i) → IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω L z →
      (∀ᶠ y in 𝓝 z, (A i).proj y = (B j).proj (L y)) →
      orbitStabilizer ((A i).proj z) = ⊥ →
      (A i).ambientPullback (P i) (R i) z =
        ((B j).ambientPullback (P' j) (R' j) (L z)).compContinuousLinearMap (fderiv ℝ L z)) :
    (∑ i, (A i).ramificationPairing ((A i).weightedLift (φ i)
      ((A i).ambientPullback (P i) (R i)))) =
    ∑ j, (B j).ramificationPairing ((B j).weightedLift (ψ j)
      ((B j).ambientPullback (P' j) (R' j))) := by
  have h := congrArg Prod.snd (sum_ambientPullback_pairings_eq A B hh hp P R P' R'
    hk hl hA hB ha hb h₁ h₂ hφ hψ hP hP' hR hR' he)
  rw [Prod.snd_sum, Prod.snd_sum] at h
  exact h

assert_no_sorry pullback_eq_of_free
assert_no_sorry sum_ambientPullback_pairings_eq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

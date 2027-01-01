module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedBranchIntegral
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction Filter MeasureTheory
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

local notation "V" => (Fin m → ℂ)

open Function

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

example [T2Space X] {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {a : ι → hw.circleLevel u hgen t} {b : κ → hw.circleLevel u hgen t}
    (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
    (B : ∀ j, hw.CircleQuotientChart u hgen t (b j))
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) z, z ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q z v p = w.val q z ![v, p])
    {φ : ι → Q → ℝ} {ψ : κ → Q → ℝ} {K : ι → Set Q} {L : κ → Set Q}
    (P : Q → Y) (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)
    (hk : ∀ i, IsCompact (K i)) (hl : ∀ j, IsCompact (L j))
    (hA : ∀ i, K i ⊆ (A i).V) (hB : ∀ j, L j ⊆ (B j).V)
    (ha : ∀ i q, q ∉ K i → φ i q = 0) (hb : ∀ j q, q ∉ L j → ψ j q = 0)
    (h₁ : ∀ q, ∑ i, φ i q = 1) (h₂ : ∀ q, ∑ j, ψ j q = 1)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i ∘ (A i).proj) ((A i).U : U₀))
    (hψ : ∀ j, ContDiffOn ℝ ∞ (ψ j ∘ (B j).proj) ((B j).U : U₀))
    (hP : ∀ i, ContDiffOn ℝ ∞ (P ∘ (A i).proj) ((A i).U : U₀))
    (hP' : ∀ j, ContDiffOn ℝ ∞ (P ∘ (B j).proj) ((B j).U : U₀))
    (hR : ∀ i q, q ∈ (A i).V → ContDiffAt ℝ ∞ R (P q))
    (hR' : ∀ j q, q ∈ (B j).V → ContDiffAt ℝ ∞ R (P q)) :
    ∃ (T : ∀ i, (A i).BranchCoordinateFamily)
      (S : ∀ j, (B j).BranchCoordinateFamily)
      (θ : ∀ i, 𝓓((A i).liftedOverlap (A i), E [⋀^Fin (m + m)]→L[ℝ] ℂ))
      (η : ∀ j, 𝓓((B j).liftedOverlap (B j), E [⋀^Fin (m + m)]→L[ℝ] ℂ)),
      (∀ i, ⇑(θ i) = (A i).weightedLift (φ i) ((A i).ambientPullback P R)) ∧
      (∀ j, ⇑(η j) = (B j).weightedLift (ψ j) ((B j).ambientPullback P R)) ∧
      (∑ i, (A i).weightedBranchIntegral (φ i) P R (T i)) =
          (∑ j, (B j).weightedBranchIntegral (ψ j) P R (S j)) ∧
      (∑ i, (A i).weakLogPairing (θ i)) = (∑ j, (B j).weakLogPairing (η j)) ∧
      (∑ i, (A i).weakLogPairing (θ i)) =
          (∑ i, (A i).smoothRicciPairing (θ i)) +
            (2 * Real.pi) • ∑ i, (A i).weightedBranchIntegral (φ i) P R (T i) := by
  choose θ T he ht hx using fun i ↦ (A i).exists_weightedBranchIntegral (φ i) P R hh hp
    (hk i) (hA i) (ha i) (hφ i) (hP i) (hR i)
  choose η S hf hs hy using fun j ↦ (B j).exists_weightedBranchIntegral (ψ j) P R hh hp
    (hl j) (hB j) (hb j) (hψ j) (hP' j) (hR' j)
  exact ⟨T, S, θ, η, he, hf, sum_weightedBranchIntegral_and_weakLogPairing_eq A B hh hp P R
    hk hl hA hB ha hb h₁ h₂ hφ hψ hP hP' hR hR' T S ht hs θ η he hf⟩

assert_no_sorry BranchCoordinateFamily
assert_no_sorry weightedBranchDensity
assert_no_sorry DifferentiableInBranchCoordinates
assert_no_sorry weightedBranchIntegral
assert_no_sorry ramificationPairing_weightedLift_eq_weightedBranchIntegral
assert_no_sorry weakLogPairing
assert_no_sorry exists_weightedBranchIntegral
assert_no_sorry sum_weightedBranchIntegral_and_weakLogPairing_eq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

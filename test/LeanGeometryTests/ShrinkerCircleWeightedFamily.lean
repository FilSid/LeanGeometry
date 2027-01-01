module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedFamily
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [T2Space X] {ι : Type*} [Fintype ι] {a : ι → hw.circleLevel u hgen t}
    (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) z, z ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q z v p = w.val q z ![v, p])

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))

include hh hp

assert_no_sorry exists_sum_weightedBranchIntegral

example (φ : ι → Q → ℝ) (K : ι → Set Q) (P : Q → Y)
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)
    (hk : ∀ i, IsCompact (K i)) (hV : ∀ i, K i ⊆ (A i).V)
    (hz : ∀ i q, q ∉ K i → φ i q = 0)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i ∘ (A i).proj) ((A i).U : U₀))
    (hP : ∀ i, ContDiffOn ℝ ∞ (P ∘ (A i).proj) ((A i).U : U₀))
    (hR : ∀ i q, q ∈ (A i).V → ContDiffAt ℝ ∞ R (P q)) :
    ∃ (T : ∀ i, (A i).BranchCoordinateFamily)
      (θ : ∀ i, 𝓓((A i).liftedOverlap (A i), E [⋀^Fin (m + m)]→L[ℝ] ℂ)),
      (∀ i, ⇑(θ i) = (A i).weightedLift (φ i) ((A i).ambientPullback P R)) ∧
      (∀ i, (A i).DifferentiableInBranchCoordinates (φ i) P (T i)) ∧
      (∑ i, (A i).weakLogPairing (θ i)) =
        (∑ i, (A i).smoothRicciPairing (θ i)) +
          (2 * Real.pi) • ∑ i, (A i).weightedBranchIntegral (φ i) P R (T i) := by
  obtain ⟨T, ht⟩ := exists_sum_weightedBranchIntegral (Y := Y) A hh hp
  exact ⟨T, ht φ K (fun _ ↦ P) (fun _ ↦ R) hk hV hz hφ hP hR⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

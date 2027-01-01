module

import LeanGeometry.Bridges.Kahler.ShrinkerCirclePartitionHessian
import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciPairings
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    {ι : Type*} [Fintype ι]

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

assert_no_sorry exists_sum_testDDC_of_partition

example (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) (φ : ι → Q → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i ∘ C.proj) (C.U : Set (Fin (m + 2 - 1) → ℂ)))
    (hs : ∀ q, ∑ i, φ i q = 1) :
    C.smoothRicciPairing θ =
      (∑ i, C.smoothRicciPairing (fun z ↦ φ i (C.proj z) • θ z)) ∧
    C.ramificationPairing θ =
      (∑ i, C.ramificationPairing (fun z ↦ φ i (C.proj z) • θ z)) := by
  obtain ⟨η, he, hsum, -⟩ := C.exists_sum_testDDC_of_partition θ φ hφ hs
  have h : (fun z ↦ ∑ i, η i z) = ⇑θ := by
    funext z
    rw [← sum_apply, hsum]
  have hv (i : ι) : ⇑(η i) = fun z ↦ φ i (C.proj z) • θ z := funext (he i)
  have h₁ := C.smoothRicciPairing_sum η
  have h₂ := C.ramificationPairing_sum η
  rw [h] at h₁ h₂
  exact ⟨h₁.trans (Finset.sum_congr rfl fun i _ ↦ congrArg C.smoothRicciPairing (hv i)),
    h₂.trans (Finset.sum_congr rfl fun i _ ↦ congrArg C.ramificationPairing (hv i))⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

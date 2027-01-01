module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRegularPartition
import LeanGeometry.Bridges.Kahler.ShrinkerSolitonCircle
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA MulAction Set
open scoped Manifold ContDiff

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] [T3Space X] {w : ↥(closedForms (m + 2) X)}

local notation "E" => (Fin (m + 1) → ℂ)
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))
local notation "M" => 𝓘(ℂ, Fin (m + 2) → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯

example [ConnectedSpace X] [NoncompactSpace X] {f : FunR}
    (hs : IsKahlerRicciShrinker w f 1) :
    ∃ (_ : MulAction Circle X) (_ : ContinuousSMul Circle X) (u : FunR)
        (hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
          HasDerivAt (fun s ↦ q.val (Circle.exp s • b))
            (Complex.I • hs.positive.chartGradient u q (q.val b)) 0),
      FaithfulSMul Circle X ∧ ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      let Q := orbitRel.Quotient Circle (hs.positive.circleLevel u hgen t)
      ∃ (s : Finset Q) (a : ↥s → hs.positive.circleLevel u hgen t)
        (A : ∀ i, hs.positive.CircleQuotientChart u hgen t (a i))
        (φ : ↥s → Q → ℝ),
        (∀ q, ∑ i, φ i q = 1) ∧
        (∀ i, ContDiffOn ℝ ∞ (φ i ∘ (A i).proj) ((A i).U : U₀)) ∧
        ∀ i, ∀ z ∈ (A i).U,
          deriv (fun r ↦ (A i).reducedForm r z) t =
            (2 : ℝ) • localDDC (fun b : E ↦ (A i).y (t, b)) z ∧
          (A i).reducedRicci z = (A i).reducedForm t z -
            t • deriv (fun r ↦ (A i).reducedForm r z) t + localDDC ((A i).ricciCorrection f) z := by
  obtain ⟨act, hact, u, hgen, heff, hhol, hf, -, hm, -, -, -, -, -, δ, hδ, hreg⟩ :=
    hs.exists_regular_hamiltonian_circle
  refine ⟨act, hact, u, hgen, heff, δ, hδ, fun t ht ↦ ?_⟩
  obtain ⟨hr, hc, -⟩ := hreg t ht
  obtain ⟨s, a, A, φ, -, -, -, -, -, hone, hd, hA⟩ :=
    hs.positive.exists_finite_partition_reducedRicci u hgen hs hhol hf hm t hr hc
  refine ⟨s, a, A, φ, hone, fun i ↦ hd _ (A i) i, fun i z hz ↦ ?_⟩
  obtain ⟨hder, hric⟩ := hA i z hz
  exact ⟨hder.deriv, by simpa only [one_smul, one_mul] using hric⟩

assert_no_sorry exists_finite_partition_reducedRicci

end LeanGeometry.Kahler.IsPositiveForm

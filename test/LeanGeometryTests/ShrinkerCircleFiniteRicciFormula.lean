module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleFiniteRicciFormula
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Set MulAction Filter
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] [T3Space X] {w : ↥(closedForms (m + 2) X)}

local notation "E" => (Fin (m + 1) → ℂ)
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))
local notation "M" => 𝓘(ℂ, Fin (m + 2) → ℂ)
local notation "J" => 𝓘(ℝ, Fin (m + 2) → ℂ)
local notation "FunR" => C^∞⟮J, X; ℝ⟯

variable {f : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯} (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]

example [ConnectedSpace X] [NoncompactSpace X] (hs : IsKahlerRicciShrinker w f 1) :
    ∃ (_ : MulAction Circle X) (_ : ContinuousSMul Circle X) (u : FunR)
        (hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
          HasDerivAt (fun s ↦ q.val (Circle.exp s • b))
            (Complex.I • hs.positive.chartGradient u q (q.val b)) 0),
      FaithfulSMul Circle X ∧ ∃ δ > 0, ∀ t ∈ Ioo 0 δ, t ∈ range u ∧
      let L := hs.positive.circleLevel u hgen t
      let Q := orbitRel.Quotient Circle L
      ∃ (ψ : C(Q, ℝ)) (s : Finset Q) (a : ↥s → L)
        (A : ∀ i, hs.positive.CircleQuotientChart u hgen t (a i))
        (φ : ↥s → Q → ℝ) (T : ∀ i, (A i).BranchCoordinateFamily),
        (∀ x : L, ψ (Quotient.mk (orbitRel Circle L) x) =
          Real.log (hs.positive.gradientSq u x.val) - f x.val) ∧
        (∀ q, ∑ i, φ i q = 1) ∧
        (∀ i, ∀ z ∈ (A i).U, DifferentiableAt ℝ (fun r ↦ (A i).reducedForm r z) t) ∧
        ∀ (P : Q → Y) (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ),
          (∀ i, ContDiffOn ℝ ∞ (P ∘ (A i).proj) ((A i).U : U₀)) →
          (∀ q, ContDiffAt ℝ ∞ R (P q)) →
          ∃ θ : ∀ i, 𝓓((A i).liftedOverlap (A i), E [⋀^Fin (m + m)]→L[ℝ] ℂ),
            (∀ i, ⇑(θ i) = (A i).weightedLift (φ i) ((A i).ambientPullback P R)) ∧
            (∑ i, (A i).weakLogPairing (θ i)) =
              (∑ i, (A i).reductionPairing 1 ψ (θ i)) +
                (2 * Real.pi) • ∑ i, (A i).weightedBranchIntegral (φ i) P R (T i) := by
  obtain ⟨act, hact, u, hgen, heff, -, -, -, -, -, -, -, h, δ, hδ, hr⟩ :=
    exists_regular_circle_finiteRicciFormula Y hs
  refine ⟨act, hact, u, hgen, heff, δ, hδ, fun t ht ↦ ⟨(hr t ht).1, ?_⟩⟩
  obtain ⟨ψ, hψ, N, -, -, s, a, A, φ, K, T, -, -, -, -, hone, -, hd, hsum⟩ :=
    h t (hr t ht).2.1
  refine ⟨ψ, s, a, A, φ, T, hψ, hone, fun i z hz ↦ (hd i z hz).1.differentiableAt, ?_⟩
  intro P R hP hR
  obtain ⟨θ, he, -, hv⟩ := hsum (fun _ ↦ P) (fun _ ↦ R) hP (fun _ q _ ↦ hR q)
  exact ⟨θ, he, hv⟩

assert_no_sorry HasFiniteRicciFormula
assert_no_sorry hasFiniteRicciFormula
assert_no_sorry exists_regular_circle_finiteRicciFormula

end LeanGeometry.Kahler.IsPositiveForm

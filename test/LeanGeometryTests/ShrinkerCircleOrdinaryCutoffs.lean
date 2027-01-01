module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrdinaryCutoffs
import LeanGeometry.Bridges.Kahler.ShrinkerCircleFiniteRicciFormula
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Set MulAction Filter MeasureTheory
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] [T2Space X] {w : ↥(closedForms (m + 2) X)}

local notation "E" => (Fin (m + 1) → ℂ)
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))
local notation "M" => 𝓘(ℂ, Fin (m + 2) → ℂ)
local notation "J" => 𝓘(ℝ, Fin (m + 2) → ℂ)
local notation "FunR" => C^∞⟮J, X; ℝ⟯

variable [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ}

local notation "L₀" => (hw.circleLevel u hgen t)
local notation "Q" => (orbitRel.Quotient Circle L₀)
local notation "W" => (hw.ordinaryOrbitSet u hgen t)

variable (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) z, z ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q z v p = w.val q z ![v, p])

include hh hp

/- For one family in the finite weak formula the limiting values
are the actual level variation and the ordinary branch sum. -/
example {f : FunR} {c : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (h : hw.HasFiniteRicciFormula u hgen Y f c t) :
    ∃ (ψ : C(Q, ℝ)) (s : Finset Q) (a : ↥s → L₀)
      (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
      (φ : ↥s → Q → ℝ) (T : ∀ i, (A i).BranchCoordinateFamily),
      (∀ x : L₀, ψ (Quotient.mk (orbitRel Circle L₀) x) =
        Real.log (hw.gradientSq u x.val) - f x.val) ∧
      (∀ q, ∑ i, φ i q = 1) ∧
      ∀ (P : Q → Y) (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ),
        (∀ i, ContDiffOn ℝ ∞ (P ∘ (A i).proj) ((A i).U : U₀)) →
        (∀ q, ContDiffAt ℝ ∞ R (P q)) →
        ∃ (χ : ℕ → Q → ℝ)
          (η : ∀ i, ℕ → 𝓓((A i).liftedOverlap (A i), E [⋀^Fin (m + m)]→L[ℝ] ℂ)),
          (∀ q ∈ W, ∀ᶠ n in atTop, χ n q = 1) ∧
          (∀ i n, tsupport (η i n) ⊆ (A i).proj ⁻¹' W) ∧
          (∀ i n z, η i n z = χ n ((A i).proj z) •
            (A i).weightedLift (φ i) ((A i).ambientPullback P R) z) ∧
          Tendsto (fun n ↦ ∑ i, (A i).weakLogPairing (η i n)) atTop
            (𝓝 ((∑ i, (A i).reductionPairing c ψ
              ((A i).weightedLift (φ i) ((A i).ambientPullback P R))) +
              (2 * Real.pi) • ∑ i, (A i).weightedBranchIntegral (φ i) P R (T i))) := by
  obtain ⟨ψ, hψ, -, -, -, s, a, A, φ, K, T, -, hV, hz, -, hone, -, -, hsum⟩ := h
  have hv (q : Q) : ∃ i, q ∈ (A i).V := by
    by_contra! hn
    have hzero : ∑ i, φ i q = 0 :=
      Finset.sum_eq_zero (fun i _ ↦ hz i q (fun hq ↦ hn i (hV i hq)))
    exact one_ne_zero ((hone q).symm.trans hzero)
  refine ⟨ψ, s, a, A, φ, T, hψ, hone, ?_⟩
  intro P R hP hR
  obtain ⟨θ, he, -, hθ⟩ := hsum (fun _ ↦ P) (fun _ ↦ R) hP (fun _ q _ ↦ hR q)
  obtain ⟨χ, K', η, -, hW, -, hc, hη, hs, -, -, hl⟩ :=
    exists_tendsto_sum_weakLogPairing hh hp A hv θ
  refine ⟨χ, η, hc, fun i n _ h ↦ hW n (hs i n h).2, ?_, ?_⟩
  · intro i n z
    rw [hη, he i]
  · rw [hθ] at hl
    simpa only [he] using hl

assert_no_sorry exists_cutoff_tendsto_weakLogPairing
assert_no_sorry exists_tendsto_sum_weakLogPairing

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

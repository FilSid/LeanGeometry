module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedAmbientTest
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
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))

assert_no_sorry exists_testFunction_weighted_ambientPullback

example (φ : Q → ℝ) (P : Q → Y) (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)
    {K : Set Q} (hk : IsCompact K) (hV : K ⊆ C.V) (hz : ∀ b ∉ K, φ b = 0)
    (hφ : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.U : U₀))
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.U : U₀))
    (hR : ∀ b ∈ C.V, ContDiffAt ℝ ∞ R (P b)) :
    ∃ θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ), ∀ z ∈ C.U,
      θ z = φ (C.proj z) •
        (R (P (C.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) z) := by
  obtain ⟨θ, he⟩ := C.exists_testFunction_weighted_ambientPullback φ P R hk hV hz hφ hP hR
  refine ⟨θ, fun z ha ↦ ?_⟩
  exact (congrFun he z).trans (C.weightedLift_apply φ (C.ambientPullback P R) ha)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

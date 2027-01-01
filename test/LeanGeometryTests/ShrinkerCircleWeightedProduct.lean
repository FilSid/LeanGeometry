module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedProduct
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    {k : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

example (φ : Q → ℝ) (P : Q → Y) (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ)
    {K : Set Q} (hK : IsCompact K) (hsub : K ⊆ C.V) (hz : ∀ b ∉ K, φ b = 0)
    (hφ : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.U : Set (Fin (m + 2 - 1) → ℂ)))
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.U : Set (Fin (m + 2 - 1) → ℂ)))
    (hR : ∀ b ∈ C.V, ContDiffAt ℝ ∞ R (P b)) :
    ∃ θ : 𝓓(C.liftedOverlap C, E [⋀^Fin k]→L[ℝ] ℂ), ∀ z ∈ C.U,
      θ z = C.ambientPullback (fun q ↦ (φ q, P q))
        (fun y : ℝ × Y ↦ y.1 • (R y.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ Y)) z := by
  have hu : (C.liftedOverlap C : Set E) ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ)) := fun _ h ↦ h.1
  obtain ⟨θ, hθ⟩ := C.exists_testFunction_weightedLift C hK (subset_inter hsub hsub) hz
    (hφ.mono hu) ((C.contDiffOn_ambientPullback P R hP hR).mono hu)
  refine ⟨θ, fun z h ↦ ?_⟩
  rw [hθ]
  exact C.weightedLift_ambientPullback_eq φ P R z h
    ((hφ.contDiffAt (C.isOpen_U.mem_nhds h)).differentiableAt (by simp))
    ((hP.contDiffAt (C.isOpen_U.mem_nhds h)).differentiableAt (by simp))

assert_no_sorry weightedLift_ambientPullback_eq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

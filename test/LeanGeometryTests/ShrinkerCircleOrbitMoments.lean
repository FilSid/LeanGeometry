module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitMoments
import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedAmbientTest
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction Filter MeasureTheory
open scoped Classical Manifold ContDiff Topology Distributions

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

example (φ : Q → ℝ) {K : Set Q} (hk : IsCompact K)
    (hV : K ⊆ C.V) (hz : ∀ b ∉ K, φ b = 0)
    (hφ : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.U : U₀)) :
    letI := C.finite
    letI := Fintype.ofFinite H
    let Y := (H ⊕ H → Option (Fin (m + 1))) → ℂ
    ∃ P : Q → Y, Topology.IsEmbedding (fun q : C.V ↦ P q.val) ∧
      ∀ R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ, ContDiff ℝ ∞ R →
      ∃ θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ),
        ⇑θ = C.weightedLift φ (C.ambientPullback P R) := by
  let := C.finite
  let := Fintype.ofFinite H
  intro Y
  obtain ⟨P, -, he, hP⟩ := C.exists_orbitMoments_comp_proj
  refine ⟨P, he, fun R hR ↦ C.exists_testFunction_weighted_ambientPullback φ P R hk hV hz hφ
    ?_ (fun _ _ ↦ hR.contDiffAt)⟩
  exact (hP.restrict_scalars ℝ).of_le (by simp)

assert_no_sorry exists_orbitMoments_comp_proj

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

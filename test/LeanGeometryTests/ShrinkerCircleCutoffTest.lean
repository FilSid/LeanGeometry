module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleCutoffTest
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    {k : ℕ}

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))

assert_no_sorry exists_testFunction_smul_comp_proj

example {x' : hw.circleLevel u hgen t} (D : hw.CircleQuotientChart u hgen t x')
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin k]→L[ℝ] ℂ)) (φ : Q → ℝ)
    {L : Set Q} (hL : IsCompact L) (hV : L ⊆ D.V) (hz : ∀ q ∉ L, φ q = 0)
    (hφ : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.U : U₀)) :
    ∃ η : 𝓓(C.liftedOverlap D, E [⋀^Fin k]→L[ℝ] ℂ),
      ∀ z, η z = φ (C.proj z) • θ z := by
  obtain ⟨θ', he, hs⟩ := C.exists_testFunction_smul_comp_proj θ φ hL hz hφ
  have hu : tsupport θ' ⊆ C.liftedOverlap D :=
    fun _ h ↦ ⟨(θ.tsupport_subset (hs h).1).1, hV (hs h).2⟩
  exact ⟨⟨θ', θ'.contDiff, θ'.hasCompactSupport, hu⟩, he⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

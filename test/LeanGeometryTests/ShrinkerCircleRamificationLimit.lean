module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationLimit
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory Filter Set
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

-- Pointwise convergence on the quotient chart works for all its hyperplanes.
example
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (η : ℕ → 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (φ : ℕ → Q → ℝ) (hφ : ∀ n q, φ n q ∈ Icc 0 1)
    (he : ∀ n z, η n z = φ n (C.proj z) • θ z)
    (hl : ∀ q ∈ C.V, Tendsto (fun n ↦ φ n q) atTop (𝓝 1)) :
    Tendsto (fun n ↦ C.ramificationPairing (η n)) atTop (𝓝 (C.ramificationPairing θ)) := by
  apply C.tendsto_ramificationPairing_of_smul θ η φ hφ he
  let := C.finite
  intro B d
  filter_upwards with p
  intro hp
  apply hl
  rw [← C.image_proj]
  exact mem_image_of_mem _ hp

assert_no_sorry tendsto_ramificationPairing_of_smul

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

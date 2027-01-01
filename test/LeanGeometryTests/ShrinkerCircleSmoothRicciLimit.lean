module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleSmoothRicciLimit
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Filter MeasureTheory
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

example (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (η : ℕ → 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (φ : ℕ → Q → ℝ) (hφ : ∀ n q, φ n q ∈ Set.Icc (0 : ℝ) 1)
    (hη : ∀ n, ∀ z ∈ C.liftedOverlap C, η n z = φ n (C.proj z) • θ z)
    (ht : ∀ q ∈ C.V, orbitStabilizer q = ⊥ → ∀ᶠ n in atTop, φ n q = 1) :
    Tendsto (fun n ↦ C.smoothRicciPairing (η n)) atTop (𝓝 (C.smoothRicciPairing θ)) := by
  refine C.tendsto_smoothRicciPairing_of_smul θ η φ hφ ?_ ?_
  · intro n z
    by_cases hz : z ∈ C.liftedOverlap C
    · exact hη n z hz
    simp [(η n).zero_on_compl hz, θ.zero_on_compl hz]
  intro z hz hs
  have hv : C.proj z ∈ C.V := C.image_proj ▸ Set.mem_image_of_mem _ hz
  exact tendsto_const_nhds.congr' ((ht _ hv hs).mono fun _ h ↦ h.symm)

assert_no_sorry tendsto_smoothRicciPairing_of_smul

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

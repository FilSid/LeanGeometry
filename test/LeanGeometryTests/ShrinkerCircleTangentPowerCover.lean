module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleTangentPowerCover
import LeanGeometry.Bridges.Kahler.PoincareLelongRamification
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "V" => (Fin m → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

example (φ : ℕ → Q → ℝ) :
    letI := C.finite
    let I := ↥(ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes
    let b := fun d : I ↦ (ramificationCoordinates C.ρ C.injective d).tangentEquiv
    (∀ (d : I) (P : C.BranchPowerChart d.val), ∀ q ∈ P.chart.source,
      Tendsto (fun n ↦ φ n q) atTop (𝓝 1)) →
    ∀ d : I, ∀ᵐ p : V, ((b d).symm p : E) ∈ C.U →
      Tendsto (fun n ↦ φ n (C.proj ((b d).symm p : E))) atTop (𝓝 1) := by
  let := C.finite
  intro I b hφ
  exact ae_all_iff.mp (C.ae_tendsto_tangent_of_tendsto_on_branchPowerChart φ b
    (fun d P q hq ↦ hφ d P q hq.2))

assert_no_sorry ae_mem_branchPowerChart_source
assert_no_sorry ae_tendsto_tangent_of_tendsto_on_branchPowerChart

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleTangentStabilizer
import LeanGeometry.Bridges.Kahler.ShrinkerCircleTangentPowerCover
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set
open scoped Manifold ContDiff

open MeasureTheory

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

-- In the parameters of the branch integral the two fixing conditions
-- coincide outside one null set independent of the group element.
example (D : Submodule ℂ E) (B : D ≃L[ℂ] (Fin m → ℂ))
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes) :
    ∀ᵐ p : Fin m → ℂ, (B.symm p : E) ∈ C.U →
      ∀ g : H, C.ρ g (B.symm p : E) = (B.symm p : E) ↔ ∀ v ∈ D, C.ρ g v = v := by
  filter_upwards [C.ae_mem_branchPowerChart_source D B hD] with p hp hu g
  obtain ⟨-, P, hP⟩ := hp hu
  exact ⟨fun hg v hv ↦ C.fix_tangent_of_mem_chart_source D hD P hu hP v hv g hg,
    fun h ↦ h _ (B.symm p).property⟩

assert_no_sorry eq_one_of_fix_of_orbitStabilizer_eq_bot
assert_no_sorry fix_tangent_of_orbitStabilizer_eq
assert_no_sorry fix_tangent_of_card_orbitStabilizer_eq
assert_no_sorry fix_tangent_of_mem_chart_source

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleCompactLift
import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationTestForm
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set
open scoped Manifold ContDiff

section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

example {K : Set Q} (hK : IsCompact K) (hV : K ⊆ C.V) :
    IsCompact ((C.U : Set E) ∩ C.proj ⁻¹' K) :=
  C.isCompact_inter_preimage_proj hK hV

end

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

example {K : Set Q} (hK : IsCompact K) (hV : K ⊆ C.V ∩ D.V) :
    IsCompact ((C.liftedOverlap D : Set E) ∩ C.proj ⁻¹' K) := by
  have he : (C.liftedOverlap D : Set E) ∩ C.proj ⁻¹' K =
      (C.U : Set (Fin (m + 2 - 1) → ℂ)) ∩ C.proj ⁻¹' K := by
    exact Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, (hV h.2).2⟩, h.2⟩⟩
  rw [he]
  exact C.isCompact_inter_preimage_proj hK (hV.trans inter_subset_left)

assert_no_sorry isCompact_inter_preimage_proj

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

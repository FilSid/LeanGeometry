module

import LeanGeometry.Bridges.Kahler.DiracLocalization
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.PolySection MeasureTheory
open scoped ContDiff Manifold

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] {w : ↥(closedForms n X)}
  (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) (e : Chart n X) (b : ℕ)

local notation "Idx" => {I : Finset (Fin n) // Finset.card I % 2 = b}
local notation "V" => (Fin n → ℂ)

example (h : C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯) (hs : tsupport (h : X → ℂ) ⊆ e.val.source)
    (ℓ : ↥(grade hw f b) →L[ℂ] ℂ) :
    ∃ (K : Set V) (u : Idx → V → ℂ), IsCompact K ∧ K ⊆ e.val.target ∧
      (∀ i, MemLp (u i) 2 volume) ∧ (∀ i, Function.support (u i) ⊆ K) ∧
      ∀ t : ↥(grade hw f b),
        ℓ (gradeMultiplier hw f b h t) = ∫ z, ∑ i, u i z * t.val.coeff e z i.val ∂volume :=
  exists_gradeMultiplier_density volume e h hs ℓ

assert_no_sorry exists_gradeMultiplier_density

end

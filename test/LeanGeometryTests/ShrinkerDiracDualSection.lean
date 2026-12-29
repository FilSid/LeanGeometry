module

import Mathlib.Util.AssertNoSorry
import LeanGeometry.Bridges.Kahler.DiracDualSection

/-! # Realization of compactly supported smooth chart coefficients -/

open LeanGeometry.Kahler LeanGeometry.Kahler.PolySection KAWA MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

variable {n b : ℕ}
local notation "V" => (Fin n → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms n X)}

example (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯)
    (μ : Measure V) [μ.IsAddHaarMeasure] (e : Chart n X) {K : Set V}
    (hK : IsCompact K) (hKU : K ⊆ e.val.target) (p : PolyIndex n b → V → ℂ)
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hs : ∀ j, tsupport (p j) ⊆ K) :
    ∃ s : ↥(grade hw f b), ∀ v : PolySection hw f,
      ⟪s.val, v⟫_ℂ = ∫ z, ∑ j, p j z * v.coeff e z j.val ∂μ :=
  exists_section_of_dual hw f μ e hK hKU p hp hs

assert_no_sorry LeanGeometry.Kahler.PolySection.exists_section_of_dual

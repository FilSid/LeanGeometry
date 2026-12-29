module

import LeanGeometry.Bridges.Kahler.DiracAdjoint
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler LeanGeometry.Kahler.PolySection

open KAWA Matrix LeanGeometry.Exterior Filter MeasureTheory
open scoped ContDiff Manifold Topology InnerProductSpace

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) (e : Chart n X) :
    ∃ c > (0 : ℝ), ∀ (g : X → ℂ) (b : V → ℂ), Continuous g →
      (∀ x ∉ e.val.source, g x = 0) → (∀ z ∉ e.val.target, b z = 0) →
      (∀ z ∈ e.val.target, (Real.exp (chartLogWeight w f e z) : ℂ) * g (e.val.symm z) = b z) →
      (∫ x, g x ∂hw.weightedVolume f) = (c : ℂ) * ∫ z, b z :=
  exists_integral_chart hw f e

example (h : FunC) (u : PolySection hw f) (q : Chart n X) {z : V} (hz : z ∈ q.val.target)
    (hh : q.val.symm z ∉ tsupport (h : X → ℂ)) :
    z ∉ tsupport ((multiplier hw f h u).coeff q) :=
  multiplier_coeff_notMem_tsupport h u q hz hh

example (h : FunC) (u v : PolySection hw f) {x : X} (hx : x ∉ tsupport (h : X → ℂ)) :
    (multiplier hw f h u).pair v x = 0 :=
  pair_multiplier_zero h u v hx

example (h : FunC) (u v : PolySection hw f) {x : X} (hx : x ∉ tsupport (h : X → ℂ)) :
    (dirac hw f (multiplier hw f h u)).pair v x = 0 :=
  pair_dirac_multiplier_zero h u v hx

example (u v : PolySection hw f) :
    ⟪dirac hw f u, v⟫_ℂ = ⟪u, dirac hw f v⟫_ℂ :=
  dirac_symmetric u v

assert_no_sorry LeanGeometry.Kahler.PolySection.exists_integral_chart
assert_no_sorry LeanGeometry.Kahler.PolySection.multiplier_coeff_notMem_tsupport
assert_no_sorry LeanGeometry.Kahler.PolySection.pair_multiplier_zero
assert_no_sorry LeanGeometry.Kahler.PolySection.pair_dirac_multiplier_zero
assert_no_sorry LeanGeometry.Kahler.PolySection.dirac_symmetric

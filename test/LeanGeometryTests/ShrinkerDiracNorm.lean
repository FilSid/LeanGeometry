module

import LeanGeometry.Bridges.Kahler.DiracNorm
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.PolySection MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

local instance : MeasurableSpace X := borel X

example (u v : PolySection hw f) : Integrable (u.pair v) (hw.weightedVolume f) :=
  u.pair_integrable v
example : InnerProductSpace.Core ℂ (PolySection hw f) := weightedCore hw f
example : NormedAddCommGroup (PolySection hw f) := inferInstance
example : InnerProductSpace ℂ (PolySection hw f) := inferInstance
example (b : ℕ) : InnerProductSpace ℂ ↥(grade hw f b) := inferInstance
example (u v : PolySection hw f) : ⟪u, v⟫_ℂ = ∫ x, u.pair v x ∂hw.weightedVolume f :=
  u.inner_eq_integral v
example (u : PolySection hw f) : ‖u‖ ^ 2 = ∫ x, (u.pair u x).re ∂hw.weightedVolume f :=
  u.norm_sq_eq_integral

assert_no_sorry pair_integrable
assert_no_sorry weightedCore
assert_no_sorry instNormedAddCommGroup
assert_no_sorry instInnerProductSpaceComplex
assert_no_sorry PolySection.inner_eq_integral
assert_no_sorry PolySection.norm_sq_eq_integral

module

import LeanGeometry.Bridges.Kahler.DiracRellichCompact
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms n X)} {hw : IsPositiveForm w}
  {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

private local instance : MeasurableSpace X := borel X

example (henergy : ∀ u : PolySection hw f,
    (∫ x, (u.barPair u x).re ∂(hw.weightedVolume f)) ≤ ‖PolySection.dirac hw f u‖ ^ 2) (b : ℕ) :
    TotallyBounded {u : ↥(PolySection.grade hw f b) |
      ‖u‖ ≤ 1 ∧ ‖PolySection.gradeDirac hw f b u‖ ≤ 1} :=
  PolySection.totallyBounded_gradeDirac_unit_graph_ball_of_barPair_le henergy b

example {a : ℝ} (hw : IsPositiveForm w) (ha : 0 ≤ a)
    (hRic : hw.ricci + ddC n X f = a • w) (b : ℕ) :
    TotallyBounded {u : ↥(PolySection.grade hw f b) |
      ‖u‖ ≤ 1 ∧ ‖PolySection.gradeDirac hw f b u‖ ≤ 1} :=
  PolySection.totallyBounded_gradeDirac_unit_graph_ball_of_ricci_add_ddC_eq hw ha hRic b

example {a : ℝ} (hs : IsKahlerRicciShrinker w f a) :
    TotallyBounded {u : ↥(PolySection.grade hs.positive f 0) |
      ‖u‖ ≤ 1 ∧ ‖PolySection.gradeDirac hs.positive f 0 u‖ ≤ 1} :=
  PolySection.totallyBounded_gradeDirac_unit_graph_ball hs 0

assert_no_sorry LeanGeometry.Kahler.PolySection.totallyBounded_gradeDirac_unit_graph_ball_of_barPair_le
assert_no_sorry LeanGeometry.Kahler.PolySection.totallyBounded_gradeDirac_unit_graph_ball

assert_no_sorry PolySection.totallyBounded_gradeDirac_unit_graph_ball_of_ricci_add_ddC_eq

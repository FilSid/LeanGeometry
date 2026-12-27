module

import LeanGeometry.KahlerRicciFlow
import LeanGeometry.Geometry.Kahler.ComponentPotential
import LeanGeometryTests.Kahler.Lecture.Reduction
import Mathlib.Util.AssertNoSorry

#check KAWA.exists_ddC_of_connected

example : KahlerLecture.ComponentReduction := @KAWA.exists_ddC_of_connected

open KAWA
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms n X)}

example (hw : IsKahler w) (b a : ↥(closedForms n X)) (x : X) :
    ∃ p : Polynomial ℝ, p.degree < ↑(n + 1) ∧ ∀ t : ℝ,
      p.eval t = relativeDet hw (b + t • a) x := relativeDet_polynomial hw b a x

example (hw : IsKahler w) (b a : ↥(closedForms n X)) (t : ℝ)
    (hp : IsKahler (b + t • a)) (x : X) :
    HasDerivAt (fun r : ℝ ↦ relativeDet hw (b + r • a) x)
      (relativeDet hw (b + t • a) x * metricTrace hp a x) t :=
  relativeDet_variation hw hp x

example (hw : IsKahler w) (b : ↥(closedForms n X)) :
    Continuous (relativeDet hw b) := continuous_relativeDet hw b

assert_no_sorry KAWA.relativeDet_polynomial
#print axioms KAWA.relativeDet_variation

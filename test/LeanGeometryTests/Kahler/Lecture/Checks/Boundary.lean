module

import LeanGeometry.KahlerRicciFlow
import LeanGeometry.Geometry.Kahler.ComponentPotential
import LeanGeometryTests.Kahler.Lecture.Reduction

#check KAWA.exists_ddC_of_connected

example : KahlerLecture.ComponentReduction := @KAWA.exists_ddC_of_connected

open KAWA
open scoped Pointwise Manifold ContDiff

example :
    let K : Set (H11 0 (Fin 0 → ℂ)) := kahlerCone 0 (Fin 0 → ℂ)
    0 ∈ K ∩ (-K) :=
  KAWA.zero_dimensional_witness

example (n : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] :
    let K : Set (H11 n X) := kahlerCone n X
    Disjoint K (-K) ↔ Nonempty X ∧ 0 < n :=
  KAWA.kahlerCone_disjoint_neg_iff n X

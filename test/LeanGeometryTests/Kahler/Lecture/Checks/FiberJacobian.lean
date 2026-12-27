module

import LeanGeometry.KahlerRicciFlow
import LeanGeometry.Geometry.Kahler.ComponentPotential
import LeanGeometryTests.Kahler.Lecture.Reduction

#check KAWA.exists_ddC_of_connected

example : KahlerLecture.ComponentReduction := @KAWA.exists_ddC_of_connected

open KAWA IsManifold
open scoped ContDiff Manifold
local notation "V(" m ")" => (Fin m → ℂ)
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y]
  {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
  {z z' : OpenPartialHomeomorph X V(n)}
  {u u' : OpenPartialHomeomorph {p // f p = y} V(d)}

example (h : IsFiberSlice f y P z u) (h' : IsFiberSlice f y P z' u')
    {p : {p // f p = y}} (hp : p ∈ u.source) (hp' : p ∈ u'.source) :
    LinearMap.det (fderiv ℂ (z' ∘ z.symm) (z p.val)).toLinearMap =
      LinearMap.det (fderiv ℂ (u' ∘ u.symm) (u p)).toLinearMap :=
  fiber_transition_det h h' hp hp'

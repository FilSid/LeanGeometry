module

import LeanGeometry.Ilmanen1995.PlaneGraph
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenPlaneGraph

open LeanGeometry.Ilmanen1995 Function Set

assert_no_sorry planeCoords
assert_no_sorry planeLift
assert_no_sorry norm_planeCoords_le
assert_no_sorry norm_planeLift_le_three_halves
assert_no_sorry planeCoords_planeLift
assert_no_sorry IsPlaneShrinkerGraphOn.planeCoords_fderiv
assert_no_sorry IsPlaneShrinkerGraphOn.planeCoords_hessian
assert_no_sorry IsPlaneShrinkerGraphOn.injective_fderiv

-- The normal graph is an embedding on its coordinate domain, with a
-- single left inverse for every point and every differential.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {e : Fin 2 → E} {F : ℝ × ℝ → E} {U : Set (ℝ × ℝ)}
    (h : IsPlaneShrinkerGraphOn e F U) (ho : IsOpen U) :
    InjOn F U ∧ ∀ x ∈ U, ∀ v, ‖v‖ ≤ ‖fderiv ℝ F x v‖ := by
  constructor
  · exact fun _ hx _ hy he ↦ (h.2.2.1 _ hx).symm.trans
      ((congrArg (planeCoords e) he).trans (h.2.2.1 _ hy))
  · intro x hx v
    exact (congrArg norm (h.planeCoords_fderiv ho hx v)).symm.le.trans
      (norm_planeCoords_le h.1 (fderiv ℝ F x v))

end LeanGeometryTests.IlmanenPlaneGraph

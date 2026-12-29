module

import LeanGeometry.Bridges.Kahler.HorizontalParallelRadial
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Symb" => (E →L[ℝ] E →L[ℝ] E)

example [FiniteDimensional ℝ E] [CompleteSpace E]
    (A : E → Symb) (P : E → E →L[ℝ] E) {V : Set E} (hV : IsOpen V)
    (hA : ∀ x ∈ V, ContDiffAt ℝ ∞ A x)
    (hP : ∀ x ∈ V, DifferentiableAt ℝ P x ∧
      ∀ u v, fderiv ℝ P x u v + A x u (P x v) = P x (A x u v))
    (hR : ∀ x ∈ V, ∀ p, P x p = p → ∀ u v,
      fderiv ℝ A x u v p + A x u (A x v p) - (fderiv ℝ A x v u p + A x v (A x u p)) = 0)
    {y : E} (hy : y ∈ V) :
    ∃ U : Set E, IsOpen U ∧ IsPreconnected U ∧ y ∈ U ∧ U ⊆ V ∧
      ∀ p, P y p = p → ∃ W : E → E, W y = p ∧ ContDiffOn ℝ ∞ W U ∧
        ∀ x ∈ U, P x (W x) = W x ∧ ∀ v, fderiv ℝ W x v + A x v (W x) = 0 :=
  exists_local_parallel_of_curvature_zero A P hV hA hP hR hy

assert_no_sorry LeanGeometry.Kahler.exists_local_parallel_of_curvature_zero

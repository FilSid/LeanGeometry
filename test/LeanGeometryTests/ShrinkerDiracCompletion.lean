module

import LeanGeometry.Analysis.DiracCompletion
import Mathlib.Util.AssertNoSorry

open UniformSpace LeanGeometry.DiracCompletion

variable {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup T] [NormedSpace ℂ T] (D : S →ₗ[ℂ] T)

example : CompleteSpace (Completion D.graph) := inferInstance

noncomputable example : S →ₗ[ℂ] Completion D.graph := graphMap D

example (x : S) : ‖graphMap D x‖ = max ‖x‖ ‖D x‖ := norm_graphMap D x

example : DenseRange (graphMap D) := denseRange_graphMap D

noncomputable example : Completion D.graph →L[ℂ] Completion T := operator D

example (x : S) : operator D (graphMap D x) = (D x : Completion T) :=
  operator_graphMap D x

noncomputable example : Completion D.graph →L[ℂ] Completion S := forget D

example (x : S) : forget D (graphMap D x) = (x : Completion S) :=
  forget_graphMap D x

example (hrel : TotallyBounded {x : S | ‖x‖ ≤ 1 ∧ ‖D x‖ ≤ 1}) :
    IsCompactOperator (forget D) :=
  isCompactOperator_forget D hrel

example (hd : DenseRange D) (hrel : TotallyBounded {x : S | ‖x‖ ≤ 1 ∧ ‖D x‖ ≤ 1}) :
    Function.Surjective (operator D) :=
  surjective_operator D hd hrel

example {e : S} (he : D e = 0)
    (hcoer : ∃ C : ℝ, ∀ x, ∃ z : ℂ, ‖x - z • e‖ ≤ C * ‖D x‖) :
    (operator D).ker = ℂ ∙ graphMap D e :=
  ker_operator D he hcoer

example (hrel : TotallyBounded {x : S | ‖x‖ ≤ 1 ∧ ‖D x‖ ≤ 1})
    (A : S →L[ℂ] S) (B : T →L[ℂ] T)
    (hcomm : ∃ C : ℝ, ∀ x, ‖D (A x) - B (D x)‖ ≤ C * ‖x‖) :
    ∃ F : Completion D.graph →L[ℂ] Completion D.graph,
      (∀ x, F (graphMap D x) = graphMap D (A x)) ∧
      IsCompactOperator ((operator D).comp F - B.completion.comp (operator D)) :=
  exists_lift D hrel A B hcomm

assert_no_sorry graphMap
assert_no_sorry norm_graphMap
assert_no_sorry denseRange_graphMap
assert_no_sorry operator
assert_no_sorry operator_graphMap
assert_no_sorry forget
assert_no_sorry forget_graphMap
assert_no_sorry isCompactOperator_forget
assert_no_sorry surjective_operator
assert_no_sorry ker_operator
assert_no_sorry exists_lift

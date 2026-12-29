module

import LeanGeometry.LinearAlgebra.DiracExteriorOperators
import Mathlib.Util.AssertNoSorry

open Matrix LeanGeometry.Exterior

variable {n : ℕ}

example : M n = Matrix (Fin n) (Fin n) ℂ := rfl
example : Spin n = Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ := rfl

example (i : Fin n) (J : Finset (Fin n)) :
    wedgeSign i J = (-1 : ℂ) ^ (J.filter (· < i)).card := rfl

example (i : Fin n) (J : Finset (Fin n)) : wedgeSign i J * wedgeSign i J = 1 :=
  wedgeSign_mul_self i J

example (i : Fin n) (J : Finset (Fin n)) : wedgeSign i J ≠ 0 := wedgeSign_ne_zero i J

example (i j : Fin n) {J : Finset (Fin n)} (hj : j ∉ J) :
    wedgeSign i (insert j J) = if j < i then -wedgeSign i J else wedgeSign i J :=
  wedgeSign_insert i j hj

example (i : Fin n) : annihilate i = (create i)ᴴ := rfl

example (i : Fin n) (I J : Finset (Fin n)) :
    create i I J = if i ∈ J then 0 else if I = insert i J then wedgeSign i J else 0 :=
  create_apply i I J

example (i : Fin n) (I J : Finset (Fin n)) :
    annihilate i I J = if i ∈ J then if I = J.erase i then wedgeSign i J else 0 else 0 :=
  annihilate_apply i I J

example (B : Spin n) (i : Fin n) (I J : Finset (Fin n)) :
    (B * create i) I J = if i ∈ J then 0 else B I (insert i J) * wedgeSign i J :=
  mul_create_apply B i I J

example (B : Spin n) (i : Fin n) (I J : Finset (Fin n)) :
    (B * annihilate i) I J = if i ∈ J then B I (J.erase i) * wedgeSign i J else 0 :=
  mul_annihilate_apply B i I J

example (i j : Fin n) : create i * create j + create j * create i = 0 := create_create_add i j

example (i j : Fin n) : annihilate i * annihilate j + annihilate j * annihilate i = 0 :=
  annihilate_annihilate_add i j

example (i : Fin n) (I J : Finset (Fin n)) :
    (create i * annihilate i) I J = if i ∈ J then if I = J then 1 else 0 else 0 :=
  create_mul_annihilate_apply i I J

example (i j : Fin n) :
    annihilate i * create j + create j * annihilate i = if i = j then 1 else 0 :=
  annihilate_create_add i j

example (n : ℕ) :
    ∑ i : Fin n, create i * annihilate i =
      Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) :=
  sum_create_mul_annihilate n

example (A : M n) :
    infinitesimal A = ∑ i, ∑ j, A i j • (create i * annihilate j) := infinitesimal_apply A

assert_no_sorry M
assert_no_sorry Spin
assert_no_sorry wedgeSign
assert_no_sorry wedgeSign_mul_self
assert_no_sorry wedgeSign_ne_zero
assert_no_sorry wedgeSign_insert
assert_no_sorry create
assert_no_sorry annihilate
assert_no_sorry create_apply
assert_no_sorry annihilate_apply
assert_no_sorry mul_create_apply
assert_no_sorry mul_annihilate_apply
assert_no_sorry create_create_add
assert_no_sorry annihilate_annihilate_add
assert_no_sorry create_mul_annihilate_apply
assert_no_sorry annihilate_create_add
assert_no_sorry sum_create_mul_annihilate
assert_no_sorry infinitesimal
assert_no_sorry infinitesimal_apply

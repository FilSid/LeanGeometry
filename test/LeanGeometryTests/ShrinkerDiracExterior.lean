module

import LeanGeometry.LinearAlgebra.DiracExterior
import Mathlib.Util.AssertNoSorry

open Matrix LeanGeometry.Exterior

variable {n : ℕ}

example (i : Fin n) (A : M n) :
    columnCreate i A = ∑ j, A j i • create j := columnCreate_apply i A

example (A : M n) (I J : Finset (Fin n)) :
    lift A I J = ((J.sort (· ≤ ·)).map (fun i ↦ columnCreate i A)).prod I ∅ := rfl

example (A : M n) (I : Finset (Fin n)) :
    lift A I ∅ = if I = ∅ then 1 else 0 := lift_apply_empty A I

example (A : M n) (i : Fin n) :
    columnCreate i A * columnCreate i A = 0 := columnCreate_sq A i

example (A : M n) (i : Fin n) :
    lift A * create i = columnCreate i A * lift A := lift_mul_create_eq A i

example (A : M n) (i : Fin n) :
    lift A * create i = ∑ j, A j i • (create j * lift A) := lift_mul_create A i

example (X : Spin n) (T : Fin n → Spin n)
    (h₀ : ∀ I, X I ∅ = 0) (h : ∀ i, X * create i = T i * X) : X = 0 :=
  eq_zero_of_mul_create X T h₀ h

example (A : M n) (X : Spin n)
    (h₀ : ∀ I, X I ∅ = if I = ∅ then 1 else 0)
    (h : ∀ i, X * create i = columnCreate i A * X) : lift A = X :=
  lift_unique A X h₀ h

example (n : ℕ) : lift (1 : M n) = 1 := lift_one n

example (A B : M n) (i : Fin n) :
    lift A * columnCreate i B = columnCreate i (A * B) * lift A := lift_mul_columnCreate A B i

example (A B : M n) : lift (A * B) = lift A * lift B := lift_mul A B

example (A : M n) {I J : Finset (Fin n)} (h : I.card ≠ J.card) : lift A I J = 0 :=
  lift_apply_of_card_ne A h

example (A : M n) (i : Fin n) :
    annihilate i * lift A = ∑ j, A i j • (lift A * annihilate j) := annihilate_mul_lift A i

example (A : M n) : lift Aᴴ = (lift A)ᴴ := lift_conjTranspose A

assert_no_sorry columnCreate
assert_no_sorry columnCreate_apply
assert_no_sorry lift
assert_no_sorry lift_apply_empty
assert_no_sorry columnCreate_sq
assert_no_sorry lift_mul_create_eq
assert_no_sorry lift_mul_create
assert_no_sorry eq_zero_of_mul_create
assert_no_sorry lift_unique
assert_no_sorry lift_one
assert_no_sorry lift_mul_columnCreate
assert_no_sorry lift_mul
assert_no_sorry lift_apply_of_card_ne
assert_no_sorry annihilate_mul_lift
assert_no_sorry lift_conjTranspose

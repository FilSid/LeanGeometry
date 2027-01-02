import Std

theorem leSum (n m : Nat) : n ≤ n + m := by
  exact Nat.le_add_right n m

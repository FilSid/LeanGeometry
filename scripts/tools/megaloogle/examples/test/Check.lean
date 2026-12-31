module
import Doubles

example (n : Nat) : Doubles.twice n = 2 * n := by
  exact Doubles.twice_eq n

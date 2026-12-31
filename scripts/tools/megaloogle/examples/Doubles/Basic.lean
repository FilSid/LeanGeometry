module
namespace Doubles

/-- Double a natural number by addition. -/
public def twice (n : Nat) := n + n

/-- Doubling agrees with multiplication by two. -/
public theorem twice_eq (n : Nat) : twice n = 2 * n :=
  (Nat.two_mul n).symm

public theorem twice_zero : twice 0 = 0 :=
  twice_eq 0

end Doubles

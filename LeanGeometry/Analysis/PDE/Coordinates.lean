/-
Adapted by LeanGeometry from the statements and conventions of EllipticRegularityLean
by Scott Armstrong, Tuomo Kuusi and Amélie Loher, Apache-2.0.
Source 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002. See docs/elliptic-integration.md
for the original paths, proof changes and compatibility limits.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Native PDE coordinates

The two coordinate abbreviations retain the interface of
EllipticRegularityLean, PDEFoundation/Ambient/Basic.lean at 1e29da02.
In particular the norm on vectors is the product supremum norm.
-/

@[expose] public section

namespace PDE

/-- Native real coordinates with the product topology and product volume. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Square matrices acting on the coordinate space. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

end PDE

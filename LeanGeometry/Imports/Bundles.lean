module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import QinCompat.Geometry.Connection.Trivial

/-!
# Bundle connections

Use Mathlib's `CovariantDerivative` API. On a finite-dimensional real
`C²` manifold with a `C¹` Riemannian metric, `leviCivitaConnection` in that
namespace constructs the connection on the tangent bundle.
For a trivial vector bundle, Qin's `CovariantDerivative.trivial_apply`
computes its canonical connection using the manifold derivative of a section.
-/

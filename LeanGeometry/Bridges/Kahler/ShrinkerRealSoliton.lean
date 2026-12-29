module

public import LeanGeometry.Bridges.Kahler.ShrinkerRealBilinear
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisBracket

/-! # The soliton equation on real tangent vectors

The Kähler form convention has coefficient a on the metric in the
real equation. Neither the metric nor the potential is rescaled.
-/

public section
namespace LeanGeometry.Kahler

open KAWA DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
  {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "J" => realEuclideanModel n

/-- The real Hessian and Ricci tensor evaluated on the same Riemannian
metric and potential as the original shrinker. -/
theorem IsKahlerRicciShrinker.real_equation (hs : IsKahlerRicciShrinker w f a)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w)
    (x : X) (u v : TangentSpace J x) :
    ricciTensor g x u v + hessFun g f x u v = a * g.inner x u v := by
  rw [← ricciFun_eq_ricciTensor_of_basis_identity g x (chartRiemannBasisIdentity_LeviCivita g x)]
  exact hs.real_bilinear_equation hg x u v

end LeanGeometry.Kahler

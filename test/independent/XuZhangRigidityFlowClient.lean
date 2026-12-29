module

import LeanGeometry.Bridges.Kahler.ConstantScalarFlow
import LeanGeometry.Bridges.Kahler.ShrinkerRealScalar
import LeanGeometry.Bridges.Kahler.ShrinkerRealSoliton
import LeanGeometry.Geometry.Kahler.ConstantScalarGradient
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open Filter
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold

namespace RigidityReview

theorem backward_ricci {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x y, metricScalarAt (realMetricOfPositive w hs.positive) x =
      metricScalarAt (realMetricOfPositive w hs.positive) y) :
    (∀ x (u : TangentSpace (realEuclideanModel n) x),
      0 ≤ ricciTensor (realMetricOfPositive w hs.positive) x u u) ∧
    ∃ (c : ℝ) (Φ : Flow ℝ X),
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) Set.univ) ∧
      (∀ x, hs.positive.gradientSq f x = 2 * a * f x - c) ∧
      (∀ t x, f (Φ t x) = c / (2 * a) + Real.exp (2 * a * t) * (f x - c / (2 * a))) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ u v : Fin n → ℂ,
        (∀ t, HasDerivAt (fun r ↦ pullbackPairing w (Φ r) e z u v)
          (2 * (Real.exp (2 * a * t) * (ddC n X f).val e z ![u,v])) t) ∧
        (∀ t, a * pullbackPairing w (Φ t) e z u v =
          hs.positive.ricci.val e z ![u,v] + Real.exp (2 * a * t) * (ddC n X f).val e z ![u,v]) ∧
        Tendsto (fun t ↦ a * pullbackPairing w (Φ t) e z u v) atBot
          (𝓝 (hs.positive.ricci.val e z ![u,v])) := by
  obtain ⟨p⟩ := ‹ConnectedSpace X›.toNonempty
  have hg := realMetricOfPositive_inner w hs.positive
  have hc' (x : X) : hs.positive.scalar x = hs.positive.scalar p := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
    rw [← hs.positive.metricScalarAt_eq_two_mul_scalar hg x,
      ← hs.positive.metricScalarAt_eq_two_mul_scalar hg p]
    exact hc x p
  obtain ⟨c, Φ, hid, _, hγ, _, _, hp, hev⟩ := hs.exists_gradient_flow_of_constant_scalar hc'
  refine ⟨?_, c, Φ, hγ, hid, hp, hev⟩
  intro x u
  rw [← ricciFun_eq_ricciTensor_of_basis_identity _ _ (chartRiemannBasisIdentity_LeviCivita _ _),
    hs.positive.ricciFun_eq_realMetricAt hg,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, realMetricAt_apply]
  exact hs.ricci_nonneg_of_constant_scalar_via_flow hc' (achart (Fin n → ℂ) x)
    ((chartAt (Fin n → ℂ) x).map_source (mem_chart_source _ _)) _

assert_no_sorry backward_ricci
#print axioms backward_ricci
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_gradient_flow_of_constant_scalar
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.ricci_nonneg_of_constant_scalar_via_flow
#print axioms LeanGeometry.Kahler.IsPositiveForm.exists_global_gradient_curve_of_affine_gradientSq
#print axioms LeanGeometry.Kahler.IsPositiveForm.pullbackPairing_of_shifted_homogeneous
#print axioms LeanGeometry.Kahler.IsPositiveForm.potential_eq_of_affine_gradientSq

end RigidityReview

module

import LeanGeometry.Bridges.Kahler.ShrinkerDistanceSupport
import LeanGeometry.Bridges.Kahler.ShrinkerDistanceSupportGeodesic
import LeanGeometry.Bridges.Kahler.ShrinkerDistanceSupportTrace
import Mathlib.Util.AssertNoSorry

open Bundle Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator LeanGeometry.Riemannian
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

example (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hc : RiemannianMetricComplete g) {a : ℝ}
    (hf : ∀ x (v : TangentSpace I x), a * g.inner x v v ≤
      ricciTensor g x v v + hessFun g f x v v) (o : M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : M, 3 * δ ≤ (riemannianEDistOf g o x).toReal →
      ∃ ρ : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ ρ x ∧
        ρ x = (riemannianEDistOf g o x).toReal ∧
        (∀ᶠ y in 𝓝 x, (riemannianEDistOf g o y).toReal ≤ ρ y) ∧
        (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) ρ y) ∧
        MDifferentiableAt I I.tangent (T% fun y : M => gradientFun g ρ y) x ∧
        g.inner x (gradientFun g ρ x) (gradientFun g ρ x) = 1 ∧
        laplacian (leviCivitaConnection g) g ρ x -
          g.inner x (gradFun g f x) (gradientFun g ρ x) ≤
          C - a * (riemannianEDistOf g o x).toReal :=
  exists_weighted_distance_upper_support g f hc hf o hδ

assert_no_sorry LeanGeometry.Riemannian.exists_weighted_distance_upper_support
assert_no_sorry LeanGeometry.Riemannian.CalabiTail.exp_eq
assert_no_sorry LeanGeometry.Riemannian.exists_calabiTail_of_minimizing_vector
assert_no_sorry LeanGeometry.Riemannian.CalabiTail.calabi_support_of_frame
assert_no_sorry LeanGeometry.Riemannian.CalabiTail.inner_grad_support_eq_deriv
assert_no_sorry LeanGeometry.Riemannian.intrinsicJacobi_linearIndependent_of_not_conj
assert_no_sorry LeanGeometry.Riemannian.tailCurve_eq
assert_no_sorry LeanGeometry.Riemannian.minSegment_edist
assert_no_sorry LeanGeometry.Riemannian.minSegment_tail_edist
assert_no_sorry LeanGeometry.Riemannian.tail_not_conj_of_min
assert_no_sorry LeanGeometry.Riemannian.tail_no_conj
assert_no_sorry LeanGeometry.Riemannian.deriv_comp_eq_inner_grad_velocity
assert_no_sorry LeanGeometry.Riemannian.deriv2_comp_geo_at
assert_no_sorry LeanGeometry.Riemannian.deriv2_comp_geo
assert_no_sorry LeanGeometry.Riemannian.deriv2_geo_on_at
assert_no_sorry LeanGeometry.Riemannian.deriv2_comp_geo_on
assert_no_sorry LeanGeometry.Riemannian.hessTensorAt_apply
assert_no_sorry LeanGeometry.Riemannian.lap_eq_hess_on
assert_no_sorry LeanGeometry.Riemannian.branchDeriv2_zero
assert_no_sorry LeanGeometry.Riemannian.branchHess_radial
assert_no_sorry LeanGeometry.Riemannian.branchLap_eq_mean
assert_no_sorry LeanGeometry.Riemannian.sum_apply_self_eq_line_add_orthogonalBasis
assert_no_sorry LeanGeometry.Riemannian.trace_eq_line_add

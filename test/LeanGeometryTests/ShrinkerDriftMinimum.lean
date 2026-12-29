module

import LeanGeometry.Bridges.Kahler.ShrinkerDriftMinimum
import Mathlib.Util.AssertNoSorry

open LeanGeometry
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {x : M} (v : TangentSpace I x)
    (hu : ContMDiffAt I 𝓘(ℝ) ∞ u x) (hm : IsLocalMin u x) :
    0 ≤ laplacian (leviCivitaConnection g) g u x - g.inner x v (gradientFun g u x) :=
  laplacian_sub_inner_nonneg_of_isLocalMin g v hu hm

example (g : SmoothRiemannianMetric I M)
    {u ρ : M → ℝ} {φ : ℝ → ℝ} {x : M} (v : TangentSpace I x)
    (hu : ContMDiffAt I 𝓘(ℝ) ∞ u x) (hρ : ContMDiffAt I 𝓘(ℝ) ∞ ρ x)
    (hφ : ContDiffAt ℝ ∞ φ (ρ x)) (hm : IsLocalMin (fun y ↦ u y + φ (ρ y)) x) :
    -(laplacian (leviCivitaConnection g) g u x - g.inner x v (gradientFun g u x)) ≤
      deriv φ (ρ x) *
        (laplacian (leviCivitaConnection g) g ρ x - g.inner x v (gradientFun g ρ x)) +
      deriv (deriv φ) (ρ x) * g.inner x (gradientFun g ρ x) (gradientFun g ρ x) :=
  laplacian_sub_inner_le_of_isLocalMin_add_comp g v hu hρ hφ hm

assert_no_sorry LeanGeometry.laplacian_sub_inner_nonneg_of_isLocalMin
assert_no_sorry LeanGeometry.laplacian_sub_inner_le_of_isLocalMin_add_comp

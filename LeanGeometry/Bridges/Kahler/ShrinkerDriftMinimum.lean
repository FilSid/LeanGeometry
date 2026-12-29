module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum
import Mathlib.Tactic.Linarith

/-! # Drift Laplacians at a lower contact

The drift at a contact point can be arbitrary. A lower test function
built from an upper support for the distance need only be smooth at
the contact point. No coordinate regularity at the cut locus is used.
-/

public section
namespace LeanGeometry

open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem eventually_mdiff_of_smooth {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) ∞ u x) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) u y := by
  have h : ContMDiffAt I 𝓘(ℝ) 1 u x := hu.of_le (by simp)
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp h] with y hy
  exact hy.mdifferentiableAt (by decide)

/-- A smooth function has nonnegative drift Laplacian at a local minimum. -/
theorem laplacian_sub_inner_nonneg_of_isLocalMin (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {x : M} (v : TangentSpace I x)
    (hu : ContMDiffAt I 𝓘(ℝ) ∞ u x) (hm : IsLocalMin u x) :
    0 ≤ laplacian (leviCivitaConnection g) g u x - g.inner x v (gradientFun g u x) := by
  have hd := hu.mdifferentiableAt (by simp)
  rw [gradientFun_eq_zero_of_isLocalMin g hm hd, map_zero, sub_zero]
  exact laplacian_nonneg_at_spatial_min_of_metricCompatible _ g
    (by simpa [leviCivitaConnection] using leviCivitaConnection_isMetricCompatible g)
    hm hd (eventually_mdiff_of_smooth hu)
    ((gradientFun_contMDiffAt g hu).mdifferentiableAt (by simp))

/-- Comparison with a test function of one smooth scalar at a lower contact. -/
theorem laplacian_sub_inner_le_of_isLocalMin_add_comp (g : SmoothRiemannianMetric I M)
    {u ρ : M → ℝ} {φ : ℝ → ℝ} {x : M} (v : TangentSpace I x)
    (hu : ContMDiffAt I 𝓘(ℝ) ∞ u x) (hρ : ContMDiffAt I 𝓘(ℝ) ∞ ρ x)
    (hφ : ContDiffAt ℝ ∞ φ (ρ x)) (hm : IsLocalMin (fun y ↦ u y + φ (ρ y)) x) :
    -(laplacian (leviCivitaConnection g) g u x - g.inner x v (gradientFun g u x)) ≤
      deriv φ (ρ x) *
        (laplacian (leviCivitaConnection g) g ρ x - g.inner x v (gradientFun g ρ x)) +
      deriv (deriv φ) (ρ x) * g.inner x (gradientFun g ρ x) (gradientFun g ρ x) := by
  have hp : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ φ (ρ y)) x := hφ.comp_contMDiffAt hρ
  have h := laplacian_sub_inner_nonneg_of_isLocalMin g (u := fun y ↦ u y + φ (ρ y)) v (hu.add hp) hm
  have hd := eventually_mdiff_of_smooth hu
  have hd' := eventually_mdiff_of_smooth hp
  have hdρ := eventually_mdiff_of_smooth hρ
  have hs : ∀ᶠ z in 𝓝 (ρ x), DifferentiableAt ℝ φ z := by
    have h₁ : ContDiffAt ℝ 1 φ (ρ x) := hφ.of_le (by simp)
    filter_upwards [h₁.eventually (by decide)] with z hz
    exact hz.differentiableAt (by decide)
  have hs' : DifferentiableAt ℝ (deriv φ) (ρ x) :=
    (hφ.derivWithin (m := 1) (by simp)).differentiableAt (by simp)
  rw [laplacian_add_at _ _ hd hd'
        ((gradientFun_contMDiffAt _ hu).mdifferentiableAt (by simp))
        ((gradientFun_contMDiffAt _ hp).mdifferentiableAt (by simp)),
      gradientFun_add g hd.self_of_nhds hd'.self_of_nhds,
      laplacian_comp_of_eventually_differentiable _ g hs hs' hdρ
        ((gradientFun_contMDiffAt _ hρ).mdifferentiableAt (by simp)),
      gradientFun_comp g hs.self_of_nhds hdρ.self_of_nhds, map_add, map_smul, smul_eq_mul] at h
  linarith only [h]

end LeanGeometry

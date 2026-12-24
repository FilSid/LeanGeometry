module

import LeanGeometry.GMT.QValued.Frequency
import LeanGeometry.GMT.QValued.DLSFrequencyExamples
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedFrequency
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} [NeZero m] {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
  {x : Source m} {r R : ℝ}

example {g : Source m → ℝ} (hg : IntegrableOn g (ball x R)) :
    (∫ y in ball x R, g y) = ∫ t in Ioo 0 R, t^(m-1) *
      ∫ θ : sphere (0 : Source m) 1, g (x + t • (θ : Source m))
        ∂(volume : Measure (Source m)).toSphere :=
  dls_integral_ball_spheres hg

example (hb : IsBounded (Ω : Set (Source m))) (hm : IsDirMinimizing Ω f)
    (hd : ∀ᵐ y ∂volume.restrict (Ω : Set (Source m)), HasApproxQFDerivAt f (a y) (L y) y)
    (hx : ball x R ⊆ (Ω : Set (Source m))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 R),
      ((m:ℝ) - 2) * dlsBallEnergy f x t =
        t * dlsSurfaceIntegral x t (fun y => dlsSheetEnergy (L y)) -
          2 * t * dlsSurfaceIntegral x t (fun y => dlsNormalEnergy x y (L y)) ∧
      dlsBallEnergy f x t =
        dlsSurfaceIntegral x t (fun y => dlsNormalPairing x y (a y) (L y)) :=
  dls_proposition_3_2 hb hm hd hx

example (hb : IsBounded (Ω : Set (Source m))) (hm : IsDirMinimizing Ω f)
    (hc : ContinuousOn f Ω) (hx : ball x R ⊆ (Ω : Set (Source m))) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (dlsHeight f x)
      (((m:ℝ) - 1) / r * dlsHeight f x r + 2 * dlsBallEnergy f x r) r :=
  dls_hasDerivAt_height hb hm hc hx hr

example (hb : IsBounded (Ω : Set (Source m))) (hm : IsDirMinimizing Ω f)
    (hc : ContinuousOn f Ω) (hR : 0 < R) (hx : ball x R ⊆ (Ω : Set (Source m))) :
    (∃ t ∈ Ioo 0 R, ∀ y ∈ ball x t, f y = Sym.replicate Q 0) ∨
    ((∀ t ∈ Ioo 0 R, 0 < dlsHeight f x t ∧ 0 ≤ dlsFrequency f x t) ∧
      (∀ s ∈ Ioo 0 R, ∀ t ∈ Ioo 0 R, AbsolutelyContinuousOnInterval (dlsFrequency f x) s t) ∧
      MonotoneOn (dlsFrequency f x) (Ioo 0 R) ∧
      ∃ α : ℝ, 0 ≤ α ∧ (∀ t ∈ Ioo 0 R, α ≤ dlsFrequency f x t) ∧
        Tendsto (dlsFrequency f x) (𝓝[>] 0) (𝓝 α)) :=
  dls_theorem_3_15 hb hm hc hR hx

example (hb : IsBounded (Ω : Set (Source m))) (hm : IsDirMinimizing Ω f)
    (hc : ContinuousOn f Ω) (hx : ball x R ⊆ (Ω : Set (Source m)))
    (hp : ∀ t ∈ Ioo 0 R, 0 < dlsHeight f x t) {t : ℝ}
    (hr : 0 < r) (hrt : r ≤ t) (htR : t < R) :
    let H := dlsNormalizedHeight f x
    let D := dlsNormalizedEnergy f x
    let I := dlsFrequency f x
    ((r/t) ^ (2*I t) * H t ≤ H r ∧ H r ≤ (r/t) ^ (2*I r) * H t) ∧
    (0 < I t → I r / I t * (r/t) ^ (2*I t) * D t ≤ D r ∧
      D r ≤ (r/t) ^ (2*I r) * D t) :=
  dls_corollary_3_18 hb hm hc hx hp hr hrt htR

-- The exponent in (3.44) must be signed in dimension one.
example (F : Source 1 → Sym (Source n) Q) (z : Source 1) (t : ℝ) :
    dlsNormalizedEnergy F z t = t * dlsBallEnergy F z t := by
  unfold dlsNormalizedEnergy
  norm_num [show ((↑(1 : ℕ) : ℝ) - 2) = -1 by norm_num, Real.rpow_neg_one, mul_comm]

example (s : ℝ) (h : s ∈ Ioo (1:ℝ) 2) :
    deriv (fun z => Real.log (dlsNormalizedHeight dlsPlaneId 0 z)) s ≠
      2 * dlsFrequency dlsPlaneId 0 1 / 1 :=
  dls_formula_3_42_counterexample.2.2.2 s h

assert_no_sorry LeanGeometry.QValued.dls_formula_3_42_counterexample

example : dlsFrequency dlsPlaneId 0 1 = 1 := dlsPlaneId_frequency one_pos

assert_no_sorry LeanGeometry.QValued.dlsSurfaceIntegral
assert_no_sorry LeanGeometry.QValued.dls_dist_polar
assert_no_sorry LeanGeometry.QValued.dls_volumeIoiPow_ae
assert_no_sorry LeanGeometry.QValued.dls_volumeIoiPow_integrable
assert_no_sorry LeanGeometry.QValued.dls_polar_mp
assert_no_sorry LeanGeometry.QValued.dls_ae_spheres
assert_no_sorry LeanGeometry.QValued.dls_integrable_spheres
assert_no_sorry LeanGeometry.QValued.dls_integral_ball_spheres
assert_no_sorry LeanGeometry.QValued.dls_ball_integral_ac
assert_no_sorry LeanGeometry.QValued.dls_radial_testing
assert_no_sorry LeanGeometry.QValued.dlsBallEnergy
assert_no_sorry LeanGeometry.QValued.dlsHeight
assert_no_sorry LeanGeometry.QValued.dlsFrequency
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.dlsBallEnergy_eq
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.hasBallEnergy
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.sobolev
assert_no_sorry LeanGeometry.QValued.dls_ball_energy_eq
assert_no_sorry LeanGeometry.QValued.dls_height_nonneg
assert_no_sorry LeanGeometry.QValued.dls_frequency_nonneg
assert_no_sorry LeanGeometry.QValued.dls_ball_energy_ac
assert_no_sorry LeanGeometry.QValued.dls_weak_partial_norm_sq
assert_no_sorry LeanGeometry.QValued.dls_ae_radii
assert_no_sorry LeanGeometry.QValued.dls_ball_flux
assert_no_sorry LeanGeometry.QValued.dls_surface_dist_mul
assert_no_sorry LeanGeometry.QValued.dls_integrable_dist_mul
assert_no_sorry LeanGeometry.QValued.dls_ae_height_identity
assert_no_sorry LeanGeometry.QValued.dls_height_continuous
assert_no_sorry LeanGeometry.QValued.dls_height_identity
assert_no_sorry LeanGeometry.QValued.dls_hasDerivAt_height
assert_no_sorry LeanGeometry.QValued.dls_zero_of_height_eq_zero
assert_no_sorry LeanGeometry.QValued.dls_surface_sub_mul
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_2
assert_no_sorry LeanGeometry.QValued.dlsTangentialEnergy
assert_no_sorry LeanGeometry.QValued.dls_ae_tangential_energy
assert_no_sorry LeanGeometry.QValued.dls_planar_equipartition
assert_no_sorry LeanGeometry.QValued.dls_ae_radial_defect
assert_no_sorry LeanGeometry.QValued.dls_limit_at_zero
assert_no_sorry LeanGeometry.QValued.dls_ac_le
assert_no_sorry LeanGeometry.QValued.dls_ac_monotone
assert_no_sorry LeanGeometry.QValued.dls_height_contDiff
assert_no_sorry LeanGeometry.QValued.dls_frequency_ac
assert_no_sorry LeanGeometry.QValued.dls_frequency_derivative
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_15
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_15_counterexample
assert_no_sorry LeanGeometry.QValued.dlsPlaneId
assert_no_sorry LeanGeometry.QValued.dlsPlaneId_minimizing
assert_no_sorry LeanGeometry.QValued.dlsPlaneId_derivative
assert_no_sorry LeanGeometry.QValued.dlsPlaneId_energy
assert_no_sorry LeanGeometry.QValued.dlsPlaneId_frequency
assert_no_sorry LeanGeometry.QValued.dls_formula_3_22_counterexample
assert_no_sorry LeanGeometry.QValued.dls_formula_3_41_counterexample
assert_no_sorry LeanGeometry.QValued.dlsNormalizedHeight
assert_no_sorry LeanGeometry.QValued.dlsNormalizedEnergy
assert_no_sorry LeanGeometry.QValued.dls_normalized_energy_eq
assert_no_sorry LeanGeometry.QValued.dls_log_height_derivative
assert_no_sorry LeanGeometry.QValued.dls_log_growth
assert_no_sorry LeanGeometry.QValued.dls_corollary_3_18

end LeanGeometryTests.QValuedFrequency

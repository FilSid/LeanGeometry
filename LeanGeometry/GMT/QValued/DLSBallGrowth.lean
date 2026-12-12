module

public import LeanGeometry.GMT.QValued.DLSPolar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # Absolute continuity and radial derivative of the ball integral

Applies in particular to the Dirichlet energy in DLS Definition 3.13.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Metric
open scoped Topology
variable {m : ℕ} [NeZero m] {x : Source m} {R : ℝ} {e : Source m → ℝ}

private theorem ball_eq_primitive (he : IntegrableOn e (ball x R))
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    (∫ t in (0:ℝ)..r, dlsSurfaceIntegral x t e) = ∫ y in ball x r, e y := by
  rw [intervalIntegral.integral_of_le hr.1, dls_integral_ball_spheres
    (he.mono_set (ball_subset_ball hr.2)), setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- The ball integral is absolutely continuous all the way to the center.
Its derivative is the surface integral for almost every radius. -/
theorem dls_ball_integral_ac (hR : 0 ≤ R) (he : IntegrableOn e (ball x R)) :
    AbsolutelyContinuousOnInterval (fun r => ∫ y in ball x r, e y) 0 R ∧
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      HasDerivAt (fun t => ∫ y in ball x t, e y) (dlsSurfaceIntegral x r e) r := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hR).mpr
    (dls_integrable_spheres he).2
  constructor
  · apply (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).congr
    rw [uIcc_of_le hR]
    exact fun _ hr => ball_eq_primitive he hr
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hi.ae_hasDerivAt_integral] with r h hr
    have hu : r ∈ uIcc 0 R := Icc_subset_uIcc (Ioo_subset_Icc_self hr)
    apply (h hu 0 left_mem_uIcc).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact (ball_eq_primitive he (Ioo_subset_Icc_self ht)).symm

end LeanGeometry.QValued

module

import LeanGeometry.GMT.QValued.DLSComplexInterior
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedRootInterior
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open MeasureTheory
example {n Q : ℕ} [NeZero n] (hQ : 0 < Q) {ζ : ℂ → Source n}
    {A : ℂ → ℂ →L[ℝ] Source n} (hζ : DLSBallGradient ζ A) :
    HasDirichletEnergy (ball (0:Source 2) 1) (rollDisk Q ζ ∘ dlsPlane.symm)
      (∫ z in ball (0:ℂ) 1, dlsPlaneDensity (A z)) :=
  dls_lemma_3_12_interior hQ hζ

example {n Q : ℕ} [NeZero n] (hQ : 0 < Q) {ζ : Source 2 → Source n}
    {G : Fin 2 → Source 2 → Source n}
    (hζ : DLSVectorGradient (dlsUnitBall (Source 2)) 2 ζ G) :
    HasDirichletEnergy (ball (0:Source 2) 1)
      (rollDisk Q (ζ ∘ dlsPlane) ∘ dlsPlane.symm)
      (∫ x in ball (0:Source 2) 1, ∑ j, ‖G j x‖^2) :=
  dls_lemma_3_12_columns hQ hζ

end

assert_no_sorry LeanGeometry.QValued.dlsUnitBall
assert_no_sorry LeanGeometry.QValued.DLSBallGradient
assert_no_sorry LeanGeometry.QValued.dls_ball_measurePreserving
assert_no_sorry LeanGeometry.QValued.dls_ball_locallyIntegrable
assert_no_sorry LeanGeometry.QValued.DLSBallGradient.isometry
assert_no_sorry LeanGeometry.QValued.DLSBallGradient.clm
assert_no_sorry LeanGeometry.QValued.dlsRootRotation
assert_no_sorry LeanGeometry.QValued.dlsRootRotation_apply
assert_no_sorry LeanGeometry.QValued.dlsRootRotation_differential
assert_no_sorry LeanGeometry.QValued.DLSBallGradient.power_rotation
assert_no_sorry LeanGeometry.QValued.dlsDescend
assert_no_sorry LeanGeometry.QValued.DLSBallGradient.descend_pullback
assert_no_sorry LeanGeometry.QValued.dlsPowerJac
assert_no_sorry LeanGeometry.QValued.dlsPowerJac_le
assert_no_sorry LeanGeometry.QValued.dlsPowerJac_sector
assert_no_sorry LeanGeometry.QValued.dlsPowerJac_integral
assert_no_sorry LeanGeometry.QValued.dlsPowerJac_memLp
assert_no_sorry LeanGeometry.QValued.DLSBallGradient.integrable_density
assert_no_sorry LeanGeometry.QValued.DLSBallGradient.descend_density
assert_no_sorry LeanGeometry.QValued.DLSBallGradient.descend_memLp
assert_no_sorry LeanGeometry.QValued.DLSBallGradient.descend_energy
assert_no_sorry LeanGeometry.QValued.DLSBallGradient.descend
assert_no_sorry LeanGeometry.QValued.dlsPlane
assert_no_sorry LeanGeometry.QValued.DLSBallGradient.to_vector
assert_no_sorry LeanGeometry.QValued.DLSVectorGradient.to_disk
assert_no_sorry LeanGeometry.QValued.DLSBallGradient.root_orbit
assert_no_sorry LeanGeometry.QValued.DLSVectorGradient.pointed_isometry
assert_no_sorry LeanGeometry.QValued.forgetLabels_pointed_isometry
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_12_interior
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_12_columns

end LeanGeometryTests.QValuedRootInterior

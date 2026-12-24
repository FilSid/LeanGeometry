module

import LeanGeometry.GMT.QValued.DLSComplexEnergy
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedComplexEnergy
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open MeasureTheory
example {Q n : ℕ} (hQ : 0 < Q) (ζ : ℂ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    rollDisk Q ζ (Complex.exp ((t:ℂ) * Complex.I)) =
      rollCircle Q (fun θ => ζ (Complex.exp ((θ:ℂ) * Complex.I))) t :=
  rollDisk_circle hQ ζ t

example {Q n : ℕ} (hQ : 0 < Q) (ζ : ℂ → EuclideanSpace ℝ (Fin n))
    (hd : ∀ᵐ z ∂volume.restrict (ball (0:ℂ) 1), DifferentiableAt ℝ ζ z)
    (hi : IntegrableOn (fun z => dlsPlaneDensity (fderiv ℝ ζ z)) (ball (0:ℂ) 1)) :
    (∫ x in ball (0:ℂ) 1, ∑ i : Fin Q, dlsPlaneDensity (fderiv ℝ (ζ ∘ dlsRootBranch i) x)) =
      ∫ z in ball (0:ℂ) 1, dlsPlaneDensity (fderiv ℝ ζ z) :=
  dls_complex_branch_energy hQ ζ hd hi

end

assert_no_sorry LeanGeometry.QValued.dls_ae_slitPlane
assert_no_sorry LeanGeometry.QValued.dlsRootBranch_quasiMeasurePreserving
assert_no_sorry LeanGeometry.QValued.dlsRootBranch_hasDerivAt
assert_no_sorry LeanGeometry.QValued.dlsPlaneDensity
assert_no_sorry LeanGeometry.QValued.dlsPlaneDensity_mul
assert_no_sorry LeanGeometry.QValued.dlsRootDifferential
assert_no_sorry LeanGeometry.QValued.dlsPlaneDensity_root
assert_no_sorry LeanGeometry.QValued.dlsRootDifferential_energy
assert_no_sorry LeanGeometry.QValued.dls_complex_branch_energy
assert_no_sorry LeanGeometry.QValued.dlsRootBranch
assert_no_sorry LeanGeometry.QValued.dlsRootBranch_pow
assert_no_sorry LeanGeometry.QValued.dlsRootBranch_measurable
assert_no_sorry LeanGeometry.QValued.dlsRootBranch_injective
assert_no_sorry LeanGeometry.QValued.dlsRootBranch_mem_disk
assert_no_sorry LeanGeometry.QValued.dlsRootSector
assert_no_sorry LeanGeometry.QValued.dlsRootSector_measurable
assert_no_sorry LeanGeometry.QValued.dlsRootSector_disjoint
assert_no_sorry LeanGeometry.QValued.dlsRootSector_union
assert_no_sorry LeanGeometry.QValued.dlsRootSector_injOn
assert_no_sorry LeanGeometry.QValued.dlsRootSector_image
assert_no_sorry LeanGeometry.QValued.dlsPowerDifferential
assert_no_sorry LeanGeometry.QValued.dlsPower_hasFDerivAt
assert_no_sorry LeanGeometry.QValued.dlsPowerDifferential_det
assert_no_sorry LeanGeometry.QValued.dls_disk_restrict_ne
assert_no_sorry LeanGeometry.QValued.dlsRootBranch_integral
assert_no_sorry LeanGeometry.QValued.dlsRootBranch_integral_sum
assert_no_sorry LeanGeometry.QValued.dlsRootOrbit
assert_no_sorry LeanGeometry.QValued.dlsRootOrbit_pow
assert_no_sorry LeanGeometry.QValued.dlsRootOrbit_injective
assert_no_sorry LeanGeometry.QValued.dlsRootOrbit_nthRoots
assert_no_sorry LeanGeometry.QValued.dls_card_nthRoots
assert_no_sorry LeanGeometry.QValued.rollDisk
assert_no_sorry LeanGeometry.QValued.rollDisk_zero
assert_no_sorry LeanGeometry.QValued.rollDisk_labels
assert_no_sorry LeanGeometry.QValued.rollDisk_cpow_labels
assert_no_sorry LeanGeometry.QValued.dlsRootOrbit_angle
assert_no_sorry LeanGeometry.QValued.rollDisk_circle
assert_no_sorry LeanGeometry.QValued.rollDisk_boundary_energy

end LeanGeometryTests.QValuedComplexEnergy

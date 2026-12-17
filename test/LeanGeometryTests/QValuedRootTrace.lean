module

import LeanGeometry.GMT.QValued.DLSComplexTrace
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedRootTrace
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open MeasureTheory
example {n Q : ℕ} [NeZero n] (hQ : 0 < Q)
    {ζ a : Source 2 → Source n} {G : Fin 2 → Source 2 → Source n}
    (hζ : DLSVectorGradient (dlsUnitBall (Source 2)) 2 ζ G)
    (ha : HasSobolevTrace (dlsUnitBall (Source 2))
      (fun x => Sym.replicate 1 (ζ x)) (fun x => Sym.replicate 1 (a x)))
    (hc : AbsolutelyContinuousOnInterval (a ∘ dlsUnitCircle) 0 (2 * Real.pi))
    (hd : MemLp (deriv (a ∘ dlsUnitCircle)) 2 (volume.restrict (Icc 0 (2 * Real.pi)))) :
    HasDirichletEnergy (ball (0:Source 2) 1) (rollDisk Q (ζ ∘ dlsPlane) ∘ dlsPlane.symm)
      (∫ x in ball (0:Source 2) 1, ∑ j, ‖G j x‖^2) ∧
    HasSobolevTrace (dlsUnitBall (Source 2)) (rollDisk Q (ζ ∘ dlsPlane) ∘ dlsPlane.symm)
      (rollDisk Q (a ∘ dlsPlane) ∘ dlsPlane.symm) ∧
    HasCircleEnergy (rollDisk Q (a ∘ dlsPlane) ∘ dlsPlane.symm ∘ dlsUnitCircle)
      ((1 / (Q:ℝ)) * ∫ t in Icc 0 (2 * Real.pi), ‖deriv (a ∘ dlsUnitCircle) t‖^2) :=
  dls_lemma_3_12 hQ hζ ha hc hd

end

assert_no_sorry LeanGeometry.QValued.dlsRootPoint
assert_no_sorry LeanGeometry.QValued.dlsRootPoint_mem
assert_no_sorry LeanGeometry.QValued.dlsRootPoint_norm
assert_no_sorry LeanGeometry.QValued.dlsRootPoint_density
assert_no_sorry LeanGeometry.QValued.dlsRootPoint_ae
assert_no_sorry LeanGeometry.QValued.rollDisk_one
assert_no_sorry LeanGeometry.QValued.dlsVectorTrace_density
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_12_trace
assert_no_sorry LeanGeometry.QValued.dlsUnitCircle
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_12

end LeanGeometryTests.QValuedRootTrace

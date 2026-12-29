module

import LeanGeometry.Bridges.Kahler.DirectImageChart
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler MeasureTheory Function Filter Set
open scoped ENNReal Topology

section

variable {X A B : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    {ν : Measure X}

example (a : OpenPartialHomeomorph X A)
    (ha : ∀ᵐ x ∂ν, x ∈ a.source) : (ν.map a).map a.symm = ν :=
  map_symm_map_of_ae_mem_source a ha

example (ν : Measure X)
    (a : OpenPartialHomeomorph X A) (b : OpenPartialHomeomorph X B) :
    let T := a.symm.trans b
    (((ν.restrict a.source).map a).restrict T.source).map T =
      ((ν.restrict b.source).map b).restrict T.target :=
  map_transition_of_restrict_map ν a b

end

local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

example {d : ℕ} (T : OpenPartialHomeomorph E(d) E(d))
    (hd : ∀ p ∈ T.source, DifferentiableAt ℝ T p)
    {J f g : E(d) → ℝ} (hc : ContinuousOn J T.source)
    (hj : ∀ p ∈ T.source, J p = |(fderiv ℝ T p).det|)
    (hf : ContinuousOn f T.source) (hg : ContinuousOn g T.target)
    (hf0 : ∀ p ∈ T.source, 0 ≤ f p) (hg0 : ∀ p ∈ T.target, 0 ≤ g p)
    (he : ((volume.restrict T.source).withDensity (ENNReal.ofReal ∘ f)).map T =
      (volume.restrict T.target).withDensity (ENNReal.ofReal ∘ g)) :
    EqOn f (fun p ↦ J p * g (T p)) T.source :=
  eqOn_density_mul_jacobian T hd hc hj hf hg hf0 hg0 he

assert_no_sorry LeanGeometry.Kahler.map_symm_map_of_ae_mem_source
assert_no_sorry LeanGeometry.Kahler.map_transition_of_restrict_map
assert_no_sorry LeanGeometry.Kahler.eqOn_density_mul_jacobian

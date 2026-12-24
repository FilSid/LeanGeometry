module

import LeanGeometry.GMT.QValued.DLSLipschitzDeficit
import LeanGeometry.GMT.QValued.DLSMaximumPrinciple
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedMaximum
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

open TauCeti
variable {n m Q : ℕ} {Ω : Opens (Source (m+1))} {f a : Source (m+1) → Sym (Source n) Q}

example (hΩ : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set (Source (m+1))))
    (hf : IsDirMinimizing Ω f) (ha : HasSobolevTrace Ω f a) {T : Sym (Source n) Q} {r : ℝ}
    (hr : 0 ≤ r) (hsep : ENNReal.ofReal (4*r) < dlsSeparation T)
    (hmax : ∀ᵐ x ∂dlsBoundaryMeasure Ω, matchingDist (a x) T ≤ r) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Source (m+1))), matchingDist (f x) T ≤ r :=
  dls_proposition_3_5 hΩ hb hf ha hr hsep hmax

example {θ : Sym (Source n) Q → Sym (Source n) Q} {ψ : Sym (Source n) Q → ℝ}
    (h : ∀ S U, dist (θ S) (θ U) + dist (ψ S) (ψ U) ≤ dist S U)
    (hb : IsBounded (Ω : Set (Source (m+1)))) {D : ℝ}
    (hf : HasDirichletEnergy Ω f D) :
    ∃ (e : ℝ) (w : W1p volume Ω 2), HasDirichletEnergy Ω (θ ∘ f) e ∧
      (W1p.valueL w : Source (m+1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Source (m+1)))] ψ ∘ f ∧
      e + (∫ x in (Ω : Set (Source (m+1))), ‖W1p.gradient w x‖ ^ 2) ≤ D :=
  dls_joint_energy_le h hb hf

assert_no_sorry LeanGeometry.QValued.dls_sobolev_joint_bound
assert_no_sorry LeanGeometry.QValued.dls_joint_energy_le
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.zero_of_joint_contraction
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_5

end LeanGeometryTests.QValuedMaximum

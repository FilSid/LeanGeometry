module

import LeanGeometry.GMT.QValued.Frequency
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedFrequencyClosed
open LeanGeometry.QValued TopologicalSpace Set Metric Bornology Filter Topology
attribute [local instance] matchingMetric

variable {d n Q : ℕ} {Ω : Opens (Source (d+1))}
  {f : Source (d+1) → Sym (Source n) Q} {x : Source (d+1)} {R : ℝ}

example (hb : IsBounded (Ω : Set (Source (d+1)))) (hm : IsDirMinimizing Ω f)
    (hc : ContinuousOn f Ω) (hR : 0 < R) (hx : ball x R ⊆ (Ω : Set (Source (d+1)))) :
    (∃ r ∈ Ioo 0 R, ∀ y ∈ ball x r, f y = Sym.replicate Q 0) ∨
    ((∀ r ∈ Ioo 0 R, 0 < dlsHeight f x r ∧ 0 ≤ dlsFrequency f x r) ∧
      ∃ (g : Source (d+1) → Sym (Source n) Q) (F : ℝ → ℝ),
        HasSobolevTrace ⟨ball x R,isOpen_ball⟩ f g ∧ 0 < dlsHeight g x R ∧
        EqOn F (dlsFrequency f x) (Ioo 0 R) ∧
        MonotoneOn F (Icc 0 R) ∧ AbsolutelyContinuousOnInterval F 0 R ∧
        0 ≤ F 0 ∧ Tendsto (dlsFrequency f x) (𝓝[>] 0) (𝓝 (F 0)) ∧
        F R = R * dlsBallEnergy f x R / dlsHeight g x R ∧
        Tendsto (dlsFrequency f x) (𝓝[<] R) (𝓝 (F R))) :=
  dls_theorem_3_15_closed hb hm hc hR hx

assert_no_sorry LeanGeometry.QValued.dls_theorem_3_15_closed

end LeanGeometryTests.QValuedFrequencyClosed

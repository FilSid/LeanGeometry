module

import LeanGeometry.GMT.QValued.DLSPoincareCoercive
import LeanGeometry.GMT.QValued.DLSPoincareDomain
import LeanGeometry.GMT.QValued.DLSPoincareMetric
import LeanGeometry.GMT.QValued.DLSPoincareScalar
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedPoincare
open LeanGeometry.QValued MeasureTheory Set Filter TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric
variable {d : ℕ} {Ω : Opens (Source (d+1))} {p q : ℝ≥0}
local notation "X" => Source (d+1)
local notation "μ" => volume.restrict (Ω : Set X)

example [Fact (1 ≤ (p : ℝ≥0∞))] (hb : Bornology.IsBounded (Ω : Set X))
    (hc : IsConnected (Ω : Set X)) (h : IsDLSLipschitzDomain Ω)
    (hm : p ≤ ↑(d+1 : ℕ)) (hq : 1 ≤ q)
    (hsub : (p : ℝ)⁻¹ - ((d+1 : ℕ) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : W1p volume Ω p, ∃ c : ℝ,
      MemLp (fun x => W1p.value w x - c) q μ ∧
      (eLpNorm (fun x => W1p.value w x - c) q μ).toReal ≤ C * ‖W1p.gradient w‖ :=
  dls_scalar_poincare hb hc h.charts hm hq hsub

example (Q n : ℕ) [NeZero Q] [NeZero n] (hb : Bornology.IsBounded (Ω : Set X))
    (hc : IsConnected (Ω : Set X)) (h : IsDLSLipschitzDomain Ω)
    (hp : 1 ≤ p) (hm : p < ↑(d+1 : ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → Sym (Source n) Q, MemMetricSobolev Ω p f →
      ∃ b, IsLeastSobolevBound Ω p f b ∧ MemLp (dlsGradientSize b) p μ ∧
        ∃ T, MemLp (fun x => matchingDist (f x) T) (dlsSobolevExponent (d+1) p) μ ∧
        (eLpNorm (fun x => matchingDist (f x) T) (dlsSobolevExponent (d+1) p) μ).toReal ≤
          C * (eLpNorm (dlsGradientSize b) p μ).toReal :=
  dls_proposition_2_12_euclidean Q n hb hc h hp hm

example : dlsSobolevExponent 3 2 = 6 := by
  apply NNReal.eq
  unfold dlsSobolevExponent
  rw [NNReal.coe_div,NNReal.coe_sub (by norm_num)]
  norm_num

assert_no_sorry LeanGeometry.QValued.dls_poincare_modulo_line
assert_no_sorry LeanGeometry.QValued.dls_constant_of_gradient_eq_zero
assert_no_sorry LeanGeometry.QValued.dls_scalar_poincare
assert_no_sorry LeanGeometry.QValued.dls_poincare_of_lipschitz_tests
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.memLp_gradientSize
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.lipschitz_w1p_estimate
assert_no_sorry LeanGeometry.QValued.dls_poincare_domain
assert_no_sorry LeanGeometry.QValued.dlsSobolevExponent
assert_no_sorry LeanGeometry.QValued.dlsSobolevExponent_spec
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_12_euclidean

end LeanGeometryTests.QValuedPoincare

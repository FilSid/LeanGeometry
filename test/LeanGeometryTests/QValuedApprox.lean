module

import LeanGeometry.GMT.QValued.DLSApproxCounterexample
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedApprox
open LeanGeometry.QValued MeasureTheory Filter Metric Set Topology Module TopologicalSpace
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {k n Q : ℕ} {Ω : Opens (Source (k+1))}
local notation "X" => Source (k+1)
local notation "U" => (Ω : Set X)
local notation "ν" => volume.restrict U
example (hb : Bornology.IsBounded U) (hc : IsConnected U)
  (h : IsDLSLipschitzDomain Ω) (hQ : 0 < Q)
  {f : Source (k+1) → Sym (Source n) Q}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞)
    (hf : MemMetricSobolev U p f) :
    ∃ b, IsLeastSobolevBound U p f b ∧ ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ t : ℝ≥0, ∃ g : X → Sym (Source n) Q, LipschitzWith t g ∧
      (t : ℝ≥0∞)^p.toReal * ν (dlsMismatch f g) ≤
      K * ∫⁻ x, ‖Real.sqrt (∑ j, (b j x)^2)‖ₑ^p.toReal ∂ν := by
  obtain ⟨C,A,_,_,H⟩ := dls_proposition_2_5 hb hc h Q hQ
  obtain ⟨b,hb',Hg⟩ := H n p hp ht f hf
  refine ⟨b,hb',(A : ℝ≥0∞) * (C : ℝ≥0∞)^p.toReal,by finiteness,fun t => ?_⟩
  obtain ⟨g,hl,hg,_⟩ := Hg t
  exact ⟨g,hl,hg⟩

example (hb : Bornology.IsBounded U) (hc : IsConnected U)
  (h : IsDLSLipschitzDomain Ω) (hQ : 0 < Q)
  {f : Source (k+1) → Sym (Source n) Q}
    (T : ℕ → Sym (Source n) Q) (hT : DenseRange T) (hf : MemMetricSobolev U ∞ f) :
    ∃ K : ℝ≥0, ∃ g : X → Sym (Source n) Q, LipschitzWith K g ∧ f =ᵐ[ν] g := by
  obtain ⟨C,_,_,_,_,_,H⟩ := dls_proposition_4_4 hb hc h Q hQ
  obtain ⟨u,_,g,_,_,_,_,hl,_,_,_,he⟩ := H n ∞ T hT f hf
  exact ⟨_,_,hl ‖dlsDerivativeSize u‖₊,he rfl _ le_rfl⟩

example (hb : Bornology.IsBounded U) (hc : IsConnected U)
  (h : IsDLSLipschitzDomain Ω) (hQ : 0 < Q)
  {f : Source (k+1) → Sym (Source n) Q}
    (T : ℕ → Sym (Source n) Q) (hT : DenseRange T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hf : MemMetricSobolev U p f) :
    ∃ (C : ℝ≥0) (u : DLSProbeData U p) (v : ℝ≥0 → DLSProbeData U p)
      (g : ℝ≥0 → X → Sym (Source n) Q),
      RepresentsDLSMap T f u ∧ (∀ t, RepresentsDLSMap T (g t) (v t)) ∧
      (∀ t, LipschitzWith (C*t) (g t)) ∧
      Tendsto v atTop (𝓝 u) ∧
      Tendsto (fun t => dlsDerivativeSize (v t)) atTop (𝓝 (dlsDerivativeSize u)) := by
  obtain ⟨C,_,_,_,_,_,H⟩ := dls_proposition_4_4 hb hc h Q hQ
  obtain ⟨u,_,g,v,hu,_,hv,hl,_,hlim,_⟩ := H n p T hT f hf
  exact ⟨C,u,v,g,hu,hv,hl,hlim,(dls_derivativeSize_lipschitz.continuous.tendsto u).comp hlim⟩
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_4
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_5
assert_no_sorry LeanGeometry.QValued.dlsTruncationConstant
assert_no_sorry LeanGeometry.QValued.dls_truncation_convergence
assert_no_sorry LeanGeometry.QValued.DLSLocalGradient
assert_no_sorry LeanGeometry.QValued.dls_convex_hajlasz
assert_no_sorry LeanGeometry.QValued.dls_hajlasz_cover
assert_no_sorry LeanGeometry.QValued.dlsValueSize
assert_no_sorry LeanGeometry.QValued.RepresentsDLSMap.valueSize_memLp
assert_no_sorry LeanGeometry.QValued.RepresentsDLSMap.mismatch_measurable
assert_no_sorry LeanGeometry.QValued.dls_size_zero
assert_no_sorry LeanGeometry.QValued.RepresentsDLSMap.valueSize_le_dist
assert_no_sorry LeanGeometry.QValued.dls_size_le_dist
assert_no_sorry LeanGeometry.QValued.dls_truncation_distance
assert_no_sorry LeanGeometry.QValued.dls_maximal_little_o
assert_no_sorry LeanGeometry.QValued.dls_maximal_weak_p
assert_no_sorry LeanGeometry.QValued.dls_maximal_little_o_p
assert_no_sorry LeanGeometry.QValued.dlsOnNorm_le
assert_no_sorry LeanGeometry.QValued.dlsOnNorm_one_le
assert_no_sorry LeanGeometry.QValued.dlsOnNorm_gap_le
assert_no_sorry LeanGeometry.QValued.dls_const_le_norm
assert_no_sorry LeanGeometry.QValued.DLSHajlaszOn
assert_no_sorry LeanGeometry.QValued.dls_hajlasz_near
assert_no_sorry LeanGeometry.QValued.RepresentsDLSMap.probe_one
assert_no_sorry LeanGeometry.QValued.RepresentsDLSMap.gap_zero_on_eq
assert_no_sorry LeanGeometry.QValued.RepresentsDLSMap.probe_one_le
assert_no_sorry LeanGeometry.QValued.RepresentsDLSMap.gap_le_size_add
assert_no_sorry LeanGeometry.QValued.dls_local_gradient_of_maximal
assert_no_sorry LeanGeometry.QValued.dls_scaled_tail
assert_no_sorry LeanGeometry.QValued.dls_tail_top
assert_no_sorry LeanGeometry.QValued.dlsOnNorm
assert_no_sorry LeanGeometry.QValued.dls_truncation_tails
assert_no_sorry LeanGeometry.QValued.dlsMaximalBad
assert_no_sorry LeanGeometry.QValued.dls_good_lip
assert_no_sorry LeanGeometry.QValued.dlsMismatch
assert_no_sorry LeanGeometry.QValued.dls_truncation

example (hb : Bornology.IsBounded U) (h : IsDLSLipschitzDomain Ω) (hQ : 0 < Q)
    {p : ℝ≥0∞} {f : X → Sym (Source n) Q} (hf : MemMetricSobolev U p f) :
    ∃ g : ℕ → X → Sym (Source n) Q,
      (∀ i, ∃ K, LipschitzWith K (g i)) ∧ ∀ᵐ x ∂ν, ∃ i, f x = g i x := by
  obtain ⟨g,K,hg,he⟩ := dls_lipschitz_coincidences hb h hQ hf
  exact ⟨g,fun i => ⟨K i,hg i⟩,he⟩

example : ∃ (V : Opens (Source 1)) (f : Source 1 → Sym (Source 1) 1),
    IsDLSLipschitzDomain (n := 0) V ∧ MemMetricSobolev V 1 f ∧
    IsLeastSobolevBound V 1 f (fun _ _ => 0) ∧
    ∃ t : ℝ≥0, 0 < t ∧ ∀ g : Source 1 → Sym (Source 1) 1,
      LipschitzOnWith t g (V : Set (Source 1)) →
      0 < volume.restrict (V : Set (Source 1)) (dlsMismatch f g) := by
  obtain ⟨V,f,_,hV,hf,hb,H⟩ := dls_proposition_4_4_counterexample
  simpa using (show ∃ (V : Opens (Source 1)) (f : Source 1 → Sym (Source 1) 1),
    IsDLSLipschitzDomain (n := 0) V ∧ MemMetricSobolev V 1 f ∧
    IsLeastSobolevBound V 1 f (fun _ _ => 0) ∧
    ∃ t : ℝ≥0, 0 < t ∧ ∀ g : Source 1 → Sym (Source 1) 1,
      LipschitzOnWith (1*t) g (V : Set (Source 1)) →
      0 < volume.restrict (V : Set (Source 1)) (dlsMismatch f g) from
    ⟨V,f,hV,hf,hb,H 1⟩)

assert_no_sorry LeanGeometry.QValued.dls_open_lip_family
assert_no_sorry LeanGeometry.QValued.dls_lipschitz_coincidences
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_5_open
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_5_counterexample
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_4_counterexample

end LeanGeometryTests.QValuedApprox

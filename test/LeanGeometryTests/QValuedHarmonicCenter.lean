module

import LeanGeometry.GMT.QValued.DLSHarmonicCounterexample
import LeanGeometry.GMT.QValued.DLSMorreyCounterexample
import LeanGeometry.GMT.QValued.DLSTraceCounterexample
import LeanGeometry.GMT.QValued.DLSTraceLayer
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedHarmonicCenter
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

open TauCeti InnerProductSpace
variable {m n Q : ℕ} {Ω : Opens (Source (m+1))}
  {p : ℝ≥0∞} {f a : Source (m+1) → Sym (Source n) Q}
local notation "X" => Source (m+1)

example {I A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    (hp : 1 ≤ p) {F : I → A → ℝ} (hex : ∃ b, Majorant μ p F b) :
    ∃ b, Majorant μ p F b ∧ ∀ c, Majorant μ p F c → b ≤ᵐ[μ] c :=
  exists_least_majorant hp hex

example (h : IsDLSLipschitzDomain Ω) (hb : Bornology.IsBounded (Ω : Set X))
    {u : ℕ → X → Sym (Source n) Q} (hp : 1 < p)
    (hl : DLSWeakConvergence Ω p u f) (ha : ∀ k, HasSobolevTraceAt Ω p (u k) a) :
    HasSobolevTraceAt Ω p f a := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  exact hl.trace_closed h hb hp ha

example : ∃ (V : Opens (Source 1)) (u : ℕ → Source 1 → Sym ℝ 1) (v b : Source 1 → Sym ℝ 1),
    Bornology.IsBounded (V : Set (Source 1)) ∧ IsConnected (V : Set (Source 1)) ∧
    IsDLSLipschitzDomain (n := 0) V ∧ DLSWeakConvergence V 1 u v ∧
    (∀ k, HasSobolevTraceAt V 1 (u k) b) ∧ ¬ HasSobolevTraceAt V 1 v b := by
  obtain ⟨V,u,v,b,h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := dls_weak_trace_counterexample
  exact ⟨V,u,v,b,h₁,h₂,h₃,h₄,h₅,h₆⟩

example [NeZero Q] (h : IsDLSLipschitzDomain Ω) (hb : Bornology.IsBounded (Ω : Set X))
    (hf : IsDirMinimizing Ω f) :
    ∃ u : X → Source n, HarmonicOnNhd u (Ω : Set X) ∧
      sheetBarycenter ∘ f =ᵐ[volume.restrict (Ω : Set X)] u :=
  dls_lemma_3_23_a h hb hf

example [NeZero Q] (h : IsDLSLipschitzDomain Ω) (hb : Bornology.IsBounded (Ω : Set X))
    (hf : IsDirMinimizing Ω f) {ζ : X → Source n} (hz : HarmonicOnNhd ζ (Ω : Set X))
    (hζ : ∀ i, ∃ u : W1p volume Ω 2, (W1p.valueL u : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
      fun x => ζ x i) :
    IsDirMinimizing Ω (fun x => (f x).map (· + ζ x)) :=
  dls_lemma_3_23_b h hb hf hz hζ

example : ∃ (V : Opens (Source 2)) (u : Source 2 → Sym (Source 2) 1) (ζ : Source 2 → Source 2),
    IsDirMinimizing V u ∧ HarmonicOnNhd ζ (V : Set (Source 2)) ∧
      ¬ MemMetricSobolev V 2 (fun x => (u x).map (· + ζ x)) := by
  obtain ⟨V,u,ζ,_,_,_,hu,hζ,hn⟩ := dls_lemma_3_23_b_counterexample
  exact ⟨V,u,ζ,hu,hζ,hn⟩

assert_no_sorry LeanGeometry.QValued.dls_constant_minimizing
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_23_b_counterexample
assert_no_sorry LeanGeometry.QValued.Majorant
assert_no_sorry LeanGeometry.QValued.exists_least_majorant
assert_no_sorry LeanGeometry.QValued.dlsConeTent
assert_no_sorry LeanGeometry.QValued.dlsConeTent_lipschitz
assert_no_sorry LeanGeometry.QValued.dlsConeTent_local
assert_no_sorry LeanGeometry.QValued.dls_trace_layer_estimate
assert_no_sorry LeanGeometry.QValued.DLSWeakConvergence
assert_no_sorry LeanGeometry.QValued.dls_scalar_trace_closed
assert_no_sorry LeanGeometry.QValued.DLSWeakConvergence.trace_closed
assert_no_sorry LeanGeometry.QValued.dls_weak_trace_counterexample
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.short_binary
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.short_binary_le
assert_no_sorry LeanGeometry.QValued.HasSobolevTrace.short_binary
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.short_reconstruction
assert_no_sorry LeanGeometry.QValued.dls_minimizing_iff_factors
assert_no_sorry LeanGeometry.QValued.dls_singleton_eq
assert_no_sorry LeanGeometry.QValued.dls_singleton_value
assert_no_sorry LeanGeometry.QValued.sheetBarycenter_centered
assert_no_sorry LeanGeometry.QValued.centeredSheets_idem
assert_no_sorry LeanGeometry.QValued.dlsScaledCenter
assert_no_sorry LeanGeometry.QValued.dlsRecenter
assert_no_sorry LeanGeometry.QValued.dls_center_distance
assert_no_sorry LeanGeometry.QValued.dls_recenter_eq
assert_no_sorry LeanGeometry.QValued.dls_recenter_short
assert_no_sorry LeanGeometry.QValued.dls_minimizing_iff_centered
assert_no_sorry LeanGeometry.QValued.dlsOne
assert_no_sorry LeanGeometry.QValued.dlsOne_isometry
assert_no_sorry LeanGeometry.QValued.DLSOneLift
assert_no_sorry LeanGeometry.QValued.DLSOneLift.unique
assert_no_sorry LeanGeometry.QValued.dls_one_lift_exists
assert_no_sorry LeanGeometry.QValued.DLSOneLift.energy
assert_no_sorry LeanGeometry.QValued.DLSOneLift.trace
assert_no_sorry LeanGeometry.QValued.dls_one_lift_realize
assert_no_sorry LeanGeometry.QValued.DLSHarmonicJet
assert_no_sorry LeanGeometry.QValued.DLSOneLift.minimizing_iff
assert_no_sorry LeanGeometry.QValued.dls_harmonic_jet_iff
assert_no_sorry LeanGeometry.QValued.DLSOneLift.harmonic_iff
assert_no_sorry LeanGeometry.QValued.DLSH1
assert_no_sorry LeanGeometry.QValued.DLSH1.add
assert_no_sorry LeanGeometry.QValued.DLSH1.const_smul
assert_no_sorry LeanGeometry.QValued.dls_dir_minimizing_iff_harmonic_center
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_23_a
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_23_b

end LeanGeometryTests.QValuedHarmonicCenter

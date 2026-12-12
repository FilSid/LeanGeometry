module

import LeanGeometry
import Mathlib.Util.AssertNoSorry

/-! Check the trace API and the planar DLS conclusions for one and the same minimizer. -/

noncomputable section
namespace LeanGeometryTests.QValuedIntegration
open LeanGeometry.QValued Bornology MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

section Reconstruction
attribute [local instance] reconstructionMatchingBorel
variable (ν : Measure (Source 2)) (L : Source 2 → Filter (Source 2))
  (hL : ∀ᵐ y ∂ν, (L y).NeBot) (f : Source 2 → Sym ℝ 1)
include hL

-- Keep the positional arguments of the original L² theorem usable by downstream clients.
example (hf : ∀ T : Sym ℝ 1, ∃ a : Source 2 → ℝ, MemLp a 2 ν ∧
    ∀ᵐ y ∂ν, Tendsto (fun x => matchingDist (f x) T) (L y) (𝓝 (a y))) :
    ∃ g : Source 2 → Sym ℝ 1, AEMeasurable g ν ∧
      (∀ T, MemLp (fun y => matchingDist (g y) T) 2 ν) ∧
      ∀ᵐ y ∂ν, Tendsto f (L y) (𝓝 (g y)) :=
  @dls_boundary_reconstruction 2 1 ℝ _ _ _ ν L hL f hf

example {p : ℝ≥0∞} (hf : ∀ T : Sym ℝ 1, ∃ a : Source 2 → ℝ, MemLp a p ν ∧
    ∀ᵐ y ∂ν, Tendsto (fun x => matchingDist (f x) T) (L y) (𝓝 (a y))) :
    ∃ g : Source 2 → Sym ℝ 1, AEMeasurable g ν ∧
      (∀ T, MemLp (fun y => matchingDist (g y) T) p ν) ∧
      ∀ᵐ y ∂ν, Tendsto f (L y) (𝓝 (g y)) :=
  dls_boundary_reconstruction_all (p := p) ν L hL f hf

assert_no_sorry LeanGeometry.QValued.dls_boundary_reconstruction
assert_no_sorry LeanGeometry.QValued.dls_boundary_reconstruction_all
end Reconstruction

-- DLS 0.8 supplies the minimizer to which 0.9, 0.11 and 0.12 apply.
example {n Q : ℕ} [NeZero n] [NeZero Q] {U : Opens (Source 2)} (h : IsDLSLipschitzDomain U)
    (hb : IsBounded (U : Set (Source 2))) (g : Source 2 → Sym (Source n) Q)
    (hg : MemMetricSobolev U 2 g) :
    ∃ (u a : Source 2 → Sym (Source n) Q) (D : ℝ) (α : ℝ≥0),
      HasSobolevTrace U g a ∧ HasSobolevTrace U u a ∧ HasDirichletEnergy U u D ∧
      (∀ (v b : Source 2 → Sym (Source n) Q), MemMetricSobolev U 2 v →
        HasSobolevTrace U v b → b =ᵐ[dlsBoundaryMeasure U] a →
        ∃ E : ℝ, HasDirichletEnergy U v E ∧ D ≤ E) ∧
      (α : ℝ) = 1 / (Q : ℝ) ∧ DLSInteriorHolder U u α ∧
      (dlsSingularSet U u).Countable ∧ IsDiscrete (dlsSingularSet U u) ∧
      ∀ K : Set (Source 2), IsCompact K → K ⊆ U → (K ∩ dlsSingularSet U u).Finite := by
  obtain ⟨u,a,D,_,ha,hu,hm,hd,hc⟩ := dls_theorem_0_8 h hb hg
  obtain ⟨α,_,hα,hholder⟩ := dls_theorem_0_9 2 Q
  obtain ⟨_,hcount,_⟩ := dls_theorem_0_11_all hm
  obtain ⟨_,hdisc,_,hloc⟩ := dls_theorem_0_12 hm
  refine ⟨u,a,D,α,ha,hu,hd,?_,hα rfl,hholder n hm,hcount rfl,hdisc,hloc⟩
  intro v b hv htrace hba
  obtain ⟨E,he,_⟩ := hv.existsUnique_dirichletEnergy U.isOpen hb
  exact ⟨E,he,hc v b E he htrace hba⟩

end LeanGeometryTests.QValuedIntegration

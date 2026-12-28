module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-! # Locality of integral identities on ambient test functions

The scalar support is tested on a closed subset of the ambient
Euclidean space. Use a finite subordinate decomposition before
invoking additivity of the integral, so every summand is integrable.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Set TopologicalSpace Topology
open scoped Distributions

variable {X Y E : Type*} [MeasurableSpace X] [TopologicalSpace Y] [Nonempty Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Test" => 𝓓((⊤ : Opens E), ℝ)

/-- If a test identity is known in a neighbourhood of every point of
a closed embedding, it holds on all ambient test functions. -/
theorem integral_eq_of_local_tests (μ : Measure X) {p : Y → E} (hp : IsClosedEmbedding p)
    (T : Test →+ ℂ) (D : Test →+ (X → ℂ))
    (h : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∀ φ : Test, tsupport (φ ∘ p) ⊆ U → Integrable (D φ) μ ∧ T φ = ∫ x, D φ x ∂μ)
    (φ : Test) : Integrable (D φ) μ ∧ T φ = ∫ x, D φ x ∂μ := by
  classical
  have hloc (x : E) : ∃ W : Set E, IsOpen W ∧ x ∈ W ∧
      ∀ ψ : Test, tsupport ψ ⊆ W → Integrable (D ψ) μ ∧ T ψ = ∫ z, D ψ z ∂μ := by
    by_cases hx : x ∈ range p
    · obtain ⟨y,rfl⟩ := hx
      obtain ⟨U,ho,hy,hU⟩ := h y
      obtain ⟨W,hW,rfl⟩ := hp.isInducing.isOpen_iff.mp ho
      exact ⟨W,hW,hy,fun ψ hψ ↦ hU ψ
        ((tsupport_comp_subset_preimage ψ hp.continuous).trans (preimage_mono hψ))⟩
    obtain ⟨U,_,_,hU⟩ := h (Classical.arbitrary Y)
    refine ⟨(range p)ᶜ,hp.isClosed_range.isOpen_compl,hx,fun ψ hψ ↦ hU ψ ?_⟩
    intro y hy
    exact False.elim (hψ (tsupport_comp_subset_preimage ψ hp.continuous hy) ⟨y,rfl⟩)
  choose W hW hxW hlocal using hloc
  obtain ⟨s,ψ,hψ,hs,_⟩ := φ.exists_sum_subordinate W hW
    (fun x _ ↦ mem_iUnion.mpr ⟨x,hxW x⟩)
  have hi (i : s) := (hlocal i (ψ i) (hψ i)).1
  rw [← hs,map_sum,map_sum]
  refine ⟨integrable_finsetSum' _ (fun i _ ↦ hi i),?_⟩
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  exact Finset.sum_congr rfl fun i _ ↦ (hlocal i (ψ i) (hψ i)).2

end LeanGeometry.Kahler

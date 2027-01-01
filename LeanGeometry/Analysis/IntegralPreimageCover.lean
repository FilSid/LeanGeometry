module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Analysis.Complex.Basic

/-! # Gluing integral identities over open subsets of a common target -/

public section
namespace LeanGeometry

open MeasureTheory Set TopologicalSpace

variable {Q E F : Type*} [TopologicalSpace Q]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {μ : Measure E} {ν : Measure F} {B : Set Q} {U : Set E} {V : Set F}
    {p : E → Q} {q : F → Q} {f : E → ℂ} {g : F → ℂ}

omit [TopologicalSpace Q] in
private theorem disjointed_eq_sdiff_iUnion (W : ℕ → Set Q) (n : ℕ) :
    disjointed W n = W n \ ⋃ i < n, W i := by
  simp only [disjointed_eq_inter_compl, Set.sdiff_eq, compl_iUnion]

private theorem setIntegral_inter_preimage_iUnion (W : ℕ → Set Q) (ho : ∀ i, IsOpen (W i))
    (hU : IsOpen U) (hp : ContinuousOn p U) (hf : Integrable f μ) :
    (∫ x in U ∩ p ⁻¹' (⋃ i, W i), f x ∂μ) =
      ∑' i, ∫ x in U ∩ p ⁻¹' disjointed W i, f x ∂μ := by
  rw [← iUnion_disjointed (f := W), preimage_iUnion, inter_iUnion]
  refine integral_iUnion ?_ ?_ hf.integrableOn
  · intro n
    have he : U ∩ p ⁻¹' disjointed W n =
        (U ∩ p ⁻¹' W n) \ (U ∩ p ⁻¹' (⋃ i < n, W i)) := by
      rw [disjointed_eq_sdiff_iUnion, preimage_sdiff]
      exact inter_sdiff_distrib_left _ _ _
    rw [he]
    exact (hp.isOpen_inter_preimage hU (ho n)).measurableSet.diff
      (hp.isOpen_inter_preimage hU (isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ ho i)).measurableSet
  · intro i j hij
    exact disjoint_left.mpr fun _ hx hy ↦ disjoint_left.mp (disjoint_disjointed W hij) hx.2 hy.2

/-- Two integrals over preimages of a Lindelöf set agree if they agree locally
after deleting any open subset. The target needs no measurable structure. -/
theorem setIntegral_inter_preimage_eq_of_locally (hB : IsLindelof B)
    (hU : IsOpen U) (hV : IsOpen V) (hp : ContinuousOn p U) (hq : ContinuousOn q V)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (h : ∀ b ∈ B, ∃ W : Set Q, IsOpen W ∧ b ∈ W ∧ W ⊆ B ∧
      ∀ O : Set Q, IsOpen O →
        (∫ x in U ∩ p ⁻¹' (W \ O), f x ∂μ) = ∫ y in V ∩ q ⁻¹' (W \ O), g y ∂ν) :
    (∫ x in U ∩ p ⁻¹' B, f x ∂μ) = ∫ y in V ∩ q ⁻¹' B, g y ∂ν := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  let := hne.to_subtype
  choose W ho hw hs he using fun b : B ↦ h b b.2
  obtain ⟨a, ha⟩ := hB.indexed_countable_subcover W ho
    (fun b hb ↦ mem_iUnion.mpr ⟨⟨b, hb⟩, hw ⟨b, hb⟩⟩)
  have hc : B = ⋃ i, W (a i) := ha.antisymm (iUnion_subset fun i ↦ hs (a i))
  rw [hc, setIntegral_inter_preimage_iUnion _ (fun i ↦ ho (a i)) hU hp hf,
    setIntegral_inter_preimage_iUnion _ (fun i ↦ ho (a i)) hV hq hg]
  apply tsum_congr
  intro n
  rw [disjointed_eq_sdiff_iUnion]
  exact he (a n) _ (isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ ho (a i))

end LeanGeometry

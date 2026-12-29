module

import LeanGeometry.Analysis.MomentSublevel
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Util.AssertNoSorry

open Filter LeanGeometry Set Topology

variable {P E X : Type*} [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace X]
  [AddCommGroup E] [Module ℝ E] {L : P → E →ᵃ[ℝ] ℝ} {ξ : P}

example {s : Set E} (hs : Convex ℝ s) (hL : Continuous fun q : P × E ↦ L q.1 q.2)
    (hK : ∀ t : ℝ, IsCompact {w ∈ s | L ξ w ≤ t}) :
    ∃ m : ℝ, (∀ w ∈ s, m ≤ L ξ w) ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ η in 𝓝 ξ, ∀ w ∈ s, |L η w - L ξ w| ≤ ε * (L ξ w - m + 1) :=
  exists_eventually_abs_sub_le_of_isCompact_sublevel hs hL hK

example {μ : X → E} (hμ : Continuous μ)
    (hs : Convex ℝ (range μ)) (hL : Continuous fun q : P × E ↦ L q.1 q.2)
    (hK : ∀ t : ℝ, IsCompact {x | L ξ (μ x) ≤ t}) :
    ∃ b : ℝ, ∀ᶠ η in 𝓝 ξ,
      (∀ x, (L ξ (μ x) + b) / 2 ≤ L η (μ x)) ∧
      (∀ x, b ≤ L η (μ x)) ∧
      (∀ t : ℝ, IsCompact {x | L η (μ x) ≤ t}) ∧
      IsProperMap (fun x ↦ L η (μ x)) :=
  exists_eventually_isProperMap_of_convex_range hμ hs hL hK

-- Specialization directly on the convex set, with no interior hypothesis.
example {s : Set E} (hs : Convex ℝ s) (hL : Continuous fun q : P × E ↦ L q.1 q.2)
    (hK : ∀ t : ℝ, IsCompact {w ∈ s | L ξ w ≤ t}) :
    ∃ b : ℝ, ∀ᶠ η in 𝓝 ξ, (∀ w ∈ s, (L ξ w + b) / 2 ≤ L η w) ∧
      (∀ t : ℝ, IsCompact {w ∈ s | L η w ≤ t}) := by
  have heq (η : P) (t : ℝ) :
      Subtype.val '' {w : s | L η w ≤ t} = {w ∈ s | L η w ≤ t} := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.property, hv⟩
    · rintro ⟨hw, h⟩
      exact ⟨⟨w, hw⟩, h, rfl⟩
  have hconv : Convex ℝ (range (Subtype.val : s → E)) := by
    rwa [Subtype.range_coe]
  have hK' (t : ℝ) : IsCompact {w : s | L ξ w ≤ t} := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, heq]
    exact hK t
  obtain ⟨b, hb⟩ :=
    exists_eventually_isProperMap_of_convex_range continuous_subtype_val hconv hL hK'
  refine ⟨b, ?_⟩
  filter_upwards [hb] with η hη
  refine ⟨fun w hw ↦ hη.1 ⟨w, hw⟩, fun t ↦ ?_⟩
  rw [← heq]
  exact (hη.2.2.1 t).image continuous_subtype_val

-- Sun–Zhang, Lemma 3.3, with the actual dual pairing and the paper's hypotheses.
example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : X → V →L[ℝ] ℝ} {ξ : V} (hμ : Continuous μ) (hs : Convex ℝ (range μ))
    (hproper : IsProperMap fun x ↦ μ x ξ) (hlow : BddBelow (range fun x ↦ μ x ξ)) :
    ∀ᶠ η in 𝓝 ξ, (IsProperMap fun x ↦ μ x η) ∧ BddBelow (range fun x ↦ μ x η) := by
  let A : V → (V →L[ℝ] ℝ) →ᵃ[ℝ] ℝ :=
    fun v ↦ (ContinuousLinearMap.apply ℝ ℝ v).toLinearMap.toAffineMap
  have hA : Continuous fun q : V × (V →L[ℝ] ℝ) ↦ A q.1 q.2 :=
    continuous_snd.clm_apply continuous_fst
  obtain ⟨a, ha⟩ := hlow
  have hcompact (t : ℝ) : IsCompact {x | A ξ (μ x) ≤ t} := by
    have heq : {x | A ξ (μ x) ≤ t} = (fun x ↦ μ x ξ) ⁻¹' Icc a t := by
      ext x
      exact ⟨fun h ↦ ⟨ha (mem_range_self x), h⟩, fun h ↦ h.2⟩
    rw [heq]
    exact hproper.isCompact_preimage isCompact_Icc
  obtain ⟨b, hb⟩ := exists_eventually_isProperMap_of_convex_range hμ hs hA hcompact
  filter_upwards [hb] with η hη
  refine ⟨hη.2.2.2, b, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hη.2.1 x

assert_no_sorry LeanGeometry.exists_eventually_abs_sub_le_of_isCompact_sublevel
assert_no_sorry LeanGeometry.exists_eventually_isProperMap_of_convex_range

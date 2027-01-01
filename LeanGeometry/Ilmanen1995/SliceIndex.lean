module

public import LeanGeometry.Ilmanen1995.ImmersedSliceWinding
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A single unsigned winding index over a radial family

Ilmanen (1995), Lemma 12, p. 27. The reference planes and their orientations
may change arbitrarily. Use continuity of the normalized length and the
gap between consecutive circumferences to identify the absolute indices.
-/

namespace LeanGeometry.Ilmanen1995

open Set Function

private theorem same_turn_count {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {L : X → ℝ} {k : X → ℕ} (hc : Continuous L)
    (hgap : ∀ x, |L x - (k x : ℝ) * (2 * Real.pi)| < Real.pi) (x y : X) :
    k x = k y := by
  have hle (i j : X) : k j ≤ k i := by
    by_contra! ht
    have hlt : (k i : ℝ) + 1 ≤ k j := by exact_mod_cast ht
    let b := (k i : ℝ) * (2 * Real.pi) + Real.pi
    have hb : b ∈ Icc (L i) (L j) := by
      unfold b
      constructor
      · linarith only [(abs_lt.mp (hgap i)).2]
      · linarith only [(abs_lt.mp (hgap j)).1, mul_le_mul_of_nonneg_right hlt Real.pi_pos.le]
    obtain ⟨z, hz⟩ := intermediate_value_univ i j hc hb
    unfold b at hz
    rcases le_or_gt (k z) (k i) with h | h
    · have hh : (k z : ℝ) ≤ k i := by exact_mod_cast h
      linarith only [hz, (abs_lt.mp (hgap z)).2, mul_le_mul_of_nonneg_right hh Real.pi_pos.le]
    · have hh : (k i : ℝ) + 1 ≤ k z := by exact_mod_cast h
      linarith only [hz, (abs_lt.mp (hgap z)).1, mul_le_mul_of_nonneg_right hh Real.pi_pos.le]
  exact le_antisymm (hle y x) (hle x y)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : M → E} {U : Set M} {q : E} {Z : E →L[ℝ] ℂ}
    {s T δ K : ℝ} {γ : ℝ → M} {k : ℤ}

/-- The measured length per radius is within `2δK` of the circumference
counted with winding, if the length is bounded by `K` times the radius. -/
public theorem HasSliceWinding.normalized_length_error
    (h : HasSliceWinding F U q Z s T δ γ k)
    (hs : 0 < s) (hδ : δ ∈ Icc 0 (1 / 2))
    (hl : (∫ t in (0 : ℝ)..T, ‖deriv (F ∘ γ) t‖) ≤ K * s) :
    |(∫ t in (0 : ℝ)..T, ‖deriv (F ∘ γ) t‖) / s - k.natAbs * (2 * Real.pi)| ≤ 2 * δ * K := by
  let W := (k.natAbs : ℝ) * (2 * Real.pi)
  let L := ∫ t in (0 : ℝ)..T, ‖deriv (F ∘ γ) t‖
  have hh : |L - s * W| ≤ δ * (s * W) := h.length
  have hW : W ≤ 2 * K := by
    apply le_of_mul_le_mul_left _ hs
    have hb := mul_le_mul_of_nonneg_right hδ.2 (by unfold W; positivity : 0 ≤ s * W)
    change L ≤ K * s at hl
    linarith only [hb, hl, (abs_le.mp hh).1]
  change |L / s - W| ≤ _
  rw [div_sub' hs.ne', abs_div, abs_of_pos hs, div_le_iff₀ hs]
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left hW (mul_nonneg hδ.1 hs.le)])

variable [FiniteDimensional ℝ E] {I : Set ℝ} {Γ : ℝ → ℝ → M} {V : ℝ → Set M}

/-- The unsigned integer is independent of the radius in a connected family
of regular traversals. No continuity of the projection choice is required.
The speed continuity hypothesis concerns the actual ambient immersion. -/
public theorem exists_common_slice_winding
    (hI : IsPreconnected I) (hne : I.Nonempty) (hs : ∀ s ∈ I, 0 < s)
    (hδ : δ ∈ Icc 0 (1 / 2)) (hgap : 2 * δ * K < Real.pi)
    (hc : Continuous (fun p : I × ℝ ↦ ‖deriv (F ∘ Γ p.1) p.2‖))
    (hl : ∀ s ∈ I, (∫ t in (0 : ℝ)..T, ‖deriv (F ∘ Γ s) t‖) ≤ K * s)
    (hw : ∀ s ∈ I, ∃ (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ),
      HasSliceWinding F (V s) q (sliceProjection e) s T δ (Γ s) k) :
    ∃ κ : ℕ, 0 < κ ∧ ∀ s ∈ I,
      (∃ (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ), k.natAbs = κ ∧
        HasSliceWinding F (V s) q (sliceProjection e) s T δ (Γ s) k) ∧
      ∀ (Z : E →L[ℝ] ℂ) (k : ℤ), HasSliceWinding F (V s) q Z s T δ (Γ s) k →
        k.natAbs = κ := by
  let L := fun s : I ↦ (∫ t in (0 : ℝ)..T, ‖deriv (F ∘ Γ s) t‖) / (s : ℝ)
  have hcont : Continuous L :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s : I ↦ fun t ↦ ‖deriv (F ∘ Γ s) t‖) hc 0 T).div
      continuous_subtype_val (fun s ↦ (hs _ s.property).ne')
  choose P e k hk using fun s : I ↦ hw s s.property
  have hnear (s : I) : |L s - (k s).natAbs * (2 * Real.pi)| < Real.pi :=
    ((hk s).normalized_length_error (hs _ s.property) hδ (hl _ s.property)).trans_lt hgap
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI
  obtain ⟨r, hr⟩ := hne
  let r₀ : I := ⟨r, hr⟩
  refine ⟨(k r₀).natAbs, (hk r₀).positive, fun s hs' ↦ ?_⟩
  let i : I := ⟨s, hs'⟩
  have he := same_turn_count (k := fun j ↦ (k j).natAbs) hcont hnear i r₀
  refine ⟨⟨P i, e i, k i, he, hk i⟩, fun Z k' hk' ↦ ?_⟩
  have hh : |L i - k'.natAbs * (2 * Real.pi)| < Real.pi :=
    (hk'.normalized_length_error (hs _ hs') hδ (hl _ hs')).trans_lt hgap
  have hi := hnear i
  rw [← he]
  rcases lt_trichotomy k'.natAbs (k i).natAbs with h | h | h
  · have h' : (k'.natAbs : ℝ) + 1 ≤ (k i).natAbs := by exact_mod_cast h
    linarith only [(abs_lt.mp hh).2, (abs_lt.mp hi).1, mul_le_mul_of_nonneg_right h' Real.pi_pos.le]
  · exact h
  · have h' : ((k i).natAbs : ℝ) + 1 ≤ k'.natAbs := by exact_mod_cast h
    linarith only [(abs_lt.mp hi).2, (abs_lt.mp hh).1, mul_le_mul_of_nonneg_right h' Real.pi_pos.le]

end LeanGeometry.Ilmanen1995

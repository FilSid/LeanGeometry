module

public import LeanGeometry.Ilmanen1995.SheetChord
public import LeanGeometry.Ilmanen1995.RayChord
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! # Bound the number of material crossings of a projected ray

A tangent-matching sheet label determines the ambient point. The material
fiber over each such point may have multiplicity. Both factors are counted.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology
open scoped Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

private theorem card_le_mul_of_labels {X Y : Type*} {m n N : ℕ}
    {f : Fin n → X} (hf : Injective f) (F : X → Y) (j : Fin n → Fin m)
    (he : ∀ i k, j i = j k → F (f i) = F (f k))
    (hb : ∀ i, (F ⁻¹' {F (f i)}).Finite ∧ Nat.card ↥(F ⁻¹' {F (f i)}) ≤ N) :
    n ≤ m * N := by
  classical
  by_contra! h
  obtain ⟨l, hl⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card j
    (show Fintype.card (Fin m) * N < Fintype.card (Fin n) by simpa)
  let T := Finset.univ.filter fun i ↦ j i = l
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < T.card from (Nat.zero_le N).trans_lt hl)
  let Z := F ⁻¹' {F (f i)}
  have hz : Finite ↥Z := (hb i).1.to_subtype
  let g : ↥T → ↥Z := fun k ↦ ⟨f k, he k i
    ((Finset.mem_filter.mp k.property).2.trans (Finset.mem_filter.mp hi).2.symm)⟩
  have hg : Injective g := fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  have hcard := (Nat.card_le_card_of_injective g hg).trans (hb i).2
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  exact hl.not_ge hcard

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m n N : ℕ} {q : E} {s d ρ α : ℝ} {P : Submodule ℝ E}

/-- Count distinct material points (also when images coincide). A single
label controls the chord of any two hits with that label. Its ambient
normal projection cannot have norm both at most half and at least five
eighths of the chord norm, unless the ambient points agree. -/
public theorem EmbeddedShrinkerChartAtlas.card_le_of_ray_hits
    (A : EmbeddedShrinkerChartAtlas E) (e : P ≃ₗᵢ[ℝ] ℂ)
    {f : Fin n → A.manifold} (hf : Injective f)
    (hs : 0 < s) (hd : d ≤ s / 8) (hr : 4 * d < ρ)
    (hsph : ∀ i, ‖A.immersion (f i) - q‖ = s)
    (hn : ∀ i, ‖Pᗮ.starProjection (A.immersion (f i) - q)‖ ≤ d)
    (ht : ∀ i, ‖Pᗮ.starProjection -
      (TauCeti.normalSubspace IP A.immersion (f i)).starProjection‖ ≤ 1 / 8)
    (hray : ∀ i, let z := sliceProjection e (A.immersion (f i) - q)
      (‖z‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = z)
    {S : Fin m → Set E} (hS : ∀ j, IsClosed (S j))
    (hcov : ∀ i, ∀ᶠ z in 𝓝 (A.immersion (f i)), z ∈ range A.immersion → ∃ j, z ∈ S j)
    (hc : ∀ i j, A.immersion (f i) ∈ S j → HasSheetChord (S j) (A.immersion (f i)) ρ)
    (hb : ∀ i, (A.immersion ⁻¹' {A.immersion (f i)}).Finite ∧
      Nat.card ↥(A.immersion ⁻¹' {A.immersion (f i)}) ≤ N) :
    n ≤ m * N := by
  choose j hj hch using fun i ↦ A.exists_sheet_chord (f i) hS (hcov i)
    (show 0 < ρ by linarith [(norm_nonneg _).trans (hn i)]) (hc i)
  refine card_le_mul_of_labels hf A.immersion j ?_ hb
  intro i k hik
  obtain ⟨hdist, hnorm⟩ := ray_chord_bounds e hs hd (hsph i) (hsph k)
    (hn i) (hn k) (hray i) (hray k)
  rw [sub_sub_sub_cancel_right] at hdist hnorm
  let v := A.immersion (f i) - A.immersion (f k)
  let L := (TauCeti.normalSubspace IP A.immersion (f k)).starProjection
  have hlow : 3 / 4 * ‖v‖ ≤ ‖Pᗮ.starProjection v‖ := hnorm
  have hhigh : ‖L v‖ ≤ 1 / 2 * ‖v‖ := hch k _
    ⟨by rw [← hik]; exact hj i, mem_ball.mpr (by rw [dist_eq_norm]; exact hdist.trans_lt hr)⟩
  have hle : ‖Pᗮ.starProjection v‖ - ‖L v‖ ≤ 1 / 8 * ‖v‖ :=
    (norm_sub_norm_le _ _).trans (((Pᗮ.starProjection - L).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (ht k) (norm_nonneg _)))
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    change ‖v‖ = 0
    linarith only [hlow, hhigh, hle, norm_nonneg v]))

end LeanGeometry.Ilmanen1995

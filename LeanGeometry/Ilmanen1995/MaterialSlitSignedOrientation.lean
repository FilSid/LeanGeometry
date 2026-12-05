module

public import LeanGeometry.Ilmanen1995.MaterialSlitOpenEdgeGermLift
import all LeanGeometry.Ilmanen1995.MaterialSlitLocalRays
import Mathlib.Tactic.FieldSimp

/-! # Orientation of the same actual slit at its two endpoints -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open AffineMap Set Topology

private theorem lineMap_complex_read (a b : ℂ) (t : ℝ) :
    lineMap a b t = a + (t : ℂ) * (b-a) := by
  rw [lineMap_apply_module',Complex.real_smul,add_comm]

private theorem im_chordScale {a b : ℂ} (hn : a ≠ b) {s t : ℝ} (hst : s ≠ t) (x : ℂ) :
    ((x - lineMap a b s) / (lineMap a b t - lineMap a b s)).im =
      (t-s)⁻¹ * ((x-a)/(b-a)).im := by
  have hv : b-a ≠ 0 := sub_ne_zero.mpr hn.symm
  have hh : ((t-s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hst.symm)
  have hEq : (x - lineMap a b s) / (lineMap a b t - lineMap a b s) =
      (((x-a)/(b-a)) - (s : ℂ)) * (↑((t-s)⁻¹ : ℝ) : ℂ) := by
    rw [lineMap_complex_read,lineMap_complex_read,Complex.ofReal_inv]
    have hDiff : a + (t : ℂ) * (b-a) - (a + (s : ℂ) * (b-a)) = ((t-s : ℝ) : ℂ) * (b-a) := by
      push_cast
      ring
    rw [hDiff]
    field_simp
    ring
  rw [hEq,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im]
  ring

variable {M ι : Type*} [TopologicalSpace M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} (p : ∀ i, Fin (n i+1) → ℝ)
  (f : ConnectedComponents ↥U) (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)

local notation "K" => RefinedSlitIndex F (n := n) f
local notation "Γ" => Sum.elim α F.path
local notation "edge" => fun (d : K) ↦
  (Sigma.mk (Sum.inr (Sigma.mk f (Sigma.fst d))) (Sigma.snd d) : Σ i, Fin (n i))

include data in
/-- All refined occurrences of one actual material slit use the same
physical shore in its original direction. Reading that same shore
from the opposite endpoint exchanges the two signs. -/
public theorem refinedSlitSignedSide_read_at_original_endpoints
    (d : K) (s : Bool) (x : M) :
    let a := ((F.cuts f)[d.1.val]).1
    let b := ((F.cuts f)[d.1.val]).2
    (x ∈ F.refinedSlitSignedSide α p f d s ↔
      if s then 0 < (((F.chart f) x - a) / (b-a)).im
      else (((F.chart f) x - a) / (b-a)).im < 0) ∧
    (x ∈ F.refinedSlitSignedSide α p f d s ↔
      if !s then 0 < (((F.chart f) x - b) / (a-b)).im
      else (((F.chart f) x - b) / (a-b)).im < 0) := by
  intro a b
  let l := p (edge d).1 d.2.castSucc
  let r := p (edge d).1 d.2.succ
  have hLR : l < r := (data.ordered (edge d).1).2.1 Fin.castSucc_lt_succ
  have hNode (j : Fin (n (edge d).1+1)) : p (edge d).1 j ∈ Icc (0 : ℝ) 1 :=
    ⟨(data.ordered (edge d).1).2.2.1 ▸ (data.ordered (edge d).1).2.1.monotone (Fin.zero_le j),
     (data.ordered (edge d).1).2.2.2 ▸ (data.ordered (edge d).1).2.1.monotone (Fin.le_last j)⟩
  have hl := hNode d.2.castSucc
  have hr := hNode d.2.succ
  have ha : (F.chart f) (periodicEdgeEndpoint Γ p (edge d,false)) = lineMap a b l :=
    (F.chart f).right_inv (F.segment_target f d.1 (lineMap_mem_segment ℝ _ _ hl))
  have hb : (F.chart f) (periodicEdgeEndpoint Γ p (edge d,true)) = lineMap a b r :=
    (F.chart f).right_inv (F.segment_target f d.1 (lineMap_mem_segment ℝ _ _ hr))
  have hab : a ≠ b := by
    intro he
    have hNe := (refinedSlit_in_chart F α data f d).1
    change (F.chart f) (periodicEdgeEndpoint Γ p (edge d,false)) ≠
      (F.chart f) (periodicEdgeEndpoint Γ p (edge d,true)) at hNe
    rw [ha,hb,he,lineMap_same] at hNe
    exact hNe rfl
  have hScale := im_chordScale hab hLR.ne ((F.chart f) x)
  have hReverse : (((F.chart f) x-b)/(a-b)).im = -(((F.chart f) x-a)/(b-a)).im := by
    simpa only [lineMap_apply_zero,lineMap_apply_one,zero_sub,inv_neg_one,neg_one_mul]
      using (im_chordScale hab (show (1 : ℝ) ≠ 0 from one_ne_zero) ((F.chart f) x))
  have hPos : 0 < (r-l)⁻¹ := inv_pos.mpr (sub_pos.mpr hLR)
  change ((if s then 0 < _ else _ < 0) ↔ _) ∧ ((if s then 0 < _ else _ < 0) ↔ _)
  rw [ha,hb,hScale,hReverse]
  have hNeg (u : ℝ) : (r-l)⁻¹ * u < 0 ↔ u < 0 := by
    rw [mul_neg_iff]
    simp [hPos,not_lt_of_ge hPos.le]
  cases s <;> simp [hNeg,mul_pos_iff_of_pos_left hPos]

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

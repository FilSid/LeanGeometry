module

public import LeanGeometry.Ilmanen1995.MaterialOldSlitSpliceSigns

/-! # Fixed signs selecting the two upper mixed port pairs -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Set Topology

local notation "Plane" => ℝ × ℝ

private theorem signed_mul_iff {r z : ℝ} (hr : r ≠ 0) (s : Bool) :
    (if (if s then decide (0 < r) else !decide (0 < r)) then 0 < z*r else z*r < 0) ↔
      if s then 0 < z else z < 0 := by
  rcases lt_or_gt_of_ne hr with h | h <;> cases s <;>
    simp [h,h.not_gt,mul_pos_iff,mul_neg_iff]

variable {M ι : Type*} [TopologicalSpace M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U)

include data in
/-- The actual affine chart computes the original sign of the upper
old shore and the original sign of each new mixed pair. No sign is
chosen separately at its endpoint. -/
public theorem oldSlitSplice_signed_bank_readout
    {j k : Fin (F.cuts f).length} {x y : ℂ}
    (hx : x ∈ openSegment ℝ ((F.cuts f)[j.val]).1 ((F.cuts f)[j.val]).2)
    (hDir : ((F.cuts f)[k.val] = (x,y)) ∨ ((F.cuts f)[k.val] = (y,x)))
    (hOld : ((F.cuts f)[j.val]).2 ≠ ((F.cuts f)[j.val]).1) (hNew : y ≠ x)
    (hNonpar : ∀ r : ℝ, y-x ≠ r • (((F.cuts f)[j.val]).2-((F.cuts f)[j.val]).1))
    (e : OpenPartialHomeomorph M Plane) {δ : ℝ}
    (hTarget : e.target = slitTJunctionBox δ)
    (hAffine : ∀ w ∈ e.target, (F.chart f) (e.symm w) =
      x + w.1 • (((F.cuts f)[j.val]).2-((F.cuts f)[j.val]).1) + w.2 • (y-x)) :
    let u := ((F.cuts f)[j.val]).2-((F.cuts f)[j.val]).1
    let v := y-x
    ∃ (oldSign : Bool) (newSign : Bool → Bool),
      oldSign = decide (0 < (v/u).im) ∧
      (∀ s, newSign s = if (F.cuts f)[k.val] = (x,y) then
        (if s then decide (0 < (u/v).im) else !decide (0 < (u/v).im))
        else !(if s then decide (0 < (u/v).im) else !decide (0 < (u/v).im))) ∧
      (∀ (d : Fin (n (Sum.inr ⟨f,j⟩))) (q : M), q ∈ e.source →
        (q ∈ F.refinedSlitSignedSide α p f ⟨j,d⟩ oldSign ↔ 0 < (e q).2)) ∧
      (∀ (d : Fin (n (Sum.inr ⟨f,k⟩))) (s : Bool) (q : M), q ∈ e.source →
        (q ∈ F.refinedSlitSignedSide α p f ⟨k,d⟩ (newSign s) ↔
          (e q).1 ∈ rectangularChartHalf δ s)) := by
  classical
  intro u v
  obtain ⟨hVo,hRev,hSgnOld,hSgnNew⟩ :=
    F.oldSlitSplice_refined_signs α data f hx hDir hOld hNew hNonpar e hAffine
  have hVo' : (v/u).im ≠ 0 := hVo
  have hUo' : (u/v).im ≠ 0 := by
    change (u/v).im = -(Complex.normSq u / Complex.normSq v) * (v/u).im at hRev
    rw [hRev]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr hOld)).ne'
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr hNew)).ne')) hVo'
  let a : Bool := decide (0 < (v/u).im)
  let b (s : Bool) : Bool := if s then decide (0 < (u/v).im) else !decide (0 < (u/v).im)
  let c (s : Bool) : Bool := if (F.cuts f)[k.val] = (x,y) then b s else !b s
  refine ⟨a,c,rfl,fun _ ↦ rfl,?_,?_⟩
  · intro d q hq
    have h := hSgnOld d a (e q) (e.map_source hq)
    rw [e.left_inv hq] at h
    exact h.trans (signed_mul_iff hVo' true)
  · intro d s q hq
    have h := hSgnNew d (c s) (e q) (e.map_source hq)
    rw [e.left_inv hq] at h
    have hc : (if (F.cuts f)[k.val] = (x,y) then c s else !c s) = b s := by
      by_cases h : (F.cuts f)[k.val] = (x,y) <;> simp [c,h]
    change (_ ↔ if (if (F.cuts f)[k.val] = (x,y) then c s else !c s) then 0 < (e q).1 * (u/v).im
      else (e q).1 * (u/v).im < 0) at h
    rw [hc] at h
    have he := h.trans (signed_mul_iff hUo' s)
    have hBox : e q ∈ slitTJunctionBox δ := hTarget ▸ e.map_source hq
    cases s
    · exact he.trans ⟨fun hp ↦ ⟨hBox.1.1,hp⟩,And.right⟩
    · exact he.trans ⟨fun hp ↦ ⟨hp,hBox.1.2⟩,And.left⟩

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

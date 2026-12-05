module

public import LeanGeometry.Ilmanen1995.MaterialOldSlitSpliceChart
public import LeanGeometry.Ilmanen1995.MaterialSlitSignedOrientation

/-! # The native shore signs in an actual minimizing old-slit splice chart -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open AffineMap Set Topology

private theorem im_affine_two_directions {a b v : ℂ} (h : b - a ≠ 0) (r s t : ℝ) :
    ((lineMap a b r + s • (b-a) + t • v - a) / (b-a)).im = t * (v / (b-a)).im := by
  have he : (lineMap a b r + s • (b-a) + t • v - a) / (b-a) =
      ((r : ℂ) + (s : ℂ)) + (t : ℂ) * (v / (b-a)) := by
    rw [lineMap_apply_module',Complex.real_smul,Complex.real_smul,Complex.real_smul]
    field_simp
    ring
  rw [he,Complex.add_im,Complex.add_im,Complex.ofReal_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re]
  ring

private theorem im_ratio_ne_zero {u v : ℂ} (hu : u ≠ 0)
    (h : ∀ r : ℝ, v ≠ r • u) : (v/u).im ≠ 0 := by
  intro hIm
  have he : v/u = ((v/u).re : ℂ) := by
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    · rw [Complex.ofReal_im,hIm]
  apply h (v/u).re
  rw [Complex.real_smul,← he,div_mul_cancel₀ _ hu]

private theorem im_reverse_ratio {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (u/v).im = -(Complex.normSq u / Complex.normSq v) * (v/u).im := by
  rw [Complex.div_im,Complex.div_im]
  have hu' : Complex.normSq u ≠ 0 := (Complex.normSq_pos.mpr hu).ne'
  have hv' : Complex.normSq v ≠ 0 := (Complex.normSq_pos.mpr hv).ne'
  field_simp
  ring

variable {M ι : Type*} [TopologicalSpace M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U)

local notation "K" => MaterialFaceSlitFamily.RefinedSlitIndex F (n := n) f
local notation "I" => Icc (0 : ℝ) 1
local notation "Plane" => ℝ × ℝ

include data in
/-- The visible old shore is determined by the sign of the actual
outgoing direction measured against the original old chord. The new
shore is read in the direction away from the contact, with an explicit
sign reversal when that direction reverses the original chord. -/
public theorem oldSlitSplice_refined_signs
    {j k : Fin (F.cuts f).length} {x y : ℂ}
    (hx : x ∈ openSegment ℝ ((F.cuts f)[j.val]).1 ((F.cuts f)[j.val]).2)
    (hDir : ((F.cuts f)[k.val] = (x,y)) ∨ ((F.cuts f)[k.val] = (y,x)))
    (hOld : ((F.cuts f)[j.val]).2 ≠ ((F.cuts f)[j.val]).1) (hNew : y ≠ x)
    (hNonpar : ∀ r : ℝ, y-x ≠ r • (((F.cuts f)[j.val]).2-((F.cuts f)[j.val]).1))
    (e : OpenPartialHomeomorph M Plane)
    (hAffine : ∀ w ∈ e.target, (F.chart f) (e.symm w) =
      x + w.1 • (((F.cuts f)[j.val]).2-((F.cuts f)[j.val]).1) + w.2 • (y-x)) :
    let u := ((F.cuts f)[j.val]).2-((F.cuts f)[j.val]).1
    let v := y-x
    let orient (s : Bool) := if (F.cuts f)[k.val] = (x,y) then s else !s
    (v/u).im ≠ 0 ∧ (u/v).im = -(Complex.normSq u / Complex.normSq v) * (v/u).im ∧
      (∀ (d : Fin (n (Sum.inr ⟨f,j⟩))) (s : Bool) (w : Plane), w ∈ e.target →
        (e.symm w ∈ F.refinedSlitSignedSide α p f (⟨j,d⟩ : K) s ↔
          if s then 0 < w.2 * (v/u).im else w.2 * (v/u).im < 0)) ∧
      (∀ (d : Fin (n (Sum.inr ⟨f,k⟩))) (s : Bool) (w : Plane), w ∈ e.target →
        (e.symm w ∈ F.refinedSlitSignedSide α p f (⟨k,d⟩ : K) s ↔
          if orient s then 0 < w.1 * (u/v).im else w.1 * (u/v).im < 0)) := by
  classical
  intro u v orient
  have hu : u ≠ 0 := sub_ne_zero.mpr hOld
  have hv : v ≠ 0 := sub_ne_zero.mpr hNew
  obtain ⟨r,_,hr⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset hx
  refine ⟨im_ratio_ne_zero hu hNonpar,im_reverse_ratio hu hv,?_,?_⟩
  · intro d s w hw
    have he := (F.refinedSlitSignedSide_read_at_original_endpoints α p f data ⟨j,d⟩ s (e.symm w)).1
    rw [hAffine w hw,← hr] at he
    exact he.trans (by rw [im_affine_two_directions hu,hr])
  · intro d s w hw
    have hAff : (F.chart f) (e.symm w) = x + w.2 • v + w.1 • u := by
      rw [hAffine w hw]
      change x + w.1 • u + w.2 • v = _
      abel
    have hIm : (((F.chart f) (e.symm w)-x)/v).im = w.1 * (u/v).im := by
      simpa only [hAff,lineMap_apply_zero] using im_affine_two_directions hv 0 w.2 w.1
    rcases hDir with h | h
    · have he := (F.refinedSlitSignedSide_read_at_original_endpoints α p f data ⟨k,d⟩ s (e.symm w)).1
      rw [h] at he
      change (_ ↔ if s then 0 < (((F.chart f) (e.symm w)-x)/v).im
        else (((F.chart f) (e.symm w)-x)/v).im < 0) at he
      rw [hIm] at he
      exact he.trans (by simp only [orient,h,ite_true])
    · have hne : (F.cuts f)[k.val] ≠ (x,y) := fun he ↦
        hNew (congrArg Prod.fst (h.symm.trans he))
      have he := (F.refinedSlitSignedSide_read_at_original_endpoints α p f data ⟨k,d⟩ s (e.symm w)).2
      rw [h] at he
      change (_ ↔ if !s then 0 < (((F.chart f) (e.symm w)-x)/v).im
        else (((F.chart f) (e.symm w)-x)/v).im < 0) at he
      rw [hIm] at he
      exact he.trans (by simp only [orient,hne,ite_false])

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

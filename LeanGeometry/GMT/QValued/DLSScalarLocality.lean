module

public import LeanGeometry.GMT.QValued.DLSScalarCalculus

/-! # Locality of scalar weak derivatives on coincidence sets

Applications include De Lellis–Spadaro, Proposition 2.20. Coincidence is
pointwise on an arbitrary subset, which need not be open. The derivatives
agree there up to a null set for the ambient volume measure.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter TauCeti Set Bornology
open scoped ENNReal

variable {m : ℕ} {Ω : Opens (Source m)} {p : ℝ≥0∞}
  {u v : Source m → ℝ} {G F b c : Fin m → Source m → ℝ}
local notation "μ" => volume.restrict (Ω : Set (Source m))

/-- Each weak partial of a scalar Sobolev function vanishes on its zero set. -/
theorem dls_partial_zero_on_level (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    (hu : MemLp u p μ) (hg : ∀ j, MemLp (G j) p μ)
    (hd : ∀ j, IsWeakPartial Ω u (G j) j) (j : Fin m) :
    ∀ᵐ x ∂μ, u x = 0 → G j x = 0 := by
  have hpos := dls_posPart_partial hb hp hu hg hd j
  have hneg := dls_posPart_partial hb hp hu.neg (fun i => (hg i).neg)
    (fun i => dls_partial_of_line ((hd i).line hp hu (hg i)).neg) j
  have he : (fun x => max (u x) 0) - (fun x => max ((-u) x) 0) = u := by
    funext x
    simp only [Pi.sub_apply,Pi.neg_apply]
    rcases le_total 0 (u x) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  have h := ((hd j).line hp hu (hg j)).ae_eq
    ((hpos.sub hneg).congr_ae (EventuallyEq.of_eq he))
  filter_upwards [h] with x hx hz
  simpa [indicator,hz] using hx

/-- Locality with Lᵖ control up to the two endpoints. -/
theorem dls_partial_eq_on (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    (hu : MemLp u p μ) (hv : MemLp v p μ)
    (hg : ∀ j, MemLp (G j) p μ) (hf : ∀ j, MemLp (F j) p μ)
    (hd : ∀ j, IsWeakPartial Ω u (G j) j) (he : ∀ j, IsWeakPartial Ω v (F j) j)
    (j : Fin m) :
    ∀ᵐ x ∂μ, u x = v x → G j x = F j x := by
  have h := dls_partial_zero_on_level hb hp (hu.sub hv) (fun i => (hg i).sub (hf i))
    (fun i => dls_partial_of_line
      (((hd i).line hp hu (hg i)).sub ((he i).line hp hv (hf i)))) j
  filter_upwards [h] with x hx hxy
  exact sub_eq_zero.mp (hx (sub_eq_zero.mpr hxy))

/-- A Sobolev function inherits a sharper bound if at every point it
agrees with one member of a countable family satisfying that bound.
No measurability of the choice of index is required. -/
theorem DLSScalarBound.of_countable_coincidence {ι : Type*} [Countable ι]
    (hu : DLSScalarBound Ω p u c) (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    {w : ι → Source m → ℝ} (hw : ∀ i, DLSScalarBound Ω p (w i) b)
    (hcover : ∀ᵐ x ∂μ, ∃ i, u x = w i x) :
    DLSScalarBound Ω p u b := by
  choose G hg hd _ using hu.2
  choose F hf he hle using fun i => (hw i).2
  refine ⟨hu.1,fun j => ⟨_,hg j,hd j,?_⟩⟩
  have h (i : ι) : ∀ᵐ x ∂μ, u x = w i x → |G j x| ≤ b j x := by
    filter_upwards [dls_partial_eq_on hb hp hu.1 (hw i).1 hg (hf i) hd (he i) j,
      hle i j] with x hx hb' hxy
    rwa [hx hxy]
  filter_upwards [hcover,ae_all_iff.mpr h] with x hx hy
  obtain ⟨i,hi⟩ := hx
  exact hy i hi

end LeanGeometry.QValued

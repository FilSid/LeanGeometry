module

public import LeanGeometry.GMT.QValued.DLSHarmonicLine
public import LeanGeometry.GMT.QValued.DLSIntervalRigidity

/-! # Harmonic mean and translation on an interval

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Lemma 3.23 and the dichotomy of Proposition 3.22 in dimension one.
Harmonicity is expressed using the real Laplacian. An interior harmonic
translation has canonical one-sided limits which need not equal the values
of an arbitrary ambient function at the endpoints.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Q : ℕ} [NeZero Q] {a b : ℝ} {f : ℝ → Sym E Q}

omit [NeZero Q] in
/-- Lemma 3.23(a) on the real interval. -/
theorem IsIntervalDirMinimizing.barycenter_harmonic (hab : a < b)
    (hf : IsIntervalDirMinimizing a b f) :
    HarmonicOnNhd (fun x => sheetBarycenter (f x)) (Ioo a b) := by
  intro x hx
  have he : (fun t => sheetBarycenter (f t)) =ᶠ[𝓝 x]
      (fun t => AffineMap.lineMap (sheetBarycenter (f a)) (sheetBarycenter (f b))
        ((t-a)/(b-a))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact hf.barycenter_affine hab t (Ioo_subset_Icc_self ht)
  exact (harmonicAt_congr_nhds he).mpr (harmonic_lineMap hab _ _ x hx)

/-- Lemma 3.23(b) on the open interval. No endpoint condition on ζ is needed. -/
theorem IsIntervalDirMinimizing.add_harmonic (hab : a < b)
    (hf : IsIntervalDirMinimizing a b f) {ζ : ℝ → E} (hh : HarmonicOnNhd ζ (Ioo a b)) :
    ∃ g : ℝ → Sym E Q, IsIntervalDirMinimizing a b g ∧
      ∀ t ∈ Ioo a b, g t = (f t).map (fun z => z + ζ t) := by
  obtain ⟨P,R,he⟩ := exists_lineMap_of_harmonic hab hh
  refine ⟨_,hf.add_affine hab P R,?_⟩
  intro t ht
  rw [he t ht]

/-- The pointwise translated map itself is minimizing if ζ is given with its
continuous endpoint values. -/
theorem IsIntervalDirMinimizing.add_harmonic_of_continuousOn (hab : a < b)
    (hf : IsIntervalDirMinimizing a b f) {ζ : ℝ → E}
    (hc : ContinuousOn ζ (Icc a b)) (hh : HarmonicOnNhd ζ (Ioo a b)) :
    IsIntervalDirMinimizing a b (fun t => (f t).map (fun z => z + ζ t)) := by
  have he := eq_lineMap_of_harmonic hab hc hh
  have hgeo := (dls_interval_minimizing_iff hab _).mp (hf.add_affine hab (ζ a) (ζ b))
  apply (dls_interval_minimizing_iff hab _).mpr
  intro x hx y hy
  rw [he x hx,he y hy,he a (left_mem_Icc.mpr hab.le),he b (right_mem_Icc.mpr hab.le)]
  simpa [div_self (sub_pos.mpr hab).ne'] using hgeo x hx y hy

/-- For interval minimizers the full-multiplicity locus is either empty
in the interior or the map consists of Q copies of one harmonic function. -/
theorem dls_interval_harmonic_dichotomy (hab : a < b) (hf : IsIntervalDirMinimizing a b f) :
    (∃ ζ : ℝ → E, HarmonicOnNhd ζ (Ioo a b) ∧ ∀ t ∈ Icc a b, f t = Sym.replicate Q (ζ t)) ∨
      ∀ x ∈ Ioo a b, ∀ P : E, f x ≠ Sym.replicate Q P := by
  rcases dls_interval_full_multiplicity hab hf with h | h
  · exact Or.inl ⟨_,hf.barycenter_harmonic hab,h⟩
  · exact Or.inr h

end LeanGeometry.QValued

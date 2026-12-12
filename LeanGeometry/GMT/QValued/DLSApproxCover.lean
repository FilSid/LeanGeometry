module

public import LeanGeometry.GMT.QValued.DLSApproxPatch

/-! # Connecting the good parts of chart neighborhoods

A finite open cover of a bounded connected set has finitely many nonempty
overlaps. Removing a set of sufficiently small volume leaves an anchor
in each of them. This propagates a local Lipschitz bound between any two
points of the remaining set.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Module TopologicalSpace
open TauCeti
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
  [μ.IsOpenPosMeasure] {Ω : Set X} {ι : Type*} [Finite ι] {P : ι → Set X}

private theorem anchor_size (ho : IsOpen Ω) (hp : ∀ i, IsOpen (P i)) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ S : Set X, μ.restrict Ω Sᶜ < η →
      ∀ i j, (Ω ∩ (P i ∩ P j)).Nonempty → (S ∩ (P i ∩ P j)).Nonempty := by
  let I := {u : ι × ι // (Ω ∩ (P u.1 ∩ P u.2)).Nonempty}
  let b : I → ℝ≥0∞ := fun u => μ (Ω ∩ (P u.val.1 ∩ P u.val.2))
  have hη : 0 < ⨅ u, b u := by
    cases isEmpty_or_nonempty I with
    | inl h => simp
    | inr h =>
      exact Finite.lt_ciInf_iff.mpr fun u =>
        (ho.inter ((hp _).inter (hp _))).measure_pos μ u.property
  refine ⟨_, hη,fun S hS i j hne => ?_⟩
  by_contra hn
  apply not_le.mpr (hS.trans_le (iInf_le b ⟨(i,j),hne⟩))
  rw [Measure.restrict_apply' ho.measurableSet]
  exact measure_mono (fun x hx => ⟨fun hxS => hn ⟨x,hxS,hx.2⟩,hx.1⟩)

omit [MeasurableSpace X] [OpensMeasurableSpace X] [Finite ι] in
private theorem propagate {R : ι → Prop} (hc : IsPreconnected Ω)
    (hp : ∀ i, IsOpen (P i)) (hcov : Ω ⊆ ⋃ i, P i)
    (hstep : ∀ i j, R i → (Ω ∩ (P i ∩ P j)).Nonempty → R j)
    {i : ι} (hi : R i) (hni : (Ω ∩ P i).Nonempty)
    (j : ι) (hnj : (Ω ∩ P j).Nonempty) : R j := by
  by_contra hj
  obtain ⟨x,hx,hx'⟩ := hni
  obtain ⟨y,hy,hy'⟩ := hnj
  obtain ⟨z,hz,hL,hR⟩ := hc (⋃ i, ⋃ _ : R i, P i) (⋃ j, ⋃ _ : ¬ R j, P j)
    (isOpen_iUnion fun i => isOpen_iUnion fun _ => hp i)
    (isOpen_iUnion fun j => isOpen_iUnion fun _ => hp j)
    (by
      intro a ha
      obtain ⟨k,hk⟩ := mem_iUnion.mp (hcov ha)
      by_cases hr : R k
      · exact Or.inl (mem_iUnion₂.mpr ⟨k,hr,hk⟩)
      exact Or.inr (mem_iUnion₂.mpr ⟨k,hr,hk⟩))
    ⟨x,hx,mem_iUnion₂.mpr ⟨i,hi,hx'⟩⟩ ⟨y,hy,mem_iUnion₂.mpr ⟨j,hj,hy'⟩⟩
  obtain ⟨k,hk,hzk⟩ := mem_iUnion₂.mp hL
  obtain ⟨l,hl,hzl⟩ := mem_iUnion₂.mp hR
  exact hl (hstep k l hk ⟨z,hz,hzk,hzl⟩)

private theorem local_cover_lip (μ : Measure X) [μ.IsOpenPosMeasure]
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hb : IsCompact (closure Ω))
    (hp : ∀ i, IsOpen (P i)) (hcov : closure Ω ⊆ ⋃ i, P i) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : X → ℝ) (S : Set X), S ⊆ Ω → μ.restrict Ω Sᶜ < η → ∀ t : ℝ, 0 ≤ t →
      (∀ i, ∀ x ∈ S ∩ P i, ∀ y ∈ S ∩ P i, |f x - f y| ≤ t * dist x y) →
      ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ C * t * dist x y := by
  obtain ⟨η,hη,hanchor⟩ := anchor_size (μ := μ) ho hp
  obtain ⟨δ,hδ,hsmall⟩ := lebesgue_number_lemma_of_metric hb hp hcov
  let A (i j : ι) (C : ℝ) := ∀ (f : X → ℝ) (S : Set X), S ⊆ Ω → μ.restrict Ω Sᶜ < η →
    ∀ t : ℝ, 0 ≤ t →
    (∀ k, ∀ x ∈ S ∩ P k, ∀ y ∈ S ∩ P k, |f x - f y| ≤ t * dist x y) →
    ∀ x ∈ S ∩ P i, ∀ y ∈ S ∩ P j, |f x - f y| ≤ C * t
  have hdiag (i : ι) : A i i (diam Ω) := by
    intro f S hS _ t ht h x hx y hy
    rw [mul_comm]
    exact (h i x hx y hy).trans (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem (hb.isBounded.subset subset_closure) (hS hx.1) (hS hy.1)) ht)
  have hpair (w : ι × ι) : ∃ C, A w.1 w.2 C := by
    rcases w with ⟨i,j⟩
    by_cases hi : (Ω ∩ P i).Nonempty
    · by_cases hj : (Ω ∩ P j).Nonempty
      · refine propagate (R := fun j => ∃ C, A i j C) hc hp (subset_closure.trans hcov)
          ?_ ⟨_,hdiag i⟩ hi j hj
        rintro k l ⟨D,hD⟩ hkl
        refine ⟨D + diam Ω, ?_⟩
        intro f S hS hvol t ht hlip x hx y hy
        obtain ⟨z,hz,hk,hl⟩ := hanchor S hvol k l hkl
        rw [add_mul]
        exact (abs_sub_le _ (f z) _).trans (add_le_add
          (hD f S hS hvol t ht hlip x hx z ⟨hz,hk⟩)
          (hdiag l f S hS hvol t ht hlip z ⟨hz,hl⟩ y hy))
      exact ⟨0,fun _ _ hS _ _ _ _ _ _ y hy => (hj ⟨y,hS hy.1,hy.2⟩).elim⟩
    exact ⟨0,fun _ _ hS _ _ _ _ x hx => (hi ⟨x,hS hx.1,hx.2⟩).elim⟩
  choose D hD using hpair
  obtain ⟨M,hM⟩ := (finite_range D).bddAbove
  let C := max 1 (M / δ)
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 := zero_le_one.trans hC
  refine ⟨η,hη,C,hC0,fun f S hS hvol t ht h x hx y hy => ?_⟩
  obtain ⟨i,hi⟩ := hsmall x (subset_closure (hS hx))
  have hi' := hi (mem_ball_self hδ)
  rcases lt_or_ge (dist x y) δ with hd|hd
  · exact (h i _ ⟨hx,hi'⟩ _ ⟨hy,hi (mem_ball'.mpr hd)⟩).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ht hC) dist_nonneg)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcov (subset_closure (hS hy)))
  have hm : D (i,j) ≤ C * dist x y :=
    (hM (mem_range_self _)).trans (((div_le_iff₀ hδ).mp (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left hd hC0))
  rw [mul_right_comm]
  exact (hD (i,j) f S hS hvol t ht h x ⟨hx,hi'⟩ y ⟨hy,hj⟩).trans
    (mul_le_mul_of_nonneg_right hm ht)


/-- Simultaneous truncation estimate for a countable family on a
bounded connected Lipschitz domain. The positive admissible volume η
and the Lipschitz multiplier depend only on the domain. -/
theorem dls_hajlasz_cover {n : ℕ} {Ω : Opens (Source (n+1))}
    (hb : Bornology.IsBounded (Ω : Set (Source (n+1))))
    (hc : IsPreconnected (Ω : Set (Source (n+1)))) (h : HasDLSBoundaryCharts Ω) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : ℕ → W1p volume Ω 1, ∃ S : Set (Source (n+1)), S ⊆ Ω ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (Source (n+1))), x ∈ S) ∧
      ∀ A ⊆ S, volume.restrict (Ω : Set (Source (n+1))) Aᶜ < η →
      ∀ L : ℝ, 0 ≤ L → (∀ x ∈ A, ∀ i, DLSLocalGradient (w i) x L) →
      ∀ i, ∀ x ∈ A, ∀ y ∈ A, |W1p.value (w i) x - W1p.value (w i) y| ≤ C * L * dist x y := by
  let B := closure (Ω : Set (Source (n+1)))
  choose P hp hx hP using fun x : B => dls_hajlasz_near h x x.property
  obtain ⟨s,hs⟩ := hb.isCompact_closure.elim_finite_subcover P hp
    (fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx _⟩)
  let U : s → Set (Source (n+1)) := fun i => P i
  have hcov : B ⊆ ⋃ i, U i := by
    intro x hx'
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs hx')
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨η,hη,C,hC,H⟩ := local_cover_lip (P := U) volume Ω.isOpen hc hb.isCompact_closure
    (fun i => hp i) hcov
  choose D _ hD using fun i : s => hP i
  obtain ⟨M,hM⟩ := (finite_range D).bddAbove
  refine ⟨η,hη,C * max M 0,by positivity,fun w => ?_⟩
  choose S hs' hs'' using fun i j => hD i (w j)
  let R := {x | x ∈ Ω ∧ ∀ i j, x ∈ S i j}
  refine ⟨R,fun _ hx' => hx'.1,(ae_restrict_mem Ω.isOpen.measurableSet).and
    (ae_all_iff.mpr fun i => ae_all_iff.mpr (hs' i)), ?_⟩
  intro A hA hvol L hL hG j
  rw [mul_assoc C]
  refine H _ A (fun x hx' => (hA hx').1) hvol _ (by positivity) ?_
  intro i x hx' y hy
  exact (hs'' i j x ⟨(hA hx'.1).2 i j,hx'.2⟩ y ⟨(hA hy.1).2 i j,hy.2⟩
    L hL (hG x hx'.1 j) (hG y hy.1 j)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hM (mem_range_self i)).trans (le_max_left _ _)) hL) dist_nonneg)

end LeanGeometry.QValued

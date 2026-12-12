module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.Connected.Basic

/-!
# Gluing Poincaré inequalities on connected domains

De Lellis–Spadaro, Proposition 4.9, Step 5. The centers on two overlapping
sets are compared in Lᵠ on their intersection. A chain of patches in a finite
open cover gives the result on the whole domain.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {M Y I : Type*} [MeasurableSpace M] [MetricSpace Y] {μ : Measure M} {q : ℝ≥0∞}
    {s t : Set M} {f : I → M → Y} {E : I → ℝ≥0∞}

/-- A uniform bound on the distance to a suitable center for each member of
a family, in terms of the global gradient norm E. -/
@[expose] def DLSLocalPoincare (μ : Measure M) (q : ℝ≥0∞) (f : I → M → Y)
    (E : I → ℝ≥0∞) (s : Set M) : Prop :=
  ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ i, ∃ T : Y,
    eLpNorm (fun x => dist (f i x) T) q (μ.restrict s) ≤ K * E i

private theorem norm_union_le_add (hq : 1 ≤ q) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (u : M → ℝ) : eLpNorm u q (μ.restrict (s ∪ t)) ≤
      eLpNorm u q (μ.restrict s) + eLpNorm u q (μ.restrict t) := by
  have he : (s ∪ t).indicator u = s.indicator u + (t \ s).indicator u := by
    funext x
    by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;>
      simp [Set.indicator,show x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t from Iff.rfl,
        show x ∈ t \ s ↔ x ∈ t ∧ x ∉ s from Iff.rfl,hx,hy]
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (hs.union ht).nullMeasurableSet,he]
  refine (eLpNorm_add_le hq).trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict (ht.diff hs).nullMeasurableSet]
  exact add_le_add le_rfl (eLpNorm_mono_measure _ (Measure.restrict_mono_set μ sdiff_subset))

private theorem center_bound {A B : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ∞)
    (u : M → Y) (P T : Y) (h : 0 < μ s) (hf : μ s ≠ ∞)
    (hP : eLpNorm (fun x => dist (u x) P) q (μ.restrict s) ≤ A)
    (hT : eLpNorm (fun x => dist (u x) T) q (μ.restrict s) ≤ B) :
    ‖dist P T‖ₑ ≤ (μ s ^ (1 / q.toReal))⁻¹ * (A + B) := by
  have he : eLpNorm (fun _ => dist P T) q (μ.restrict s) ≤ A + B := by
    apply le_trans _ ((eLpNorm_add_le (f := fun x => dist (u x) P)
      (g := fun x => dist (u x) T) hq).trans (add_le_add hP hT))
    apply eLpNorm_mono aestronglyMeasurable_const
    intro x
    rw [Pi.add_apply,Real.norm_of_nonneg dist_nonneg,
      Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg),dist_comm (u x) P]
    exact dist_triangle _ _ _
  rw [eLpNorm_const' _ (zero_lt_one.trans_le hq).ne' hq',Measure.restrict_apply_univ,mul_comm] at he
  have hpos : 0 ≤ 1 / q.toReal := by positivity
  apply le_trans _ (mul_le_mul_right he _)
  rw [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.rpow_pos_of_nonneg h hpos).ne'
    (ENNReal.rpow_ne_top_of_nonneg hpos hf),one_mul]

/-- Two overlapping sets admit a single center estimate, with a constant
that depends on the original constants and the relative size of the overlap. -/
theorem DLSLocalPoincare.union (hs : DLSLocalPoincare μ q f E s)
    (ht : DLSLocalPoincare μ q f E t) (hq : 1 ≤ q) (hq' : q ≠ ∞)
    (hm : ∀ i T, AEStronglyMeasurable (fun x => dist (f i x) T) μ)
    (hms : MeasurableSet s) (hmt : MeasurableSet t) (hft : μ t ≠ ∞) (h : 0 < μ (s ∩ t)) :
    DLSLocalPoincare μ q f E (s ∪ t) := by
  obtain ⟨A,hA,ha⟩ := hs
  obtain ⟨B,hB,hb⟩ := ht
  have hp : 0 ≤ 1 / q.toReal := by positivity
  let R := (μ (s ∩ t) ^ (1 / q.toReal))⁻¹
  let D := μ t ^ (1 / q.toReal)
  have hR : R ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos_of_nonneg h hp).ne'
  have hD : D ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp hft
  refine ⟨A + (B + D * (R * (A + B))),by finiteness,fun i => ?_⟩
  obtain ⟨P,hP⟩ := ha i
  obtain ⟨T,hT⟩ := hb i
  have hpt : ‖dist T P‖ₑ ≤ R * ((A+B) * E i) := by
    rw [dist_comm,add_mul]
    exact center_bound hq hq' (f i) P T h
      (ne_top_of_le_ne_top hft (measure_mono inter_subset_right))
      ((eLpNorm_mono_measure _ (Measure.restrict_mono_set μ inter_subset_left)).trans hP)
      ((eLpNorm_mono_measure _ (Measure.restrict_mono_set μ inter_subset_right)).trans hT)
  refine ⟨P,(norm_union_le_add hq hms hmt _).trans ?_⟩
  rw [add_mul,add_mul B,mul_assoc D,mul_assoc R]
  refine add_le_add hP ?_
  have hconst : eLpNorm (fun _ => dist T P) q (μ.restrict t) ≤ D * (R * ((A+B) * E i)) := by
    rw [eLpNorm_const' _ (zero_lt_one.trans_le hq).ne' hq',Measure.restrict_apply_univ,mul_comm]
    exact mul_le_mul_right hpt D
  apply le_trans _ ((eLpNorm_add_le (f := fun x => dist (f i x) T)
    (g := fun _ => dist T P) hq).trans (add_le_add hT hconst))
  apply eLpNorm_mono (hm i P).restrict
  intro x
  rw [Pi.add_apply,Real.norm_of_nonneg dist_nonneg,
    Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  exact dist_triangle _ _ _


section Cover
variable [TopologicalSpace M]

omit [MeasurableSpace M] in
private theorem of_finite_connected_cover {J : Type*} [Fintype J] (U : J → Set M)
    (hc : IsConnected s) (hcover : s = ⋃ i, U i) (ho : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty) (P : Set M → Prop) (hp : ∀ i, P (U i))
    (hu : ∀ a b : Set M, P a → P b → (a ∩ b).Nonempty → P (a ∪ b)) : P s := by
  classical
  subst s
  obtain ⟨x,hx⟩ := hc.1
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hchain (j : J) : ∃ V : Set M, U i ⊆ V ∧ U j ⊆ V ∧ V ⊆ ⋃ k, U k ∧ P V := by
    induction hc.2.transGen_of_iUnion ho i j (hne i) (hne j) with
    | @single j hij =>
      exact ⟨U i ∪ U j,subset_union_left,subset_union_right,
        union_subset (subset_iUnion U i) (subset_iUnion U j),hu _ _ (hp i) (hp j) hij⟩
    | @tail j k _ hjk ih =>
      obtain ⟨V,hv,hj,hsub,hp'⟩ := ih
      exact ⟨V ∪ U k,hv.trans subset_union_left,subset_union_right,
        union_subset hsub (subset_iUnion U k),hu _ _ hp' (hp k)
          (hjk.mono (inter_subset_inter_left _ hj))⟩
  choose V hvi hvj hsub hpv using hchain
  have hfin (t : Finset J) : P (U i ∪ ⋃ j ∈ t, V j) := by
    induction t using Finset.induction_on with
    | empty => simpa using hp i
    | @insert j t _ ih =>
      rw [Finset.set_biUnion_insert,union_left_comm]
      exact hu _ _ (hpv j) ih ⟨x,hvi j hi,Or.inl hi⟩
  have he : U i ∪ ⋃ j ∈ Finset.univ, V j = ⋃ j, U j := by
    refine Subset.antisymm (union_subset (subset_iUnion _ _)
      (iUnion₂_subset fun j _ => hsub j)) ?_
    exact iUnion_subset fun j => (hvj j).trans
      ((subset_iUnion₂ (s := fun k _ => V k) j (Finset.mem_univ j)).trans subset_union_right)
  exact he ▸ hfin Finset.univ

/-- A local estimate near each point of the compact closure suffices on a
connected open domain. The estimate need only hold on the intersection of
the chosen ambient neighborhood with that domain. -/
theorem dls_poincare_of_local [OpensMeasurableSpace M] (hq : 1 ≤ q) (hq' : q ≠ ∞)
    (hm : ∀ i T, AEStronglyMeasurable (fun x => dist (f i x) T) μ)
    (hs : IsOpen s) (hc : IsConnected s) (hk : IsCompact (closure s)) (hfin : μ s ≠ ∞)
    (hpos : ∀ u ⊆ s, IsOpen u → u.Nonempty → 0 < μ u)
    (hl : ∀ x ∈ closure s, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ DLSLocalPoincare μ q f E (s ∩ U)) :
    DLSLocalPoincare μ q f E s := by
  choose U ho hx hp using fun x : closure s => hl x x.property
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U ho
    (fun x h => mem_iUnion_of_mem ⟨x,h⟩ (hx _))
  let V (i : t) := s ∩ U i
  have he : s = ⋃ i, V i := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro x h
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (ht (subset_closure h))
    exact mem_iUnion_of_mem ⟨i,hi⟩ ⟨h,hu⟩
  have hne (i : t) : (V i).Nonempty := by
    rw [show V i = U i ∩ s from inter_comm _ _]
    exact mem_closure_iff.mp i.val.property _ (ho i) (hx i)
  have h := of_finite_connected_cover V hc he (fun i => hs.inter (ho i)) hne
    (fun a => IsOpen a ∧ a ⊆ s ∧ DLSLocalPoincare μ q f E a)
    (fun i => ⟨hs.inter (ho i),inter_subset_left,hp i⟩) (by
      rintro a b ⟨ha,ha',ha''⟩ ⟨hb,hb',hb''⟩ hab
      exact ⟨ha.union hb,union_subset ha' hb',ha''.union hb'' hq hq' hm
        ha.measurableSet hb.measurableSet (ne_top_of_le_ne_top hfin (measure_mono hb'))
        (hpos _ (inter_subset_left.trans ha') (ha.inter hb) hab)⟩)
  exact h.2.2

end Cover
end LeanGeometry.QValued

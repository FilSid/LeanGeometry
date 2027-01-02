module

public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Data.Set.UnionLift

/-! # Gluing the exterior and material disk diffeomorphisms

In Ilmanen (1995), Theorem 1(iii), the maps on an open exterior and disjoint
replacement disks must agree on the collars. Agreement of the inverses on the
target overlaps rules out identifying a disk point with an exterior point.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set TopologicalSpace Topology
open scoped ContDiff Manifold

variable {ι M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [ChartedSpace H M] [ChartedSpace H' N]

private theorem exists_smoothMap_of_openCover
    (V : Opens M) (U : Opens N) (S : ι → Opens M) (T : ι → Opens N)
    (f : ∀ i, Diffeomorph I J (S i) (T i) ∞)
    (hV : (V : Set M) = ⋃ i, (S i : Set M))
    (hU : (U : Set N) = ⋃ i, (T i : Set N))
    (hf : ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j),
      (f i ⟨x, hi⟩).val = (f j ⟨x, hj⟩).val) :
    ∃ F : V → U, ContMDiff I J ∞ F ∧
      ∀ i (x : V) (hx : x.val ∈ S i), (F x).val = (f i ⟨x.val, hx⟩).val := by
  classical
  have hsub (i : ι) : T i ≤ U :=
    (subset_iUnion (fun j ↦ (T j : Set N)) i).trans hU.symm.subset
  let g (i : ι) : S i → U := Opens.inclusion (hsub i) ∘ f i
  have hg (i : ι) : ContMDiff I J ∞ (g i) :=
    (contMDiff_inclusion (hsub i)).comp (f i).contMDiff
  let F : V → U := iUnionLift (fun i ↦ (S i : Set M)) g
    (fun i j x hi hj ↦ Subtype.ext (hf i j x hi hj)) V hV.subset
  have heq (i : ι) (x : V) (hx : x.val ∈ S i) : F x = g i ⟨x.val, hx⟩ :=
    iUnionLift_of_mem (S := fun j ↦ (S j : Set M)) (f := g) (i := i) x hx
  refine ⟨F, ?_, fun i x hx ↦ congrArg Subtype.val (heq i x hx)⟩
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hV.subset x.property)
  -- On this neighbourhood the lift factors through just one open piece.
  let p : V → S i := fun y ↦ if h : y.val ∈ S i then ⟨y.val, h⟩ else ⟨x.val, hi⟩
  have hnear : ∀ᶠ y : V in 𝓝 x, y.val ∈ S i :=
    ((S i).isOpen.preimage continuous_subtype_val).eventually_mem hi
  have hp : ContMDiffAt I I ∞ p x := by
    apply (ContMDiffAt.subtypeVal_comp_iff (S i) p x).mp
    apply (contMDiff_subtype_val (I := I) (U := V)).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [hnear] with y hy
    simp only [comp_apply, p, dite_eq_left hy]
  apply ((hg i).contMDiffAt.comp x hp).congr_of_eventuallyEq
  filter_upwards [hnear] with y hy
  simp only [comp_apply, p, dite_eq_left hy, heq i y hy]

/-- Glue diffeomorphisms on an open cover, checking both source and target
overlaps. Neither cover is required to be finite or locally finite. -/
public theorem exists_diffeomorph_of_openCover
    (V : Opens M) (U : Opens N) (S : ι → Opens M) (T : ι → Opens N)
    (f : ∀ i, Diffeomorph I J (S i) (T i) ∞)
    (hV : (V : Set M) = ⋃ i, (S i : Set M))
    (hU : (U : Set N) = ⋃ i, (T i : Set N))
    (hf : ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j),
      (f i ⟨x, hi⟩).val = (f j ⟨x, hj⟩).val)
    (hg : ∀ i j y (hi : y ∈ T i) (hj : y ∈ T j),
      ((f i).symm ⟨y, hi⟩).val = ((f j).symm ⟨y, hj⟩).val) :
    ∃ F : Diffeomorph I J V U ∞,
      (∀ i (x : V) (hx : x.val ∈ S i), (F x).val = (f i ⟨x.val, hx⟩).val) ∧
      (∀ i (y : U) (hy : y.val ∈ T i), (F.symm y).val = ((f i).symm ⟨y.val, hy⟩).val) := by
  obtain ⟨F, hF, hF_eq⟩ := exists_smoothMap_of_openCover V U S T f hV hU hf
  obtain ⟨G, hG, hG_eq⟩ := exists_smoothMap_of_openCover U V T S (fun i ↦ (f i).symm) hU hV hg
  refine ⟨⟨⟨F, G, ?_, ?_⟩, hF, hG⟩, hF_eq, hG_eq⟩
  · intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hV.subset x.property)
    have h : (F x).val ∈ T i := (hF_eq i x hi).symm ▸ (f i ⟨x.val, hi⟩).property
    have heq : (⟨(F x).val, h⟩ : T i) = f i ⟨x.val, hi⟩ := Subtype.ext (hF_eq i x hi)
    apply Subtype.ext
    rw [hG_eq i _ h, heq, (f i).symm_apply_apply]
  · intro y
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hU.subset y.property)
    have h : (G y).val ∈ S i := (hG_eq i y hi).symm ▸ ((f i).symm ⟨y.val, hi⟩).property
    have heq : (⟨(G y).val, h⟩ : S i) = (f i).symm ⟨y.val, hi⟩ := Subtype.ext (hG_eq i y hi)
    apply Subtype.ext
    rw [hF_eq i _ h, heq, (f i).apply_symm_apply]

private theorem overlap_agreement_of_disjoint {P : Type*}
    (A : Opens M) (S : ι → Opens M)
    (f : ∀ i : Option ι, ↥(i.elim A S) → P)
    (hd : Pairwise (Disjoint on fun i ↦ (S i : Set M)))
    (h : ∀ i x (ha : x ∈ A) (hs : x ∈ S i),
      f none ⟨x, ha⟩ = f (some i) ⟨x, hs⟩) :
    ∀ (i j : Option ι) (x : M) (hi : x ∈ i.elim A S) (hj : x ∈ j.elim A S),
      f i ⟨x, hi⟩ = f j ⟨x, hj⟩ := by
  rintro (_ | i) (_ | j) x hi hj
  · rfl
  · exact h j x hi hj
  · exact (h i x hj hi).symm
  · by_cases heq : i = j
    · subst j
      rfl
    · exact (disjoint_left.mp (hd heq) hi hj).elim

/-- Glue a diffeomorphism of the exterior to maps of pairwise disjoint open disks.
For each target overlap, it suffices to know that the exterior inverse lands in
the corresponding source disk. Forward agreement then forces inverse agreement. -/
public theorem exists_diffeomorph_of_disjoint_disks
    (V : Opens M) (U : Opens N) (A : Opens M) (B : Opens N)
    (S : ι → Opens M) (T : ι → Opens N)
    (g : Diffeomorph I J A B ∞) (f : ∀ i, Diffeomorph I J (S i) (T i) ∞)
    (hV : (V : Set M) = (A : Set M) ∪ ⋃ i, (S i : Set M))
    (hU : (U : Set N) = (B : Set N) ∪ ⋃ i, (T i : Set N))
    (hS : Pairwise (Disjoint on fun i ↦ (S i : Set M)))
    (hT : Pairwise (Disjoint on fun i ↦ (T i : Set N)))
    (hf : ∀ i (x : A) (hx : x.val ∈ S i), (g x).val = (f i ⟨x.val, hx⟩).val)
    (hpre : ∀ i (y : B), y.val ∈ T i → (g.symm y).val ∈ S i) :
    ∃ F : Diffeomorph I J V U ∞,
      (∀ (x : V) (hx : x.val ∈ A), (F x).val = (g ⟨x.val, hx⟩).val) ∧
      (∀ i (x : V) (hx : x.val ∈ S i), (F x).val = (f i ⟨x.val, hx⟩).val) ∧
      (∀ (y : U) (hy : y.val ∈ B), (F.symm y).val = (g.symm ⟨y.val, hy⟩).val) ∧
      (∀ i (y : U) (hy : y.val ∈ T i), (F.symm y).val = ((f i).symm ⟨y.val, hy⟩).val) := by
  have hg (i : ι) (y : B) (hy : y.val ∈ T i) :
      (g.symm y).val = ((f i).symm ⟨y.val, hy⟩).val := by
    have h : f i ⟨(g.symm y).val, hpre i y hy⟩ = ⟨y.val, hy⟩ :=
      Subtype.ext ((hf i (g.symm y) (hpre i y hy)).symm.trans
        (congrArg Subtype.val (g.apply_symm_apply y)))
    rw [← h, (f i).symm_apply_apply]
  let d : ∀ i : Option ι, Diffeomorph I J ↥(i.elim A S) ↥(i.elim B T) ∞
    | none => g
    | some i => f i
  have h₁ := overlap_agreement_of_disjoint A S (fun i x ↦ (d i x).val)
    hS (fun i x ha hs ↦ hf i ⟨x, ha⟩ hs)
  have h₂ := overlap_agreement_of_disjoint B T (fun i y ↦ ((d i).symm y).val)
    hT (fun i y hb ht ↦ hg i ⟨y, hb⟩ ht)
  obtain ⟨F, hF, hG⟩ := exists_diffeomorph_of_openCover V U
    (fun i : Option ι ↦ i.elim A S) (fun i : Option ι ↦ i.elim B T) d
    (by rw [iUnion_option]; exact hV) (by rw [iUnion_option]; exact hU) h₁ h₂
  exact ⟨F, hF none, fun i ↦ hF (some i), hG none, fun i ↦ hG (some i)⟩

end LeanGeometry.Ilmanen1995

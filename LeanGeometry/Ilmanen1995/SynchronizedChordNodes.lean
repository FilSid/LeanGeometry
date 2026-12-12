module

public import LeanGeometry.Ilmanen1995.CommonSlitSubdivision
public import LeanGeometry.Ilmanen1995.CommonPolygonShoreSubdivision
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring

/-! # One finite union of physical nodes and its pullback to the chords -/

namespace LeanGeometry.Ilmanen1995

open Function Set AffineMap
open scoped unitInterval

/-- Transfer a local unit parameter to the physical orientation. The
same involution is used to transfer back. -/
@[expose] public noncomputable def shoreParameter (reverse : Bool) (t : I) : I :=
  if reverse then unitInterval.symm t else t

@[simp] public theorem shoreParameter_involutive (reverse : Bool) :
    Involutive (shoreParameter reverse) := by
  intro t
  cases reverse <;> simp [shoreParameter,unitInterval.symm_symm]

/-- The affine interpolation of two closed unit parameters stays in the
unit interval. The endpoints need not be in increasing order. -/
@[expose] public noncomputable def unitAffine (a b t : I) : I :=
  ⟨lineMap a.val b.val t.val, by
    have h : lineMap a.val b.val t.val ∈ segment ℝ a.val b.val :=
      lineMap_mem_segment ℝ _ _ t.property
    exact (convex_Icc (0 : ℝ) 1).segment_subset a.property b.property h⟩

/-- Reversing the physical orientation reverses both endpoint order and
the parameter on every closed child edge. -/
public theorem unitAffine_symm (a b t : I) :
    unitInterval.symm (unitAffine a b t) =
      unitAffine (unitInterval.symm b) (unitInterval.symm a) (unitInterval.symm t) := by
  apply Subtype.ext
  simp only [unitAffine,unitInterval.coe_symm_eq,lineMap_apply_module,smul_eq_mul]
  ring

/-- The physical index of a refined subedge of a directed original
edge, with both shores using the same forward indexing. -/
@[expose] public def physicalRefinedEdge {E : Type*} {k : ℕ}
    (d : E × Bool) (j : Fin k) : E × Fin k :=
  (d.1, if d.2 then j.rev else j)

/-- The local path reads the canonical physical segment at every point,
including the endpoints and the reversed shore. -/
public theorem slitDirectedEdgePath_refined_physical {E X : Type*}
    (path : E → I → X) (d : E × Bool) {k : ℕ} (j : Fin k) (t : I) :
    slitDirectedEdgePath path d (refinedUnitEdgeParameter j t) =
      path (physicalRefinedEdge d j).1
        (refinedUnitEdgeParameter (physicalRefinedEdge d j).2 (shoreParameter d.2 t)) := by
  obtain ⟨e,b⟩ := d
  cases b
  · rfl
  · change path e (unitInterval.symm (refinedUnitEdgeParameter j t)) =
      path e (refinedUnitEdgeParameter j.rev (unitInterval.symm t))
    rw [refinedUnitEdgeParameter_rev]

/-- The complete finite set of physical unit parameters to mark on one
subedge. Each visit contributes its actual chord phases in the physical
direction. -/
@[expose] public noncomputable def physicalChordMarks {V E : Type*}
    (key : V → E) (reverse : V → Bool) (phase : V → I ≃o I)
    (marks : V → Set I) (e : E) : Set I :=
  ⋃ v : {v : V // key v = e}, (shoreParameter (reverse v.val) ∘ phase v.val) '' marks v.val

/-- A single ordered physical subdivision per edge. All other nodes
are pulled back from precisely these physical nodes. -/
public structure SynchronizedChordNodes {V E : Type*}
    (key : V → E) (reverse : V → Bool) (phase : V → I ≃o I) (marks : V → Set I) where
  count : E → ℕ
  pos : ∀ e, 0 < count e
  physical : ∀ e, Fin (count e+1) → I
  increasing : ∀ e, StrictMono (physical e)
  first : ∀ e, physical e 0 = 0
  last : ∀ e, physical e (Fin.last (count e)) = 1
  physical_range : ∀ e, range (physical e) = insert 0 (insert 1 (physicalChordMarks key reverse phase marks e))

/-- The physical union is formed once, before ordering any local
subdivision. Every mark comes from an original chord or a physical
endpoint. -/
public theorem exists_synchronizedChordNodes {V E : Type*} [Finite V]
    (key : V → E) (reverse : V → Bool) (phase : V → I ≃o I) (marks : V → Set I)
    (hFinite : ∀ v, (marks v).Finite) :
    Nonempty (SynchronizedChordNodes key reverse phase marks) := by
  classical
  have hF (e : E) : (physicalChordMarks key reverse phase marks e).Finite :=
    finite_iUnion fun v : {v : V // key v = e} ↦ (hFinite v.val).image _
  let T (e : E) := (Subtype.val : I → ℝ) '' physicalChordMarks key reverse phase marks e
  have hT (e : E) : T e ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨t,_,rfl⟩
    exact t.property
  choose n p hn hp h0 h1 hr using
    fun e ↦ exists_unitInterval_subdivision_nodes ((hF e).image Subtype.val) (hT e)
  have hRange (e : E) : range (p e) ⊆ Icc (0 : ℝ) 1 := by
    rw [hr]
    exact insert_subset_iff.mpr ⟨⟨le_rfl,zero_le_one⟩,
      insert_subset_iff.mpr ⟨⟨zero_le_one,le_rfl⟩,hT e⟩⟩
  let s (e : E) (i : Fin (n e+1)) : I := ⟨p e i,hRange e (mem_range_self i)⟩
  refine ⟨⟨n,hn,s,hp,fun e ↦ Subtype.ext (h0 e),fun e ↦ Subtype.ext (h1 e),?_⟩⟩
  intro e
  apply Set.image_injective.mpr (Subtype.val_injective (p := fun x : ℝ ↦ x ∈ Icc (0 : ℝ) 1))
  simp only [← range_comp,image_insert_eq]
  exact hr e

namespace SynchronizedChordNodes

variable {V E : Type*} {key : V → E} {reverse : V → Bool}
  {phase : V → I ≃o I} {marks : V → Set I}
  (S : SynchronizedChordNodes key reverse phase marks)

/-- Outer nodes in the increasing order of one original visit. -/
@[expose] public noncomputable def localOuter (v : V) (i : Fin (S.count (key v)+1)) : I :=
  shoreParameter (reverse v) (S.physical (key v) (if reverse v then i.rev else i))

/-- Pull every common outer node back by the inverse of this chord's
actual phase. -/
@[expose] public noncomputable def inner (v : V) (i : Fin (S.count (key v)+1)) : I :=
  (phase v).symm (S.localOuter v i)

@[simp] public theorem phase_inner (v : V) (i : Fin (S.count (key v)+1)) :
    phase v (S.inner v i) = S.localOuter v i := (phase v).apply_symm_apply _

public theorem localOuter_increasing (v : V) : StrictMono (S.localOuter v) := by
  intro i j hij
  unfold localOuter shoreParameter
  split
  · exact unitInterval.strictAnti_symm (S.increasing (key v) (Fin.rev_lt_rev.mpr hij))
  · exact S.increasing (key v) hij

public theorem inner_increasing (v : V) : StrictMono (S.inner v) :=
  (phase v).symm.strictMono.comp (S.localOuter_increasing v)

public theorem localOuter_endpoints (v : V) :
    S.localOuter v 0 = 0 ∧ S.localOuter v (Fin.last (S.count (key v))) = 1 := by
  unfold localOuter shoreParameter
  cases reverse v <;>
    simp [Fin.rev_zero,Fin.rev_last,S.first,S.last,unitInterval.symm_zero,unitInterval.symm_one]

public theorem inner_endpoints (v : V) :
    S.inner v 0 = 0 ∧ S.inner v (Fin.last (S.count (key v))) = 1 := by
  have hr := S.localOuter_endpoints v
  unfold inner
  rw [hr.1,hr.2]
  exact ⟨(phase v).symm.map_bot,(phase v).symm.map_top⟩

/-- All native core edge nodes survive on the refined inner chord. -/
public theorem marks_subset_inner (v : V) : marks v ⊆ range (S.inner v) := by
  intro t ht
  have hM : shoreParameter (reverse v) (phase v t) ∈
      physicalChordMarks key reverse phase marks (key v) :=
    mem_iUnion.mpr ⟨⟨v,rfl⟩,mem_image_of_mem _ ht⟩
  have hP : shoreParameter (reverse v) (phase v t) ∈ range (S.physical (key v)) := by
    rw [S.physical_range]
    exact mem_insert_of_mem _ (mem_insert_of_mem _ hM)
  obtain ⟨i,hi⟩ := hP
  have hI : shoreParameter (reverse v) (S.physical (key v) i) = phase v t :=
    (congrArg (shoreParameter (reverse v)) hi).trans (shoreParameter_involutive _ _)
  have hPre (j : Fin (S.count (key v)+1)) (hj : S.localOuter v j = phase v t) :
      t ∈ range (S.inner v) := ⟨j,(congrArg (phase v).symm hj).trans ((phase v).symm_apply_apply _)⟩
  cases hb : reverse v
  · exact hPre i (by simpa [localOuter,hb] using hI)
  · exact hPre i.rev (by simpa [localOuter,hb,Fin.rev_rev] using hI)

/-- Converting back to the physical orientation gives the exact affine
subedge readout. This equality is pointwise on the entire closed edge. -/
public theorem localOuter_affine_physical (v : V) (j : Fin (S.count (key v))) (t : I) :
    let i := if reverse v then j.rev else j
    shoreParameter (reverse v)
        (unitAffine (S.localOuter v j.castSucc) (S.localOuter v j.succ) t) =
      unitAffine (S.physical (key v) i.castSucc) (S.physical (key v) i.succ)
        (shoreParameter (reverse v) t) := by
  intro i
  cases hb : reverse v
  · simp [localOuter,shoreParameter,hb,i]
  · simpa only [localOuter,shoreParameter,hb,ite_true,i,Fin.rev_castSucc,
      Fin.rev_succ,unitInterval.symm_symm] using
      unitAffine_symm
        (unitInterval.symm (S.physical (key v) j.rev.succ))
        (unitInterval.symm (S.physical (key v) j.rev.castSucc)) t

end SynchronizedChordNodes
end LeanGeometry.Ilmanen1995

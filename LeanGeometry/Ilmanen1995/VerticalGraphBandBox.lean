module

public import LeanGeometry.Ilmanen1995.ClosedBoundaryPushBoxes
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Algebra.Affine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A closed product between a true graph boundary and a straight inner edge -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Set Function Topology
open scoped unitInterval

/-- Closed local graph model for a surface with actual interior above it. -/
@[expose] public def graphEpigraph (φ : ℝ → ℝ) : Set (ℝ × ℝ) := {z | φ z.1 ≤ z.2}

/-- An actual graph chart supplies a closed product band whose upper
trace in the same coordinates is exactly the chosen straight segment.
Its interior has positive depth, and the central band is open in the
half-plane topology through the lower boundary. -/
public theorem exists_verticalGraphBand_box
    {X : Type*} [TopologicalSpace X] [T2Space X] {V : Set X}
    (φ : ℝ → ℝ) {l r L R : ℝ} (hLR : l < r)
    (hφ : ContinuousOn φ (Icc l r))
    (e : OpenPartialHomeomorph ↥(graphEpigraph φ) X)
    (hAbove : ∀ x ∈ Icc l r, φ x < lineMap L R ((x-l)/(r-l)))
    (hBand : ∀ (z : ↥(graphEpigraph φ)), z.val.1 ∈ Icc l r →
      z.val.2 ≤ lineMap L R ((z.val.1-l)/(r-l)) → z ∈ e.source)
    (hSide : ∀ z ∈ e.source, e z ∈ V ↔ φ z.val.1 < z.val.2) :
    ∃ c : I × I → X, IsClosedEmbedding c ∧ IsOpen (c '' boundaryPushBoxCore) ∧
      (∀ u, c u ∈ V ↔ 0 < u.2) ∧
      (∀ s : I, (e.symm (c (s,0))).val = (lineMap l r s.val,φ (lineMap l r s.val))) ∧
      (∀ s : I, (e.symm (c (s,1))).val = lineMap (l,L) (r,R) s.val) := by
  let top (x : ℝ) := lineMap L R ((x-l)/(r-l))
  let x (s : I) := lineMap l r s.val
  have hDiff : 0 < r-l := sub_pos.mpr hLR
  have hx (s : I) : x s ∈ Icc l r :=
    (segment_eq_Icc hLR.le) ▸ lineMap_mem_segment ℝ _ _ s.property
  have hxC : Continuous x := lineMap_continuous.comp continuous_subtype_val
  have hφC : Continuous (fun s : I ↦ φ (x s)) := hφ.comp_continuous hxC hx
  have hTopC : Continuous top :=
    lineMap_continuous.comp ((continuous_id.sub continuous_const).div_const _)
  let y (z : I × I) := φ (x z.1) + z.2.val*(top (x z.1)-φ (x z.1))
  have hGap (s : I) : 0 < top (x s)-φ (x s) := sub_pos.mpr (hAbove _ (hx s))
  let g (z : I × I) : ↥(graphEpigraph φ) :=
    ⟨(x z.1,y z),by
      exact le_add_of_nonneg_right (mul_nonneg z.2.property.1 (hGap z.1).le)⟩
  have hY : Continuous y := (hφC.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).mul
      (((hTopC.comp hxC).comp continuous_fst).sub (hφC.comp continuous_fst)))
  have hg : Continuous g := ((hxC.comp continuous_fst).prodMk hY).subtype_mk _
  have hSrc (z : I × I) : g z ∈ e.source := by
    apply hBand _ (hx z.1)
    change φ (x z.1) + z.2.val*(top (x z.1)-φ (x z.1)) ≤ top (x z.1)
    have h := mul_le_of_le_one_left (hGap z.1).le z.2.property.2
    linarith
  have hxI : Injective x := by
    intro a b hh
    have hh' : lineMap l r a.val = lineMap l r b.val := hh
    have h := (show Injective (lineMap l r : ℝ → ℝ) from lineMap_injective ℝ hLR.ne) hh'
    exact Subtype.ext h
  have hgI : Injective g := by
    rintro ⟨s,t⟩ ⟨u,v⟩ h
    have he := congrArg Subtype.val h
    have hX : x s = x u := congrArg (fun z : ℝ × ℝ ↦ z.1) he
    have hS : s = u := hxI hX
    subst u
    have hY' := congrArg (fun z : ℝ × ℝ ↦ z.2) he
    change φ (x s) + t.val*(top (x s)-φ (x s)) =
      φ (x s) + v.val*(top (x s)-φ (x s)) at hY'
    have hSecond : t = v := Subtype.ext
      (mul_right_cancel₀ (hGap s).ne' (add_left_cancel hY'))
    exact Prod.ext rfl hSecond
  let c := e ∘ g
  have hc := e.continuousOn.comp_continuous hg hSrc
  have hcI : Injective c := fun a b h ↦ hgI (e.injOn (hSrc a) (hSrc b) h)
  have hRead (z : I × I) : e.symm (c z) = g z := e.left_inv (hSrc z)
  let Core : Set ↥(graphEpigraph φ) := {z | z.val.1 ∈ Ioo l r ∧ z.val.2 < top z.val.1}
  have hOpen : IsOpen Core :=
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_lt (continuous_snd.comp continuous_subtype_val)
        (hTopC.comp (continuous_fst.comp continuous_subtype_val)))
  have hCore : g '' boundaryPushBoxCore = Core := by
    ext a
    constructor
    · rintro ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
      have hxMid : x s ∈ Ioo l r :=
        (openSegment_eq_Ioo hLR) ▸ lineMap_mem_openSegment ℝ _ _ hs
      refine ⟨hxMid,?_⟩
      change φ (x s) + t.val*(top (x s)-φ (x s)) < top (x s)
      have hh := mul_lt_of_lt_one_left (hGap s) ht
      linarith
    · rintro ⟨ha,hTop⟩
      let q := (a.val.1-l)/(r-l)
      have hq₀ : 0 < q := div_pos (sub_pos.mpr ha.1) hDiff
      have hq₁ : q < 1 := (div_lt_one₀ hDiff).mpr (sub_lt_sub_right ha.2 l)
      let s : I := ⟨q,hq₀.le,hq₁.le⟩
      have hx' : x s = a.val.1 := by
        change lineMap l r ((a.val.1-l)/(r-l)) = a.val.1
        rw [lineMap_apply_module',smul_eq_mul,div_mul_cancel₀ _ hDiff.ne']
        ring
      have hDelta : 0 < top a.val.1 - φ a.val.1 := (hx' ▸ hGap s)
      let u := (a.val.2-φ a.val.1)/(top a.val.1-φ a.val.1)
      have hu₀ : 0 ≤ u := div_nonneg (sub_nonneg.mpr a.property) hDelta.le
      have hu₁ : u < 1 := (div_lt_one₀ hDelta).mpr (sub_lt_sub_right hTop _)
      let t : I := ⟨u,hu₀,hu₁.le⟩
      refine ⟨(s,t),⟨⟨hq₀,hq₁⟩,hu₁⟩,Subtype.ext (Prod.ext hx' ?_)⟩
      change φ (x s) + t.val*(top (x s)-φ (x s)) = a.val.2
      rw [hx']
      change φ a.val.1 + ((a.val.2-φ a.val.1)/(top a.val.1-φ a.val.1))*
        (top a.val.1-φ a.val.1) = a.val.2
      rw [div_mul_cancel₀ _ hDelta.ne']
      ring
  have hcCore : IsOpen (c '' boundaryPushBoxCore) := by
    rw [show c '' boundaryPushBoxCore = e '' Core from by
      change (e ∘ g) '' boundaryPushBoxCore = _
      rw [image_comp,hCore]]
    apply e.isOpen_image_of_subset_source hOpen
    rw [← hCore]
    rintro _ ⟨a,_,rfl⟩
    exact hSrc a
  refine ⟨c,hc.isClosedEmbedding hcI,hcCore,?_,?_,?_⟩
  · intro z
    change e (g z) ∈ V ↔ _
    rw [hSide _ (hSrc z)]
    change φ (x z.1) < φ (x z.1) + z.2.val*(top (x z.1)-φ (x z.1)) ↔ 0 < z.2
    rw [lt_add_iff_pos_right,mul_pos_iff_of_pos_right (hGap z.1)]
    rfl
  · intro s
    rw [hRead]
    change (x s,φ (x s)+(0 : ℝ)*(top (x s)-φ (x s))) = _
    rw [zero_mul,add_zero]
  · intro s
    rw [hRead]
    change (x s,φ (x s)+(1 : ℝ)*(top (x s)-φ (x s))) = _
    have hTime : (x s-l)/(r-l) = s.val := by
      change (lineMap l r s.val-l)/(r-l) = s.val
      rw [lineMap_apply_module',smul_eq_mul]
      rw [add_sub_cancel_right,mul_div_cancel_right₀ _ hDiff.ne']
    exact Prod.ext rfl (by rw [one_mul,add_sub_cancel,show top (x s) = lineMap L R s.val from
      congrArg (lineMap L R : ℝ → ℝ) hTime]; rfl)

end LeanGeometry.Ilmanen1995

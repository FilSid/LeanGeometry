module

public import LeanGeometry.Ilmanen1995.MaterialCutOpenBoundary
public import LeanGeometry.Ilmanen1995.MaterialSlitOpenEdgeGermLiftContinuity
public import LeanGeometry.Ilmanen1995.MaterialSlitBoundaryFibers
import LeanGeometry.Ilmanen1995.MaterialOriginalEdgeSubdivisionSides
import all LeanGeometry.Ilmanen1995.MaterialFinalFaces

/-! # Admissible open-edge shores of a fixed material face -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Function Set Topology

variable {M ι : Type*} [TopologicalSpace M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} (p : ∀ i, Fin (n i+1) → ℝ) (f : ConnectedComponents ↥U)

local notation "E" => Σ i, Fin (n i)
local notation "Γ" => Sum.elim α F.path

/-- Index admissibility by one fixed original face and one actual edge
of the common refinement. The unsigned label denotes the original
boundary shore, provided it is incident with this face. A signed label
denotes one of the two shores of a slit belonging to this face. -/
@[expose] public def RefinedOpenShoreAdmissible (e : E) : Option Bool → Prop
  | none => (∃ i : ι, e.1 = Sum.inl i) ∧
      ∃ x ∈ periodicGraphOpenEdge Γ p e,
        x ∈ closure (connectedComponentIn U (F.representative f).val)
  | some _ => ∃ k : Fin (F.cuts f).length, e.1 = Sum.inr ⟨f,k⟩

/-- The open shore labels carried by this one physical refined edge. -/
public abbrev RefinedOpenShoreLabel (e : E) :=
  {s : Option Bool // F.RefinedOpenShoreAdmissible α p f e s}

/-- The finite catalogue for an entire chosen material face. Edge
identity is retained before selecting the unsigned or signed shore. -/
public abbrev RefinedBoundaryOpenShore :=
  Σ e : E, F.RefinedOpenShoreLabel α p f e

public instance finite_refinedOpenShore [Finite ι] [Finite (ConnectedComponents ↥U)] :
    Finite (F.RefinedBoundaryOpenShore α p f) :=
  inferInstanceAs (Finite (Σ _ : E, _))

/-- The original boundary edge contributes one unsigned shore exactly
when incidence holds at any of its interior points. -/
public def refinedOpenShoreLabelOriginalEquiv (i : ι) (j : Fin (n (Sum.inl i))) :
    F.RefinedOpenShoreLabel α p f ⟨Sum.inl i,j⟩ ≃
      {_u : Unit // ∃ x ∈ periodicGraphOpenEdge Γ p ⟨Sum.inl i,j⟩,
        x ∈ closure (connectedComponentIn U (F.representative f).val)} where
  toFun
    | ⟨none,h⟩ => ⟨(),h.2⟩
    | ⟨some _,h⟩ => False.elim (by
        obtain ⟨k,hEq⟩ := h
        exact Sum.inl_ne_inr (show (Sum.inl i : ι ⊕ F.Cut) = Sum.inr ⟨f,k⟩ from hEq))
  invFun u := ⟨none,⟨⟨i,rfl⟩,u.property⟩⟩
  left_inv := by
    rintro ⟨s,h⟩
    cases s with
    | none => rfl
    | some b =>
      obtain ⟨k,hEq⟩ := h
      exact (Sum.inl_ne_inr (show (Sum.inl i : ι ⊕ F.Cut) = Sum.inr ⟨f,k⟩ from hEq)).elim
  right_inv := by rintro ⟨⟨⟩,_⟩; rfl

/-- A slit belonging to the chosen face contributes exactly its two
signed shores. The equivalence preserves the given sign. -/
public def refinedOpenShoreLabelSlitEquiv (k : Fin (F.cuts f).length)
    (j : Fin (n (Sum.inr ⟨f,k⟩))) :
    F.RefinedOpenShoreLabel α p f ⟨Sum.inr ⟨f,k⟩,j⟩ ≃ Bool where
  toFun
    | ⟨some b,_⟩ => b
    | ⟨none,h⟩ => False.elim (by
        obtain ⟨⟨i,hEq⟩,_⟩ := h
        exact Sum.inr_ne_inl (show (Sum.inr ⟨f,k⟩ : ι ⊕ F.Cut) = Sum.inl i from hEq))
  invFun b := ⟨some b,⟨k,rfl⟩⟩
  left_inv := by
    rintro ⟨s,h⟩
    cases s with
    | some b => rfl
    | none =>
      obtain ⟨⟨i,hEq⟩,_⟩ := h
      exact (Sum.inr_ne_inl (show (Sum.inr ⟨f,k⟩ : ι ⊕ F.Cut) = Sum.inl i from hEq)).elim
  right_inv _ := rfl

/-- A slit of a different original face contributes no shore. -/
public theorem isEmpty_refinedOpenShoreLabel_otherSlit (c : F.Cut) (hc : c.1 ≠ f)
    (j : Fin (n (Sum.inr c))) : IsEmpty (F.RefinedOpenShoreLabel α p f ⟨Sum.inr c,j⟩) := by
  constructor
  rintro ⟨s,h⟩
  cases s with
  | none =>
    obtain ⟨⟨i,hEq⟩,_⟩ := h
    exact Sum.inr_ne_inl (show (Sum.inr c : ι ⊕ F.Cut) = Sum.inl i from hEq)
  | some b =>
    obtain ⟨_,hEq⟩ := h
    exact hc (congrArg Sigma.fst (Sum.inr.inj hEq))

variable (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)

include data in
/-- An open refined slit lies in the original material component of its
owner, because its actual original parameter lies strictly between 0
and 1. In particular it misses the physical closure of any other face. -/
public theorem disjoint_refinedOpenSlit_closure_otherFinalFace (c : F.Cut) (hc : c.1 ≠ f)
    (j : Fin (n (Sum.inr c))) :
    Disjoint (periodicGraphOpenEdge Γ p ⟨Sum.inr c,j⟩) (closure (F.finalFace f)) := by
  apply disjoint_left.mpr
  intro x hx hxf
  obtain ⟨t,ht,htx⟩ := hx
  have hL := data.node_mem_unitInterval (Sum.inr c) j.castSucc
  have hR := data.node_mem_unitInterval (Sum.inr c) j.succ
  have hxC := F.open_path_subset_face c ⟨t,⟨hL.1.trans_lt ht.1,ht.2.trans_le hR.2⟩,htx⟩
  have hUp : x ∈ U := connectedComponentIn_subset _ _ hxC
  have hxF : x ∈ connectedComponentIn U (F.representative f).val := by
    have h := closure_mono (show F.finalFace f ⊆ connectedComponentIn U _
      from sdiff_subset) hxf
    exact closure_connectedComponentIn_inter_subset ⟨h,hUp⟩
  exact hc ((F.original_label hxC).symm.trans (F.original_label hxF))

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

namespace LeanGeometry.Ilmanen1995.MaterialIntervalSubdivision

open Set

variable {M ι : Type*} [TopologicalSpace M] {γ : ι → ℝ → M} {V : Set M}
  {n : ι → ℕ} {p : ∀ i, Fin (n i+1) → ℝ} (data : MaterialIntervalSubdivision γ V n p)

local notation "I°" => Ioo (0 : ℝ) 1
local notation "E" => Σ i, Fin (n i)

include data in
/-- A physical nonvertex in the common graph determines its actual
open edge and normalized edge parameter. Other closed carriers are
excluded by the subdivision's disjointness statement. -/
public theorem existsUnique_openEdgeParameter_of_mem_graph_not_vertex {x : M}
    (hx : x ∈ ⋃ e : E, periodicGraphClosedEdge γ p e)
    (hV : x ∉ periodicGraphVertices γ p) :
    ∃! et : E × I°, periodicGraphEdgePath γ p et.1 et.2.val = x := by
  obtain ⟨e,he,hUnique⟩ := data.existsUnique_openEdge_of_mem_graph_not_vertex hx hV
  obtain ⟨t,ht,htx⟩ := (data.interior e).symm ▸ he
  refine ⟨(e,⟨t,ht⟩),htx,?_⟩
  rintro ⟨j,s⟩ hs
  have hsj : x ∈ periodicGraphOpenEdge γ p j :=
    data.interior j ▸ ⟨s.val,s.property,hs⟩
  have hje := hUnique j hsj
  subst j
  let s' : unitInterval := ⟨s.val,Ioo_subset_Icc_self s.property⟩
  let t' : unitInterval := ⟨t,Ioo_subset_Icc_self ht⟩
  have ht' : s' = t' := (data.embed e).injective (hs.trans htx.symm)
  exact congrArg (Prod.mk e) (Subtype.ext (congrArg (fun z : unitInterval ↦ z.val) ht'))

end LeanGeometry.Ilmanen1995.MaterialIntervalSubdivision

module

public import LeanGeometry.Ilmanen1995.MaterialShoreCatalogIdentification
public import LeanGeometry.Ilmanen1995.MaterialBoundaryOpenEdgeCatalogSections
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Match a recovered closed shore to its intrinsic open bank labels -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1
local notation "inUnit" => MaterialCutOpen.openUnitParam

namespace MaterialIntervalSubdivision

variable {M J : Type*} [TopologicalSpace M] {Γ : J → ℝ → M} {marks : Set M}
  {n : J → ℕ} {p : ∀ i, Fin (n i+1) → ℝ} (data : MaterialIntervalSubdivision Γ marks n p)

include data in
/-- Along the open physical edges both the actual edge and its parameter
are determined before a lifted bank label is chosen. -/
public theorem injective_openEdgeParameter : Injective
    (fun st : (Σ i, Fin (n i)) × I° ↦ periodicGraphEdgePath Γ p st.1 st.2.val) := by
  rintro ⟨e,t⟩ ⟨g,u⟩ h
  change periodicGraphEdgePath Γ p e t.val = periodicGraphEdgePath Γ p g u.val at h
  have htOpen : periodicGraphEdgePath Γ p e t.val ∈ periodicGraphOpenEdge Γ p e :=
    data.interior e ▸ mem_image_of_mem _ t.property
  have huClosed : periodicGraphEdgePath Γ p g u.val ∈ periodicGraphClosedEdge Γ p g :=
    data.carrier g ▸ mem_image_of_mem _ (Ioo_subset_Icc_self u.property)
  have heg : e = g := by
    by_contra hne
    exact disjoint_left.mp (data.avoids_other e g hne) htOpen (h.symm ▸ huClosed)
  subst g
  have heq : inUnit t = inUnit u := (data.embed e).injective h
  exact Prod.ext rfl (Subtype.ext (congrArg (fun v : I ↦ v.val) heq))

end MaterialIntervalSubdivision

namespace MaterialFaceSlitFamily

variable {M J : Type*} [TopologicalSpace M] [T2Space M] {U : Set M} [Finite J]
  [Finite (ConnectedComponents ↥U)] (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)
  (α : J → ℝ → M) {marks : Set M} {n : J ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) marks n p)

local notation "Γ" => Sum.elim α F.path
local notation "A" => F.finalFace f
local notation "Edge" => Σ i, Fin (n i)
local notation "Shore" => F.RefinedBoundaryOpenShore α p f
local notation "W" => periodicGraphVertices Γ p
local notation "path" => periodicGraphEdgePath Γ p

include data in
/-- The open bank catalogue fixes a single matching to the given closed
final family. It preserves the common physical edge, and actual
lifted equality holds on the whole open parameter interval. -/
public theorem exists_native_relabeling_of_final_shoreLift
    (C : ∀ e : Edge, MaterialOpenEdgeLiftCatalog A (fun t : I° ↦ path e t.val)
      (F.RefinedOpenShoreLabel α p f e))
    (L : Shore → I → ↥(MaterialCutOpen.boundary A)) (hL : ∀ s, Continuous (L s))
    (hRead : ∀ s t, (L s t).val.project.val = path s.1 t.val)
    (hUnique : ∀ z : ↥(MaterialCutOpen.boundary A), z.val.project.val ∉ W →
      ∃! st : Shore × I°, L st.1 (inUnit st.2) = z) :
    ∃ e : Shore ≃ Shore, (∀ s, (e s).1 = s.1) ∧
      ∀ s (t : I°), (L (e s) (inUnit t)).val = (C s.1).lift s.2 t := by
  let Q (s : Shore) (t : I°) := (L s (inUnit t)).val
  let P (s : Shore) (t : I°) := (C s.1).lift s.2 t
  let : T2Space (MaterialCutOpen A) := MaterialCutOpen.t2Space
  let : ConnectedSpace (I° : Set ℝ) := isConnected_iff_connectedSpace.mp
    (isConnected_Ioo (by norm_num : (0 : ℝ) < 1))
  let t₀ : I° := ⟨1/2,by norm_num⟩
  have hProjP (s : Shore) (t : I°) : (P s t).project.val = path s.1 t.val := (C s.1).project_lift s.2 t
  have hProjQ (s : Shore) (t : I°) : (Q s t).project.val = path s.1 t.val := hRead s (inUnit t)
  have hOff (s : Shore) (t : I°) : path s.1 t.val ∉ W :=
    disjoint_left.mp (data.openEdge_disjoint_vertices s.1)
      (data.interior s.1 ▸ mem_image_of_mem _ t.property)
  have hPinj (t : I°) : Injective (fun s ↦ P s t) := by
    rintro ⟨a,s⟩ ⟨b,u⟩ he
    have hPhysical : path a t.val = path b t.val :=
      (hProjP ⟨a,s⟩ t).symm.trans ((congrArg (fun z : MaterialCutOpen A ↦ z.project.val) he).trans
        (hProjP ⟨b,u⟩ t))
    have hPair : (a,t) = (b,t) := data.injective_openEdgeParameter hPhysical
    have hab : a = b := congrArg Prod.fst hPair
    subst b
    have hu : ((C a).lift u t).project.val = path a t.val := (C a).project_lift u t
    obtain ⟨_,_,hUni⟩ := (C a).existsUnique_lift t ((C a).lift u t) hu
    exact congrArg (Sigma.mk a) ((hUni s he).trans (hUni u rfl).symm)
  have hQinj (t : I°) : Injective (fun s ↦ Q s t) := by
    intro s u he
    obtain ⟨_,_,hUni⟩ := hUnique (L u (inUnit t)) ((hRead u (inUnit t)).symm ▸ hOff u t)
    exact congrArg Prod.fst ((hUni (s,t) (Subtype.ext he)).trans (hUni (u,t) rfl).symm)
  have hRange (t : I°) : range (fun s ↦ P s t) = range (fun s ↦ Q s t) := by
    apply subset_antisymm
    · rintro _ ⟨s,rfl⟩
      let z : ↥(MaterialCutOpen.boundary A) := ⟨P s t,(C s.1).boundary_lift s.2 t⟩
      obtain ⟨⟨u,v⟩,he,_⟩ := hUnique z ((hProjP s t).symm ▸ hOff s t)
      have hPhysical : path u.1 v.val = path s.1 t.val :=
        (hRead u (inUnit v)).symm.trans ((congrArg (fun z : ↥(MaterialCutOpen.boundary A) ↦
          z.val.project.val) he).trans (hProjP s t))
      have hPair : (u.1,v) = (s.1,t) := data.injective_openEdgeParameter hPhysical
      have hParam : v = t := congrArg Prod.snd hPair
      subst v
      exact ⟨u,congrArg Subtype.val he⟩
    · rintro _ ⟨s,rfl⟩
      obtain ⟨l,hl,_⟩ := (C s.1).existsUnique_lift t (Q s t) (hProjQ s t)
      exact ⟨⟨s.1,l⟩,hl⟩
  have hPc (s : Shore) : Continuous (P s) := (C s.1).continuous_lift s.2
  have hQc (s : Shore) : Continuous (Q s) := continuous_subtype_val.comp ((hL s).comp
    (continuous_subtype_val.subtype_mk fun t : I° ↦ Ioo_subset_Icc_self t.property))
  obtain ⟨e,he⟩ := exists_equiv_of_continuous_finite_catalogs P Q t₀ hPc hQc hPinj hQinj hRange
  refine ⟨e,fun s ↦ ?_,fun s t ↦ (he s t).symm⟩
  have hPhys : path (e s).1 t₀.val = path s.1 t₀.val := (hProjQ (e s) t₀).symm.trans
    ((congrArg (fun z : MaterialCutOpen A ↦ z.project.val) (he s t₀).symm).trans (hProjP s t₀))
  have hPair : ((e s).1,t₀) = (s.1,t₀) := data.injective_openEdgeParameter hPhys
  exact congrArg Prod.fst hPair

include data in
/-- The entire closed final shore family can be read in the native bank
labels, including its exact two-port table at each actual fine vertex. -/
public theorem exists_finalClosedShoreLift_with_native_catalog {k : ℕ}
    (C : ∀ e : Edge, MaterialOpenEdgeLiftCatalog A (fun t : I° ↦ path e t.val)
      (F.RefinedOpenShoreLabel α p f e))
    (index : Fin k ≃ Shore) (start : Fin k → Bool) (next : Equiv.Perm (Fin k))
    (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A))
    (hH : ∀ i t, (H (slitBoundaryPoint next i t)).val.project.val =
      slitDirectedEdgePath (materialSlitEdgePath Γ p) ((index i).1,start i) t) :
    ∃ L : Shore → I → ↥(MaterialCutOpen.boundary A), (∀ s, Continuous (L s)) ∧
      (∀ s t, (L s t).val.project.val = path s.1 t.val) ∧
      (∀ s (t : I°), (L s (inUnit t)).val = (C s.1).lift s.2 t) ∧
      (∀ z : ↥(MaterialCutOpen.boundary A), z.val.project.val ∉ W →
        ∃! st : Shore × I°, L st.1 (inUnit st.2) = z) ∧
      ∀ z : ↥(MaterialCutOpen.boundary A), z.val.project.val ∈ W →
        Nonempty (Bool ≃ {u : Shore × Bool // materialShoreEndpointAt L u = z}) := by
  let L := materialClosedShoreLiftOfOccurrence index start next H
  have aux := data.materialClosedShoreLiftOfOccurrence_on_subdivision Sigma.fst index start next H hH
  dsimp only at aux
  obtain ⟨hL,hRead,hOpen,hCorner⟩ := aux
  obtain ⟨e,hEdge,hEq⟩ := F.exists_native_relabeling_of_final_shoreLift f α data C L hL hRead hOpen
  refine ⟨L ∘ e,fun s ↦ hL (e s), ?_,hEq,?_,?_⟩
  · intro s t
    change (L (e s) t).val.project.val = path s.1 t.val
    rw [hRead,hEdge]
  · intro z hz
    obtain ⟨st,hs,hUni⟩ := hOpen z hz
    let r := e.prodCongr (Equiv.refl I°)
    have hRe (w : Shore × I°) : (L ∘ e) w.1 (inUnit w.2) = L (r w).1 (inUnit (r w).2) := rfl
    refine ⟨r.symm st,?_,?_⟩
    · change (L ∘ e) (r.symm st).1 (inUnit (r.symm st).2) = z
      rw [hRe,r.apply_symm_apply]
      exact hs
    · intro w hw
      apply r.injective
      rw [r.apply_symm_apply]
      exact hUni (r w) ((hRe w).symm.trans hw)
  · intro z hz
    obtain ⟨j⟩ := hCorner z hz
    let r := e.prodCongr (Equiv.refl Bool)
    refine ⟨j.trans (Equiv.subtypeEquiv r.symm (fun u ↦ ?_))⟩
    change materialShoreEndpointAt L u = z ↔ materialShoreEndpointAt L (r (r.symm u)) = z
    rw [r.apply_symm_apply]

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995

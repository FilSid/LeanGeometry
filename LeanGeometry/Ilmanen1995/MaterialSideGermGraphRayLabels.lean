module

public import LeanGeometry.Ilmanen1995.MaterialSideGermGraph

/-! # Actual edge-end correspondence for a finite local family of material rays -/

namespace LeanGeometry.Ilmanen1995.MaterialIntervalSubdivision

open Filter Function Set Topology

local notation "I" => unitInterval

variable {ι M : Type*} [TopologicalSpace M]
  {γ : ι → ℝ → M} {marks : Set M} {n : ι → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision γ marks n p)

local notation "Edge" => (Σ i : ι, Fin (n i))
local notation "G" => (⋃ d : Edge, periodicGraphClosedEdge γ p d)
local notation "V" => periodicGraphVertices γ p
local notation "path" => slitDirectedEdgePath (materialSlitEdgePath γ p)

include data

private theorem directedPath_embedding (d : Edge × Bool) : IsEmbedding (path d) := by
  rcases d with ⟨d,b⟩
  cases b
  · exact (data.embed d).isEmbedding
  · exact (data.embed d).isEmbedding.comp unitInterval.symmHomeomorph.isEmbedding

private theorem directedPath_start (d : Edge × Bool) :
    path d 0 = periodicEdgeEndpoint γ p d := by
  rcases d with ⟨d,b⟩
  cases b
  · exact (data.ends d).1
  · change materialSlitEdgePath γ p d (unitInterval.symm 0) = _
    rw [unitInterval.symm_zero]
    exact (data.ends d).2

private theorem directedPath_range (d : Edge × Bool) :
    range (path d) = periodicGraphClosedEdge γ p d.1 := by
  rw [← data.carrier]
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    let u : I := if d.2 then unitInterval.symm t else t
    exact ⟨u.val,u.property,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    let t : I := ⟨u,hu⟩
    refine ⟨if d.2 then unitInterval.symm t else t,?_⟩
    rcases d with ⟨d,b⟩
    cases b <;> simp [slitDirectedEdgePath,materialSlitEdgePath,t,unitInterval.symm_symm]

/-- If a material ray follows an actual common-subdivision edge near its
starting vertex, it contains an entire positive interval of that edge
in the outgoing parameter. The interval is obtained by the intermediate
value theorem in the coordinate of the embedded edge itself. -/
public theorem exists_directedTail_subset_materialRay (d : Edge × Bool)
    {g : ℝ → M} {δ : ℝ} (hδ : 0 < δ) (hC : ContinuousOn g (Icc 0 δ))
    (hStart : g 0 = periodicEdgeEndpoint γ p d)
    (hMap : MapsTo g (Ioo 0 δ) (periodicGraphOpenEdge γ p d.1)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ t : I, t.val ∈ Ioo 0 η → path d t ∈ g '' Ioo 0 δ := by
  let s := δ / 2
  have hs : 0 < s := half_pos hδ
  have hsδ : s < δ := half_lt_self hδ
  let J := Icc (0 : ℝ) s
  let H := (data.directedPath_embedding d).toHomeomorph
  have hRange : MapsTo g J (range (path d)) := by
    intro z hz
    rw [data.directedPath_range d]
    by_cases h0 : z = 0
    · rw [h0,hStart,← data.directedPath_start d,← data.directedPath_range d]
      exact mem_range_self 0
    · exact image_mono Ioo_subset_Icc_self
        (hMap ⟨lt_of_le_of_ne hz.1 (Ne.symm h0),hz.2.trans_lt hsδ⟩)
  let gJ (z : J) : range (path d) := ⟨g z.val,hRange z.property⟩
  let f (z : J) : ℝ := (H.symm (gJ z)).val
  have hf : Continuous f := continuous_subtype_val.comp
    (H.symm.continuous.comp ((continuousOn_iff_continuous_domRestrict.mp
      (hC.mono (Icc_subset_Icc le_rfl hsδ.le))).subtype_mk _))
  let z₀ : J := ⟨0,le_rfl,hs.le⟩
  let z₁ : J := ⟨s,hs.le,le_rfl⟩
  have hF0 : H.symm (gJ z₀) = 0 := by
    apply H.injective
    rw [H.apply_symm_apply]
    exact Subtype.ext (hStart.trans (data.directedPath_start d).symm)
  have hF1 : H.symm (gJ z₁) ≠ 0 := by
    intro hEq
    have hg : g s = periodicEdgeEndpoint γ p d := by
      have h := congrArg (fun z : I ↦ (H z).val) hEq
      rw [H.apply_symm_apply] at h
      exact h.trans (data.directedPath_start d)
    exact disjoint_left.mp (data.openEdge_disjoint_vertices d.1)
      (hMap ⟨hs,hsδ⟩) (hg.symm ▸ mem_range_self d)
  let η := f z₁
  have hη : 0 < η := lt_of_le_of_ne (H.symm (gJ z₁)).property.1
    (fun h ↦ hF1 (Subtype.ext h.symm))
  let _ : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hFC : OrdConnected (range f) := (isPreconnected_range hf).ordConnected
  have h0In : 0 ∈ range f := ⟨z₀,congrArg Subtype.val hF0⟩
  refine ⟨η,hη,(H.symm (gJ z₁)).property.2,?_⟩
  intro t ht
  obtain ⟨z,hz⟩ := hFC.out h0In (mem_range_self z₁) (Ioo_subset_Icc_self ht)
  have hPos : 0 < z.val := by
    by_contra hNot
    have hz0 : z = z₀ := Subtype.ext (z.property.1.antisymm' (le_of_not_gt hNot))
    rw [hz0,show f z₀ = 0 from congrArg Subtype.val hF0] at hz
    exact ht.1.ne' hz.symm
  have hEq : H.symm (gJ z) = t := Subtype.ext hz
  refine ⟨z.val,⟨hPos,z.property.2.trans_lt hsδ⟩,?_⟩
  have h := congrArg (fun t : I ↦ (H t).val) hEq
  rwa [H.apply_symm_apply] at h

section FiniteFamily

variable [T2Space M] [Finite ι]
  {R : Type*} [Finite R] {x : M} {g : R → ℝ → M} {δ : ℝ}

/-- A finite family of disjoint material rays filling the punctured
graph near the center enumerates the actual endpoint labels. It
identifies both the edge and which endpoint, with no circular ordering
or global patch-gluing input. -/
public theorem exists_materialRay_endpointEquiv
  (hδ : 0 < δ) (hC : ∀ r, ContinuousOn (g r) (Icc 0 δ))
  (hStart : ∀ r, g r 0 = x) (hx : x ∈ V)
  (hGraph : ∀ r, MapsTo (g r) (Ioo 0 δ) G)
  (hNonzero : ∀ r t, t ∈ Ioc 0 δ → g r t ≠ x)
  (hDisjoint : Pairwise fun r s ↦ Disjoint (g r '' Ioo 0 δ) (g s '' Ioo 0 δ))
    (hLocal : ∀ᶠ z in nhds x, z ∈ G → z ≠ x → z ∈ ⋃ r, g r '' Ioo 0 δ) :
    ∃ e : R ≃ {d : Edge × Bool // periodicEdgeEndpoint γ p d = x},
      ∀ r, ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
        MapsTo (g r) (Ioo 0 ε) (periodicGraphOpenEdge γ p (e r).val.1) := by
  classical
  have hSelect (r : R) : ∃ d : {d : Edge × Bool // periodicEdgeEndpoint γ p d = x},
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ MapsTo (g r) (Ioo 0 ε) (periodicGraphOpenEdge γ p d.val.1) := by
    obtain ⟨d,⟨hd,hTail⟩,_⟩ := data.existsUnique_endpoint_on_material_ray hδ (hC r)
      ((hStart r).symm ▸ hx) (hGraph r)
      (fun t ht ↦ (hStart r).symm ▸ hNonzero r t (Ioo_subset_Ioc_self ht))
    exact ⟨⟨d,hd.trans (hStart r)⟩,hTail⟩
  choose e ε hε hεδ hMap using hSelect
  have hInj : Injective e := by
    intro r s he
    by_contra hNe
    have hTail (r : R) :
        ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ t : I, t.val ∈ Ioo 0 η →
          path (e r).val t ∈ g r '' Ioo 0 δ := by
      obtain ⟨η,hη,hη1,hT⟩ := data.exists_directedTail_subset_materialRay (e r).val
        (hε r) ((hC r).mono (Icc_subset_Icc le_rfl (hεδ r)))
        ((hStart r).trans (e r).property.symm) (hMap r)
      exact ⟨η,hη,hη1,fun t ht ↦ image_mono (Ioo_subset_Ioo_right (hεδ r)) (hT t ht)⟩
    obtain ⟨η,hη,hη1,hR⟩ := hTail r
    obtain ⟨θ,hθ,_,hS⟩ := hTail s
    have hMin : 0 < min η θ := lt_min hη hθ
    let t : I := ⟨min η θ / 2,(half_pos hMin).le,
      (half_lt_self hMin).le.trans ((min_le_left _ _).trans hη1)⟩
    exact disjoint_left.mp (hDisjoint hNe)
      (hR t ⟨half_pos hMin,(half_lt_self hMin).trans_le (min_le_left _ _)⟩)
      (he.symm ▸ hS t ⟨half_pos hMin,(half_lt_self hMin).trans_le (min_le_right _ _)⟩)
  have hSurj : Surjective e := by
    intro d
    let K := ⋃ r, g r '' Icc (ε r) δ
    have hKC : IsClosed K := isClosed_iUnion_of_finite fun r ↦
      (isCompact_Icc.image_of_continuousOn ((hC r).mono (Icc_subset_Icc (hε r).le le_rfl))).isClosed
    have hxK : x ∉ K := by
      intro h
      obtain ⟨r,t,ht,rfl⟩ := mem_iUnion.mp h
      exact hNonzero r t ⟨(hε r).trans_le ht.1,ht.2⟩ rfl
    let P := path d.val
    have hPN : Tendsto P (nhds (0 : I)) (nhds x) :=
      (data.directedPath_start d.val |>.trans d.property) ▸ (data.directedPath_embedding d.val).continuous.tendsto 0
    have hNear : ∀ᶠ t in nhds (0 : I), (P t ∈ G → P t ≠ x →
        P t ∈ ⋃ r, g r '' Ioo 0 δ) ∧ P t ∉ K :=
      (hPN.eventually hLocal).and (hPN.eventually (hKC.isOpen_compl.mem_nhds hxK))
    have hDense : Dense {t : I | (t : ℝ) ∈ Ioo 0 1} := by
      intro t
      have hIm : (Subtype.val : I → ℝ) '' {t : I | (t : ℝ) ∈ Ioo 0 1} = Ioo 0 1 := by
        ext z
        exact ⟨fun ⟨u,hu,he⟩ ↦ he ▸ hu,
          fun hz ↦ ⟨⟨z,Ioo_subset_Icc_self hz⟩,hz,rfl⟩⟩
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,hIm,closure_Ioo zero_ne_one]
      exact t.property
    obtain ⟨t,⟨hN,hK⟩,ht⟩ := mem_closure_iff_nhds.mp (hDense (0 : I)) _ hNear
    have hE : P t ∈ periodicGraphOpenEdge γ p d.val.1 := by
      rw [← data.interior]
      rcases d with ⟨⟨d,b⟩,hd⟩
      cases b
      · exact mem_image_of_mem _ ht
      · exact mem_image_of_mem _ ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    obtain ⟨r,s,hs,he⟩ := mem_iUnion.mp (hN
      (mem_iUnion.mpr ⟨d.val.1,image_mono Ioo_subset_Icc_self hE⟩)
      (fun he ↦ disjoint_left.mp (data.openEdge_disjoint_vertices d.val.1) hE (he.symm ▸ hx)))
    have hsε : s < ε r := by
      by_contra! hle
      exact hK (mem_iUnion.mpr ⟨r,s,⟨hle,hs.2.le⟩,he⟩)
    have hOpen : P t ∈ periodicGraphOpenEdge γ p (e r).val.1 := he ▸ hMap r ⟨hs.1,hsε⟩
    have hOwner : (e r).val.1 = d.val.1 := by
      by_contra hNe
      exact disjoint_left.mp (data.avoids_other _ _ hNe) hOpen (image_mono Ioo_subset_Icc_self hE)
    have hD : x ∈ periodicGraphClosedEdge γ p d.val.1 := by
      rw [← data.directedPath_range d.val]
      exact ⟨0,(data.directedPath_start d.val).trans d.property⟩
    obtain ⟨b,hb,hUnique⟩ := data.existsUnique_edgeEndpoint_of_mem_closedEdge_vertex d.val.1 hD hx
    have hFirst : periodicEdgeEndpoint γ p (d.val.1,(e r).val.2) = x := by
      rw [← hOwner]
      exact (e r).property
    refine ⟨r,Subtype.ext (Prod.ext hOwner ?_)⟩
    exact (hUnique _ hFirst).trans (hUnique _ d.property).symm
  exact ⟨Equiv.ofBijective e ⟨hInj,hSurj⟩,fun r ↦ ⟨ε r,hε r,hεδ r,hMap r⟩⟩

end FiniteFamily

end LeanGeometry.Ilmanen1995.MaterialIntervalSubdivision

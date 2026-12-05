module

public import LeanGeometry.Ilmanen1995.MaterialSlitBoundaryFibers

/-! # Edge-end labels of one-sided material germs in the common graph -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology

local notation "I" => unitInterval

namespace MaterialIntervalSubdivision

variable {ι M : Type*} [TopologicalSpace M] [T2Space M]
  {γ : ι → ℝ → M} {marks : Set M} {n : ι → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision γ marks n p)

local notation "Edge" => (Σ i : ι, Fin (n i))
local notation "G" => (⋃ d : Edge, periodicGraphClosedEdge γ p d)
local notation "V" => periodicGraphVertices γ p

include data

private theorem isClosed_commonEdge (d : Edge) : IsClosed (periodicGraphClosedEdge γ p d) := by
  have h : range (fun t : I ↦ periodicGraphEdgePath γ p d t.val) =
      periodicGraphEdgePath γ p d '' I := by
    ext x
    exact ⟨fun ⟨t,ht⟩ ↦ ⟨t.val,t.property,ht⟩,fun ⟨t,ht,he⟩ ↦ ⟨⟨t,ht⟩,he⟩⟩
  rw [← data.carrier d,← h]
  exact (isCompact_range (data.embed d).continuous).isClosed

/-- A connected set in the vertex-deleted actual graph lies on a unique
open edge. Closed carriers from the common subdivision provide the
separation, even when several original arcs have a common marked point. -/
public theorem existsUnique_openEdge_containing_of_isConnected [Finite ι]
    {K : Set M} (hK : IsConnected K) (hSub : K ⊆ G \ V) :
    ∃! d : Edge, K ⊆ periodicGraphOpenEdge γ p d := by
  obtain ⟨x,hx⟩ := hK.nonempty
  obtain ⟨d,hd,_⟩ := data.existsUnique_openEdge_of_mem_graph_not_vertex (hSub hx).1 (hSub hx).2
  let C := periodicGraphClosedEdge γ p d
  let R := ⋃ e : {e : Edge // e ≠ d}, periodicGraphClosedEdge γ p e.val
  have hR : IsClosed R := isClosed_iUnion_of_finite fun e ↦ data.isClosed_commonEdge e.val
  have hCover : K ⊆ C ∪ R := by
    intro z hz
    obtain ⟨e,he⟩ := mem_iUnion.mp (hSub hz).1
    by_cases heq : e = d
    · exact Or.inl (show z ∈ periodicGraphClosedEdge γ p d from heq ▸ he)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨e,heq⟩,he⟩)
  have hMeet : ¬ (K ∩ (C ∩ R)).Nonempty := by
    rintro ⟨z,hz,hC,hR⟩
    obtain ⟨e,he⟩ := mem_iUnion.mp hR
    have hBoth : z ∈ periodicGraphClosedEdge γ p d ∩ periodicGraphClosedEdge γ p e.val :=
      ⟨hC,he⟩
    rw [data.meet d e.val e.property.symm] at hBoth
    apply (hSub hz).2
    rcases (show z = periodicEdgeEndpoint γ p (d,false) ∨
      z = periodicEdgeEndpoint γ p (d,true) from hBoth.1) with h | h
    · exact ⟨(d,false),h.symm⟩
    · exact ⟨(d,true),h.symm⟩
  have hKC : K ⊆ C := by
    intro z hz
    by_contra hNot
    exact hMeet (isPreconnected_closed_iff.mp hK.isPreconnected C R (data.isClosed_commonEdge d)
      hR hCover ⟨x,hx,image_mono Ioo_subset_Icc_self hd⟩
      ⟨z,hz,(hCover hz).resolve_left hNot⟩)
  have hKO : K ⊆ periodicGraphOpenEdge γ p d := by
    intro z hz
    obtain ⟨e,he,_⟩ := data.existsUnique_openEdge_of_mem_graph_not_vertex (hSub hz).1 (hSub hz).2
    have hEq : e = d := by
      by_contra hNe
      exact disjoint_left.mp (data.avoids_other e d hNe) he (hKC hz)
    exact hEq ▸ he
  refine ⟨d,hKO,fun e hE ↦ ?_⟩
  by_contra hNe
  exact disjoint_left.mp (data.avoids_other e d hNe) (hE hx)
    (image_mono Ioo_subset_Icc_self hd)

omit [T2Space M] in
/-- At a vertex of the common material graph, a closed incident edge
has exactly one endpoint copy there. -/
public theorem existsUnique_edgeEndpoint_of_mem_closedEdge_vertex (d : Edge)
    {x : M} (hClosed : x ∈ periodicGraphClosedEdge γ p d) (hx : x ∈ V) :
    ∃! b : Bool, periodicEdgeEndpoint γ p (d,b) = x := by
  have hNe : periodicEdgeEndpoint γ p (d,false) ≠ periodicEdgeEndpoint γ p (d,true) := by
    intro h
    have he : (0 : I) = 1 := (data.embed d).injective
      ((data.ends d).1.trans (h.trans ((data.ends d).2).symm))
    exact zero_ne_one (congrArg Subtype.val he)
  have hExists : ∃ b : Bool, periodicEdgeEndpoint γ p (d,b) = x := by
    rw [← data.carrier d] at hClosed
    obtain ⟨t,ht,rfl⟩ := hClosed
    by_cases h₀ : t = 0
    · subst t
      exact ⟨false,(data.ends d).1.symm⟩
    by_cases h₁ : t = 1
    · subst t
      exact ⟨true,(data.ends d).2.symm⟩
    have hOpen : periodicGraphEdgePath γ p d t ∈ periodicGraphOpenEdge γ p d :=
      data.interior d ▸ mem_image_of_mem _
        ⟨lt_of_le_of_ne ht.1 (Ne.symm h₀),lt_of_le_of_ne ht.2 h₁⟩
    exact (disjoint_left.mp (data.openEdge_disjoint_vertices d) hOpen hx).elim
  obtain ⟨b,hb⟩ := hExists
  refine ⟨b,hb,fun c hc ↦ ?_⟩
  cases b <;> cases c <;> first | rfl | exact (hNe (hb.trans hc.symm)).elim |
    exact (hNe (hc.trans hb.symm)).elim

/-- A genuine one-sided material ray through a vertex picks exactly one
actual graph endpoint label. Its entire sufficiently short punctured
interval belongs to that refined open edge. Other graph vertices may
occur on the original ray away from its central point. -/
public theorem existsUnique_endpoint_on_material_ray [Finite ι]
    {g : ℝ → M} {δ : ℝ} (hδ : 0 < δ) (hC : ContinuousOn g (Icc 0 δ))
    (hCenter : g 0 ∈ V) (hGraph : MapsTo g (Ioo 0 δ) G)
    (hNoCenter : ∀ t ∈ Ioo 0 δ, g t ≠ g 0) :
    ∃! e : Edge × Bool, periodicEdgeEndpoint γ p e = g 0 ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ MapsTo g (Ioo 0 ε) (periodicGraphOpenEdge γ p e.1) := by
  let O := (V \ {g 0})ᶜ
  have hFinite : (V \ {g 0}).Finite := (finite_range (periodicEdgeEndpoint γ p)).sdiff
  have hONhds : O ∈ nhds (g 0) := hFinite.isClosed.isOpen_compl.mem_nhds
    (fun h ↦ h.2 rfl)
  have hNear := (hC 0 ⟨le_rfl,hδ.le⟩).preimage_mem_nhdsWithin hONhds
  obtain ⟨W,hW,hWO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hNear
  obtain ⟨ρ,hρ,hWρ⟩ := Metric.mem_nhds_iff.mp hW
  let ε := min ρ δ
  have hε : 0 < ε := lt_min hρ hδ
  have hεδ : ε ≤ δ := min_le_right _ _
  have hSub : g '' Ioo 0 ε ⊆ G \ V := by
    rintro _ ⟨t,ht,rfl⟩
    have htδ : t ∈ Ioo 0 δ := ⟨ht.1,ht.2.trans_le hεδ⟩
    have htρ : t ∈ Metric.ball (0 : ℝ) ρ := by
      rw [Metric.mem_ball,Real.dist_0_eq_abs,abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_left _ _)
    refine ⟨hGraph htδ,fun h ↦ ?_⟩
    exact (hWO ⟨hWρ htρ, Ioo_subset_Icc_self htδ⟩) ⟨h,hNoCenter t htδ⟩
  have hOpen : ContinuousOn g (Ioo 0 ε) :=
    hC.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hεδ))
  obtain ⟨d,hd,_⟩ := data.existsUnique_openEdge_containing_of_isConnected
    ((isConnected_Ioo hε).image g hOpen) hSub
  have hCenterClosed : g 0 ∈ periodicGraphClosedEdge γ p d := by
    have hcl : closure (Ioo (0 : ℝ) ε) = Icc 0 ε := closure_Ioo hε.ne
    have hIm := image_closure_of_isCompact (hcl.symm ▸ isCompact_Icc)
      (hC.mono (hcl.symm ▸ Icc_subset_Icc le_rfl hεδ))
    have hMem : g 0 ∈ g '' closure (Ioo 0 ε) := mem_image_of_mem _ (hcl.symm ▸ ⟨le_rfl,hε.le⟩)
    exact closure_minimal (hd.trans (image_mono Ioo_subset_Icc_self))
      (data.isClosed_commonEdge d) (hIm ▸ hMem)
  obtain ⟨b,hb,hUnique⟩ := data.existsUnique_edgeEndpoint_of_mem_closedEdge_vertex d hCenterClosed hCenter
  refine ⟨(d,b),⟨hb,ε,hε,hεδ,fun _ ht ↦ hd (mem_image_of_mem _ ht)⟩,?_⟩
  rintro ⟨e,c⟩ ⟨hc,ε',hε',_,hMap⟩
  let t := min ε ε' / 2
  have hmin : 0 < min ε ε' := lt_min hε hε'
  have htd : t ∈ Ioo 0 ε := ⟨half_pos hmin,(half_lt_self hmin).trans_le (min_le_left _ _)⟩
  have hte : t ∈ Ioo 0 ε' := ⟨half_pos hmin,(half_lt_self hmin).trans_le (min_le_right _ _)⟩
  have hEq : e = d := by
    by_contra hNe
    exact disjoint_left.mp (data.avoids_other e d hNe) (hMap hte)
      (image_mono Ioo_subset_Icc_self (hd (mem_image_of_mem _ htd)))
  subst e
  exact Prod.ext rfl (hUnique c hc)

end MaterialIntervalSubdivision

end LeanGeometry.Ilmanen1995

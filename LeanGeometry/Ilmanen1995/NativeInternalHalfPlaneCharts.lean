module

public import LeanGeometry.Ilmanen1995.RadialBankHalfPlaneChart
public import LeanGeometry.Ilmanen1995.MaterialOldSlitRefinedPortGeometry

/-! # Inward charts at all actual internal slit visits -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Function Metric Set Topology

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U)

local notation "I" => Icc (0 : ℝ) 1
local notation "Γ" => Sum.elim α F.path
local notation "E" => Σ i, Fin (n i)
local notation "K" => Σ j : Fin (F.cuts f).length, Fin (n (Sum.inr (Sigma.mk f j)))
local notation "lift" => fun d : K ↦ (Sigma.mk (Sum.inr (Sigma.mk f (Sigma.fst d))) (Sigma.snd d) : E)
local notation "D(" x ")" => {a : K × Bool // periodicEdgeEndpoint Γ p (lift (Prod.fst a),Prod.snd a) = x}

omit [T2Space M] in
/-- An internal point of the slit union is interior to one of the
original slits. The first slit containing the point cannot end there,
since a slit endpoint inside the original region must land on an earlier slit. -/
public theorem exists_mem_open_path_of_mem_internal_closed_path
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hCut : ∃ j : Fin (F.cuts f).length, x ∈ F.path ⟨f,j⟩ '' I) :
    ∃ j : Fin (F.cuts f).length, x ∈ F.path ⟨f,j⟩ '' Ioo (0 : ℝ) 1 := by
  classical
  let P (l : ℕ) := ∃ j : Fin (F.cuts f).length, j.val = l ∧ x ∈ F.path ⟨f,j⟩ '' I
  have hP : ∃ l, P l := by
    obtain ⟨j,hj⟩ := hCut
    exact ⟨j.val,j,rfl,hj⟩
  obtain ⟨j,hj,⟨t,ht,he⟩⟩ := Nat.find_spec hP
  have hNoEnd (b : Bool) : ¬ F.path ⟨f,j⟩ (if b then 1 else 0) = x := by
    intro hb
    rcases F.endpoint_on_frontier_or_earlier_path hU ⟨f,j⟩ b with hFront | ⟨k,hk,hOld⟩
    · exact (hU.frontier_eq ▸ hFront).2 (hb.symm ▸ hx)
    · have hLe := Nat.find_min' hP (show P k.val from ⟨k,rfl,hb ▸ hOld⟩)
      exact (not_lt_of_ge hLe) (hj ▸ hk)
  have ht₀ : t ≠ 0 := by
    intro h
    exact hNoEnd false (by simpa [h] using he)
  have ht₁ : t ≠ 1 := by
    intro h
    exact hNoEnd true (by simpa [h] using he)
  exact ⟨j,t,⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),lt_of_le_of_ne ht.2 ht₁⟩,he⟩

include data in
/-- The native common subdivision has two distinct outgoing directions
at every internal point of the actual slit union. Consequently the
native radial bank basis at such a point has no full-turn bank. -/
public theorem exists_radial_bank_basis_two_le_of_mem_internal_mark
    [Finite ι] [Finite (ConnectedComponents ↥U)]
    (hU : IsOpen U) (hOutside : ∀ j, Disjoint (α j '' I) U)
    {x : M} (hx : x ∈ connectedComponentIn U (F.representative f).val) (hMark : x ∈ V)
    (hCut : ∃ j : Fin (F.cuts f).length, x ∈ F.path ⟨f,j⟩ '' I) :
    ∃ m : ℕ, 2 ≤ m ∧ Nonempty (MaterialSlitRadialBankBasis (F.finalFace f) x m) := by
  obtain ⟨j,t,ht,he⟩ := F.exists_mem_open_path_of_mem_internal_closed_path f hU
    (connectedComponentIn_subset U _ hx) hCut
  obtain ⟨l,r,_,hl,hr⟩ := F.exists_refinedSlit_adjacent_children_at_interior_mark α data f j ht
    (he.symm ▸ hMark)
  let d₁ : D(x) := ⟨(⟨j,l⟩,true),hl.trans he⟩
  let d₂ : D(x) := ⟨(⟨j,r⟩,false),hr.trans he⟩
  have hNe : d₁ ≠ d₂ := by
    intro h
    have hFlags : true = false := congrArg (fun d : D(x) ↦ d.val.2) h
    cases hFlags
  obtain ⟨e,m,hm,order,nodes,base,R,hR,hMon,hFirst,hLast,_,hZero,hSource,hFace,_,_,_,_,hCover,_,_,_,_,_,_⟩ :=
    F.exists_commonSlitGraph_final_sector_patches α data f hU hOutside x hx hMark d₁
  have hm₂ : 2 ≤ m := by
    have hNE : order.symm d₁ ≠ order.symm d₂ := fun h ↦ hNe (order.symm.injective h)
    have hVal : (order.symm d₁).val ≠ (order.symm d₂).val := fun h ↦ hNE (Fin.ext h)
    have h₁ := (order.symm d₁).isLt
    have h₂ := (order.symm d₂).isLt
    omega
  have hWFace : e '' ball (0 : ℂ) R ⊆ connectedComponentIn U (F.representative f).val :=
    (image_mono ball_subset_closedBall).trans hFace
  have hFinal : (e '' ball (0 : ℂ) R) ∩ F.finalFace f = F.finalRegion ∩ (e '' ball (0 : ℂ) R) := by
    rw [F.finalFace_eq_inter_finalRegion,← inter_assoc,inter_eq_left.mpr hWFace,inter_comm]
  exact ⟨m,hm₂,⟨e,R,hR,hSource,hZero,hm,base,nodes,hMon,hFirst,hLast,hCover.symm.trans hFinal.symm⟩⟩

include data in
/-- Each actual final cut-open visit above an internal slit mark has
a centered inward half-plane chart. The boundary line reads out the
physical material frontier in this chart. -/
public theorem exists_halfPlane_cutOpen_chart_of_mem_internal_mark
    [LocallyConnectedSpace M] [Finite ι] [Finite (ConnectedComponents ↥U)]
    (hU : IsOpen U) (hOutside : ∀ j, Disjoint (α j '' I) U)
    {x : M} (hx : x ∈ connectedComponentIn U (F.representative f).val) (hMark : x ∈ V)
    (hCut : ∃ j : Fin (F.cuts f).length, x ∈ F.path ⟨f,j⟩ '' I)
    (hLocal : ∀ z : ↥(closure (F.finalFace f)), ∃ J : Type, Finite J ∧
      Nonempty (MaterialCenteredBankFamily (F.finalFace f) z.val J))
    (q : MaterialCutOpen (F.finalFace f)) (hq : q.project.val = x) :
    ∃ e : OpenPartialHomeomorph (ℝ × ↥(Ici (0 : ℝ))) (MaterialCutOpen (F.finalFace f)),
      boundaryHalfPlaneOrigin ∈ e.source ∧ e boundaryHalfPlaneOrigin = q ∧
      ∀ z ∈ e.source, e z ∈ MaterialCutOpen.boundary (F.finalFace f) ↔ z.2.val = 0 := by
  obtain ⟨m,hm,⟨B⟩⟩ := F.exists_radial_bank_basis_two_le_of_mem_internal_mark α data f
    hU hOutside hx hMark hCut
  have hFace : IsOpen (F.finalFace f) := by
    rw [F.finalFace_eq_inter_finalRegion]
    exact (hU.connectedComponentIn).inter (F.isOpen_finalRegion hU)
  have hWin : q.project.val ∈ (B.localBanks B.radius_pos le_rfl).window :=
    hq.symm ▸ (B.localBanks B.radius_pos le_rfl).mem_window
  obtain ⟨i,hi,_⟩ := q.side.existsUnique_isOn_bank (B.localBanks B.radius_pos le_rfl) hWin
  exact B.exists_halfPlane_cutOpen_chart hFace i (B.width_lt_one_of_two_le hm i) hLocal q hq hi

section InternalVisits

variable [LocallyConnectedSpace M] [Finite (ConnectedComponents ↥U)]

/-- Each actual final boundary visit over the interior of its original
face has a centered half-plane chart. A native finite subdivision is
chosen at the given point, so no preselected marking is required. -/
public theorem exists_halfPlane_cutOpen_chart_of_internal_boundary
    (hU : IsOpen U)
    (hLocal : ∀ z : ↥(closure (F.finalFace f)), ∃ J : Type, Finite J ∧
      Nonempty (MaterialCenteredBankFamily (F.finalFace f) z.val J))
    (q : MaterialCutOpen (F.finalFace f)) (hq : q ∈ MaterialCutOpen.boundary (F.finalFace f))
    (hx : q.project.val ∈ connectedComponentIn U (F.representative f).val) :
    ∃ e : OpenPartialHomeomorph (ℝ × ↥(Ici (0 : ℝ))) (MaterialCutOpen (F.finalFace f)),
      boundaryHalfPlaneOrigin ∈ e.source ∧ e boundaryHalfPlaneOrigin = q ∧
      ∀ z ∈ e.source, e z ∈ MaterialCutOpen.boundary (F.finalFace f) ↔ z.2.val = 0 := by
  let x := q.project.val
  let C := connectedComponentIn U (F.representative f).val
  let W := insert x F.endpoints
  let β : Empty → ℝ → M := Empty.elim
  let Γ' := Sum.elim β F.path
  have hC : IsOpen C := hU.connectedComponentIn
  have hCut : ∃ j : Fin (F.cuts f).length, x ∈ F.path ⟨f,j⟩ '' I := by
    change x ∈ frontier (F.finalFace f) at hq
    rw [F.frontier_finalFace f hC] at hq
    exact mem_iUnion.mp (hq.resolve_left fun h ↦ (hC.frontier_eq ▸ h).2 hx)
  obtain ⟨m,s,data'⟩ := exists_common_materialIntervalSubdivision Γ' W
    (F.finite_endpoints.insert x)
    (by
      rintro (d|d)
      · exact d.elim
      · exact continuousOn_iff_continuous_domRestrict.mpr (F.embedding d.1 d.2).continuous)
    (by
      rintro (d|d)
      · exact d.elim
      · intro t ht u hu htu
        exact congrArg Subtype.val ((F.embedding d.1 d.2).injective
          (a₁ := ⟨t,ht⟩) (a₂ := ⟨u,hu⟩) htu))
    (by
      rintro (d|d) (c|c) hne
      · exact d.elim
      · exact d.elim
      · exact c.elim
      · exact (F.inter_closed_paths_subset_endpoints (fun h ↦ hne (congrArg Sum.inr h))).trans
          (subset_insert _ _))
  exact F.exists_halfPlane_cutOpen_chart_of_mem_internal_mark β data' f hU
    (fun j ↦ j.elim) hx (mem_insert _ _) hCut hLocal q rfl

end InternalVisits

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

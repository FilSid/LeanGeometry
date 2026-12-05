module

public import LeanGeometry.Ilmanen1995.MaterialSlitBankBasis
public import LeanGeometry.Ilmanen1995.MaterialFinalFaces

/-! # Radial bank bases at actual internal material slit points -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Function Metric Set Topology

local notation "I" => Icc (0 : ℝ) 1

variable {M : Type*} [TopologicalSpace M] [T2Space M] {U : Set M}
  [Finite (ConnectedComponents ↥U)] (F : MaterialFaceSlitFamily U)

/-- At any point of a physical internal slit, refine the common marked
graph at that point and retain its entire radial chart. Its genuine
sector labels then describe every smaller centered window. -/
public theorem exists_radial_bank_basis_of_mem_internal_slit (hU : IsOpen U)
    (f : ConnectedComponents ↥U) {x : M}
    (hx : x ∈ connectedComponentIn U (F.representative f).val)
    (k : Fin (F.cuts f).length) (hCut : x ∈ F.path ⟨f,k⟩ '' I) :
    ∃ m : ℕ, Nonempty (MaterialSlitRadialBankBasis (F.finalFace f) x m) := by
  let C := connectedComponentIn U (F.representative f).val
  let V := insert x F.endpoints
  let α : Empty → ℝ → M := Empty.elim
  let Γ := Sum.elim α F.path
  have hV : V.Finite := F.finite_endpoints.insert x
  have hxV : x ∈ V := mem_insert _ _
  obtain ⟨n,p,data⟩ := exists_common_materialIntervalSubdivision Γ V hV
    (by rintro (d|d); exacts [d.elim,continuousOn_iff_continuous_domRestrict.mpr (F.embedding d.1 d.2).continuous])
    (by
      rintro (d|d)
      · exact d.elim
      · intro s hs t ht hst
        exact congrArg Subtype.val ((F.embedding d.1 d.2).injective
          (a₁ := ⟨s,hs⟩) (a₂ := ⟨t,ht⟩) hst))
    (by
      rintro (d|d) (c|c) hne
      · exact d.elim
      · exact d.elim
      · exact c.elim
      · exact (F.inter_closed_paths_subset_endpoints (fun h ↦ hne (congrArg Sum.inr h))).trans
          (subset_insert _ _))
  let a : Empty ⊕ F.Cut := Sum.inr ⟨f,k⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (data.cover a ▸ (show x ∈ Γ a '' I from hCut))
  obtain ⟨t,ht,htX⟩ := hj
  have hEnd : ∃ s : Bool, periodicEdgeEndpoint Γ p (⟨a,j⟩,s) = x := by
    by_cases hL : t = p a j.castSucc
    · refine ⟨false,?_⟩
      change Γ a (p a j.castSucc) = x
      rwa [← hL]
    by_cases hR : t = p a j.succ
    · refine ⟨true,?_⟩
      change Γ a (p a j.succ) = x
      rwa [← hR]
    exact (disjoint_left.mp (data.avoids_marks ⟨a,j⟩)
      ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm hL),lt_of_le_of_ne ht.2 hR⟩,htX⟩ hxV).elim
  obtain ⟨s,hs⟩ := hEnd
  obtain ⟨e,m,hm,order,nodes,base,r,hr,hMon,hStart,hLast,_,hZero,hS,hC,_,_,_,_,hCover,_,_,_,_,_,_⟩ :=
    exists_commonSlitGraph_final_sector_patches F α data f hU (fun i ↦ i.elim) x hx hxV ⟨(⟨k,j⟩,s),hs⟩

  let W := e '' ball (0 : ℂ) r
  have hWC : W ⊆ C := (image_mono ball_subset_closedBall).trans hC
  have hw : W ∩ F.finalFace f = F.finalRegion ∩ W := by
    rw [F.finalFace_eq_inter_finalRegion, ← inter_assoc, inter_eq_left.mpr hWC, inter_comm]
  exact ⟨m, ⟨e,r,hr,hS,hZero,hm,base,nodes,hMon,hStart,hLast,hCover.symm.trans hw.symm⟩⟩

/-- An arbitrarily prescribed open material neighborhood contains the
full closed chart window for a finite bank partition of the actual
final face. The bank label and the same center persist at all smaller
positive radii of that chart. -/
public theorem exists_local_finalFace_banks_inside_of_mem_internal_slit (hU : IsOpen U)
    (f : ConnectedComponents ↥U) {x : M}
    (hx : x ∈ connectedComponentIn U (F.representative f).val)
    (k : Fin (F.cuts f).length) (hCut : x ∈ F.path ⟨f,k⟩ '' I)
    (W : Set M) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (m : ℕ) (_ : 0 < m) (L : MaterialFaceLocalBanks (F.finalFace f) x (Fin m)),
      closure L.window ⊆ W ∧ ∀ i, x ∈ closure (L.bank i) := by
  obtain ⟨m,⟨B⟩⟩ := F.exists_radial_bank_basis_of_mem_internal_slit hU f hx k hCut
  obtain ⟨s,hs,hsR,hW⟩ := B.exists_closed_window_subset W hW hxW
  have hSource := (closedBall_subset_closedBall hsR).trans B.source
  refine ⟨m,B.nonzero,B.localBanks hs hsR,?_ ,B.mem_closure_bank hs hsR⟩
  change closure (B.chart '' ball (0 : ℂ) s) ⊆ W
  have hClosed : IsClosed (B.chart '' closedBall (0 : ℂ) s) :=
    ((isCompact_closedBall (0 : ℂ) s).image_of_continuousOn
      (B.chart.continuousOn.mono hSource)).isClosed
  exact (closure_minimal (image_mono ball_subset_closedBall) hClosed).trans hW

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

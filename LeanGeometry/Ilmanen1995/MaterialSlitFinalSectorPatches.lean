module

public import LeanGeometry.Ilmanen1995.MaterialSlitSectorPatches
public import LeanGeometry.Ilmanen1995.MaterialSlitFinalSectorPatchesPolar

/-! # Final cut faces and actual closed sector patches at an internal slit vertex -/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set Topology
open scoped Topology

local notation "I" => Icc (0 : ℝ) 1

/-- A compact material chart carries the open radial sector to a set
whose full material closure is the image of the closed sector. -/
public theorem closure_image_slitOpenRadialSector {M : Type*} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph ℂ M) (base : Circle) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (hSource : closedBall (0 : ℂ) r ⊆ e.source) :
    closure (e '' slitOpenRadialSector base r a b) = e '' slitClosedRadialSector base r a b := by
  have hCl := closure_slitOpenRadialSector base hr hab
  have hS := (slitClosedRadialSector_subset_closedBall base r a b).trans hSource
  have hC : ContinuousOn e (slitClosedRadialSector base r a b) := e.continuousOn.mono hS
  have hClosed : IsClosed (e '' slitClosedRadialSector base r a b) :=
    ((isCompact_slitClosedRadialSector base r a b).image_of_continuousOn hC).isClosed
  have hCC : ContinuousOn e (closure (slitOpenRadialSector base r a b)) := hCl.symm ▸ hC
  apply subset_antisymm
  · apply closure_minimal _ hClosed
    apply image_mono
    rw [← hCl]
    exact subset_closure
  · rw [← hCl]
    exact hCC.image_closure

namespace MaterialFaceSlitFamily

section

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U)

local notation "Γ" => Sum.elim α F.path
local notation "E" => Σ i, Fin (n i)
local notation "K" => Σ j : Fin (F.cuts f).length, Fin (n (Sum.inr (Sigma.mk f j)))
local notation "lift" => fun d : K ↦ (Sigma.mk (Sum.inr (Sigma.mk f (Sigma.fst d))) (Sigma.snd d) : E)
local notation "D(" x ")" => {a : K × Bool // periodicEdgeEndpoint Γ p (lift (Prod.fst a),Prod.snd a) = x}
local notation "Graph" => (⋃ d : E, periodicGraphClosedEdge Γ p d)
local notation "Slits" => (⋃ d : F.Cut, F.path d '' I)
local notation "OriginalFace" => connectedComponentIn U (Subtype.val (F.representative f))

omit [T2Space M] in
include data in
private theorem graph_mem_iff_slits_of_mem_original
    (hαOutside : ∀ i, Disjoint (α i '' I) U) {y : M} (hy : y ∈ U) :
    y ∈ Graph ↔ y ∈ Slits := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hj⟩ := mem_iUnion.mp h
    have hi : y ∈ Γ i '' I := (data.cover i).symm ▸ mem_iUnion.mpr ⟨j,hj⟩
    rcases i with i | i
    · exact (disjoint_left.mp (hαOutside i) hi hy).elim
    · exact mem_iUnion.mpr ⟨i,hi⟩
  · intro hy'
    obtain ⟨d,hd⟩ := mem_iUnion.mp hy'
    have hIm : y ∈ Γ (Sum.inr d) '' I := hd
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((data.cover (Sum.inr d)) ▸ hIm)
    exact mem_iUnion.mpr ⟨⟨Sum.inr d,j⟩,hj⟩

private theorem slitRays_subset_closed (base : Circle) (r : ℝ) (A : Set (AddCircle (1 : ℝ))) :
    slitRadialRays base r A ⊆ closedBall (0 : ℂ) r := by
  rintro _ ⟨⟨s,t⟩,⟨hs,_⟩,rfl⟩
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,Circle.norm_coe,mul_one]
  exact hs.2

include data in
set_option maxHeartbeats 1000000 in
/-- At an internal vertex of the actual common slit graph, a single
material neighborhood has exactly the physical final open sectors.
Each sector lies in a final connected face, its material closure is
the corresponding closed tagged bank, and different banks meet only
at the center or on common genuine endpoint rays. The tags preserve
all center copies before the specified physical projection. -/
public theorem exists_commonSlitGraph_final_sector_patches [Finite ι]
    [Finite (ConnectedComponents ↥U)] (hU : IsOpen U)
    (hαOutside : ∀ i, Disjoint (α i '' I) U) (x : M)
    (hx : x ∈ OriginalFace) (hxV : x ∈ V) (d₀ : D(x)) :
    ∃ (e : OpenPartialHomeomorph ℂ M) (m : ℕ) (hm : 0 < m) (order : Fin m ≃ D(x))
      (nodes : Fin (m+1) → ℝ) (base : Circle) (r : ℝ) (hr : 0 < r)
      (hMon : StrictMono nodes) (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1),
      let S := closedBall (0 : ℂ) r
      let A := slitNodalRayPhases nodes
      let O (i : Fin m) := e '' slitOpenRadialSector base r (nodes i.castSucc) (nodes i.succ)
      let P (i : Fin m) := e '' slitClosedRadialSector base r (nodes i.castSucc) (nodes i.succ)
      let final := U \ Slits
      (∀ z, e z = (F.chart f).symm ((F.chart f) x+z)) ∧
      e 0 = x ∧ S ⊆ e.source ∧ e '' S ⊆ OriginalFace ∧
      e '' ball (0 : ℂ) r ∈ 𝓝 x ∧ order ⟨0,hm⟩ = d₀ ∧
      Graph ∩ (e '' S) = e '' slitRadialRays base r A ∧
      (∀ i : Fin m, ∀ t ∈ Ioc 0 r,
        e (t • ((slitRayDirection base (nodes i.castSucc : AddCircle (1 : ℝ)) : Circle) : ℂ)) ∈
          periodicGraphOpenEdge Γ p (lift (order i).val.1)) ∧
      final ∩ (e '' ball (0 : ℂ) r) = ⋃ i : Fin m, O i ∧
      Pairwise (Disjoint on O) ∧
      (∀ i : Fin m, IsOpen (O i) ∧ IsConnected (O i) ∧ closure (O i) = P i ∧
        ∀ y ∈ O i, O i ⊆ connectedComponentIn final y) ∧
      (∀ i j : Fin m, i ≠ j →
        P i ∩ P j = {x} ∪ e '' slitRadialRays base r
          (slitSectorEndpointPhases nodes i ∩ slitSectorEndpointPhases nodes j)) ∧
      (∀ i : Fin m, IsClosedEmbedding
        (fun z : ↥(S ∩ slitClosedRadialSector base r (nodes i.castSucc) (nodes i.succ)) ↦ e z.val)) ∧
      (∃ H : Quotient (finiteRadialSlitGlueSetoid base hr.le nodes hMon.monotone hStart hEnd S) ≃ₜ ↥(e '' S),
        ∀ w : FiniteRadialSlitBanks base r nodes S, (H (Quotient.mk _ w)).val = e w.2.val) ∧
      (∃ centers : Fin m ≃ {w : FiniteRadialSlitBanks base r nodes S // e w.2.val = x},
        ∀ i, (centers i).val.1 = i) := by
  obtain ⟨e,m,hm,order,nodes,base,R,hR,hMon,hStart,hEnd,hEval,hZero,hSource,hFirst,hGraph,hRay,_,_,_⟩ :=
    exists_commonSlitGraph_compact_radial_patches F α data f hαOutside x hx hxV d₀
  let A := slitNodalRayPhases nodes
  have hGraph : Graph ∩ (e '' closedBall (0 : ℂ) R) = e '' slitRadialRays base R A := hGraph
  have hxU : x ∈ U := connectedComponentIn_subset U _ hx
  have hUe : U ∈ 𝓝 (e 0) := hZero.symm ▸ hU.mem_nhds hxU
  have hNhds : e ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    (e.continuousAt (hSource (mem_closedBall_self hR.le))).preimage_mem_nhds hUe
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hNhds
  let r := min (R/2) (ε/2)
  have hr : 0 < r := lt_min (half_pos hR) (half_pos hε)
  have hrR : r ≤ R := (min_le_left _ _).trans (half_le_self hR.le)
  let S := closedBall (0 : ℂ) r
  have hSR : S ⊆ closedBall (0 : ℂ) R := closedBall_subset_closedBall hrR
  have hS : S ⊆ e.source := hSR.trans hSource
  have hSU : e '' S ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    exact hBall (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hε)) hz)
  have hFace : e '' S ⊆ OriginalFace := by
    have hxI : x ∈ e '' S := ⟨0,mem_closedBall_self hr.le,hZero⟩
    have hConn := (convex_closedBall (0 : ℂ) r).isPreconnected.image e (e.continuousOn.mono hS)
    rw [connectedComponentIn_eq hx]
    exact hConn.subset_connectedComponentIn hxI hSU
  have hGraph' : Graph ∩ (e '' S) = e '' slitRadialRays base r A := by
    calc
      _ = (Graph ∩ (e '' closedBall (0 : ℂ) R)) ∩ (e '' S) := by
        apply subset_antisymm
        · exact fun _ hy ↦ ⟨⟨hy.1,image_mono hSR hy.2⟩,hy.2⟩
        · exact fun _ hy ↦ ⟨hy.1.1,hy.2⟩
      _ = (e '' slitRadialRays base R A) ∩ (e '' S) := by rw [hGraph]
      _ = e '' (slitRadialRays base R A ∩ S) :=
        (e.injOn.image_inter ((slitRays_subset_closed base R A).trans hSource) hS).symm
      _ = _ := by rw [slitRadialRays_inter_closedBall base hrR]
  let O (i : Fin m) := e '' slitOpenRadialSector base r (nodes i.castSucc) (nodes i.succ)
  let P (i : Fin m) := e '' slitClosedRadialSector base r (nodes i.castSucc) (nodes i.succ)
  let final := U \ Slits
  have hOpenCut : final ∩ (e '' ball (0 : ℂ) r) = e '' (ball (0 : ℂ) r \ slitRadialRays base r A) := by
    apply subset_antisymm
    · rintro y ⟨⟨hy,hySlit⟩,z,hz,rfl⟩
      refine ⟨z,⟨hz,?_⟩,rfl⟩
      intro hzR
      have hyG : e z ∈ Graph ∩ (e '' S) :=
        hGraph'.symm ▸ mem_image_of_mem _ hzR
      exact hySlit ((graph_mem_iff_slits_of_mem_original F α data hαOutside hy).mp hyG.1)
    · rintro _ ⟨z,⟨hz,hzR⟩,rfl⟩
      have hzS := ball_subset_closedBall hz
      have hyU := hSU (mem_image_of_mem _ hzS)
      refine ⟨⟨hyU,?_⟩,mem_image_of_mem _ hz⟩
      intro hySlit
      have hyG := (graph_mem_iff_slits_of_mem_original F α data hαOutside hyU).mpr hySlit
      have hIm : e z ∈ e '' slitRadialRays base r A :=
        hGraph' ▸ (show e z ∈ Graph ∩ (e '' S) from ⟨hyG,mem_image_of_mem _ hzS⟩)
      obtain ⟨w,hw,he⟩ := hIm
      have hwz := e.injOn (hS (slitRays_subset_closed base r A hw)) (hS hzS) he
      exact hzR (hwz ▸ hw)
  have hCover : final ∩ (e '' ball (0 : ℂ) r) = ⋃ i : Fin m, O i := by
    rw [hOpenCut, ← iUnion_slitOpenRadialSector_eq_ball_sdiff hm nodes hMon hStart hEnd base hr, image_iUnion]
  have hOS (i : Fin m) : slitOpenRadialSector base r (nodes i.castSucc) (nodes i.succ) ⊆ e.source :=
    (slitOpenRadialSector_subset_ball _ _ _ _).trans (ball_subset_closedBall.trans hS)
  have hPS (i : Fin m) : slitClosedRadialSector base r (nodes i.castSucc) (nodes i.succ) ⊆ e.source :=
    (slitClosedRadialSector_subset_closedBall _ _ _ _).trans hS
  have hConnected (i : Fin m) : IsConnected (O i) :=
    (isConnected_slitOpenRadialSector base hr (hMon Fin.castSucc_lt_succ)).image e (e.continuousOn.mono (hOS i))
  have hNbhd : e '' ball (0 : ℂ) r ∈ 𝓝 x :=
    (e.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hS)).mem_nhds
      ⟨0,mem_ball_self hr,hZero⟩
  refine ⟨e,m,hm,order,nodes,base,r,hr,hMon,hStart,hEnd,hEval,hZero,hS,hFace,hNbhd,hFirst,hGraph',
    fun i t ht ↦ hRay i t ⟨ht.1,ht.2.trans hrR⟩,hCover,?_,?_,?_,
    finiteRadialSlitBank_isClosedEmbedding e base r nodes (isCompact_closedBall 0 r) hS,
    exists_finiteRadialSlitGlue_homeomorph e base hr.le nodes hMon hStart hEnd
      (isCompact_closedBall 0 r) Subset.rfl hS,?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hab⟩
    have hba := e.injOn (hOS j hb) (hOS i ha) hab
    exact disjoint_left.mp (pairwise_disjoint_slitOpenRadialSector hm nodes hMon hStart hEnd base hr hij)
      ha (hba ▸ hb)
  · intro i
    have hOsub : O i ⊆ final := fun y hy ↦
      ((show y ∈ final ∩ e '' ball (0 : ℂ) r from hCover.symm ▸ mem_iUnion.mpr ⟨i,hy⟩)).1
    exact ⟨e.isOpen_image_of_subset_source (isOpen_slitOpenRadialSector hm nodes hMon hStart hEnd base hr i) (hOS i),
      hConnected i,closure_image_slitOpenRadialSector e base hr (hMon Fin.castSucc_lt_succ) hS,
      fun y hy ↦ (hConnected i).isPreconnected.subset_connectedComponentIn hy hOsub⟩
  · intro i j hij
    change e '' _ ∩ e '' _ = _
    rw [← e.injOn.image_inter (hPS i) (hPS j),slitClosedRadialSectors_inter nodes hMon hStart hEnd base hr.le hij,
      image_union,image_singleton,hZero]
  · have h0 : (0 : ℂ) ∈ S := mem_closedBall_self hr.le
    rw [← hZero]
    exact ⟨finiteRadialSlitCenterFiber e base hr.le nodes hMon.monotone h0 hS,
      finiteRadialSlitCenterFiber_tag e base hr.le nodes hMon.monotone h0 hS⟩

end

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.Ilmanen1995.MaterialRadialBankRestriction
public import LeanGeometry.Ilmanen1995.RegularBallPrefixLocalGeometry

/-! # Actual centered banks at internal points of any cut prefix -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Function Metric Set Topology

local notation "I" => Icc (0 : ℝ) 1
local notation "Phase" => AddCircle (1 : ℝ)

/-- The original common marked slit chart at a point of an active slit
gives all centered banks for the actual prefix. Its angular partition
retains exactly the active directions. A later arm through the same
physical point is no longer a separating ray. -/
public theorem exists_centered_prefix_banks_of_mem_internal_slit
    {M : Type*} [TopologicalSpace M] [T2Space M] {U : Set M}
    [Finite (ConnectedComponents ↥U)] (F : MaterialFaceSlitFamily U) (hU : IsOpen U)
    (f : ConnectedComponents ↥U) (depth : ℕ) {x : M}
    (hx : x ∈ connectedComponentIn U (F.representative f).val)
    (k : Fin (F.cuts f).length) (hk : k.val < depth) (hCut : x ∈ F.path ⟨f,k⟩ '' I) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (MaterialCenteredBankFamily (F.prefixFace f depth) x (Fin m)) := by
  classical
  let C := connectedComponentIn U (F.representative f).val
  let V := insert x F.endpoints
  let α : Empty → ℝ → M := Empty.elim
  let Γ := Sum.elim α F.path
  have hxV : x ∈ V := mem_insert _ _
  obtain ⟨n,p,data⟩ := exists_common_materialIntervalSubdivision Γ V (F.finite_endpoints.insert x)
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
  obtain ⟨j,t,ht,htX⟩ := mem_iUnion.mp (data.cover a ▸ (show x ∈ Γ a '' I from hCut))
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
  obtain ⟨e,m,hm,order,nodes,base,r,hr,hMon,hStart,hLast,_,hCenter,hSource,hFace,_,hFirst,hGraph,hRay,_,_,_,_,_,_,_⟩ :=
    exists_commonSlitGraph_final_sector_patches F α data f hU (fun i ↦ i.elim) x hx hxV ⟨(⟨k,j⟩,s),hs⟩
  let cut (i : Fin m) : Fin (F.cuts f).length := (order i).val.1.1
  let edge (i : Fin m) : Σ b, Fin (n b) := ⟨Sum.inr ⟨f,cut i⟩,(order i).val.1.2⟩
  let J := Finset.univ.filter fun i : Fin m ↦ (cut i).val < depth
  let kept : Set Phase := {θ | ∃ i ∈ J, (nodes i.castSucc : Phase) = θ}
  have hbase : ∃ i ∈ J, (i : Fin m).val = 0 := by
    refine ⟨⟨0,hm⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    simpa only [cut,hFirst] using hk
  let ray (i : Fin m) (u : ℝ) := u • ((slitRayDirection base (nodes i.castSucc : Phase) : Circle) : ℂ)
  have hRayActive (i : Fin m) (u : ℝ) (hu : u ∈ Ioc 0 r) :
      e (ray i u) ∈ F.prefixClosedSlits f depth ↔ i ∈ J := by
    have hOpenEdge : e (ray i u) ∈ periodicGraphOpenEdge Γ p (edge i) := hRay i u hu
    constructor
    · intro h
      obtain ⟨d,hd⟩ := mem_iUnion.mp h
      obtain ⟨l,hl⟩ := mem_iUnion.mp ((data.cover (Sum.inr ⟨f,d.val⟩)) ▸
        (show e (ray i u) ∈ Γ (Sum.inr ⟨f,d.val⟩) '' I from hd))
      have he : edge i = ⟨Sum.inr ⟨f,d.val⟩,l⟩ := by
        by_contra hn
        exact disjoint_left.mp (data.avoids_other _ _ hn) hOpenEdge hl
      have hc : (⟨f,cut i⟩ : F.Cut) = ⟨f,d.val⟩ := Sum.inr.inj (congrArg Sigma.fst he)
      have hc' : (cut i).val = d.val.val := congrArg (fun t : F.Cut ↦ t.2.val) hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc'.symm ▸ d.property⟩
    · intro h
      have hi : (cut i).val < depth := (Finset.mem_filter.mp h).2
      have he : e (ray i u) ∈ periodicGraphClosedEdge Γ p (edge i) :=
        image_mono Ioo_subset_Icc_self hOpenEdge
      exact mem_iUnion.mpr ⟨⟨cut i,hi⟩,(data.cover (Sum.inr ⟨f,cut i⟩)).symm ▸
        mem_iUnion.mpr ⟨(edge i).2,he⟩⟩
  have hxA : x ∈ F.prefixClosedSlits f depth := mem_iUnion.mpr ⟨⟨k,hk⟩,hCut⟩
  have hRs : slitRadialRays base r (slitNodalRayPhases nodes) ⊆ closedBall (0 : ℂ) r := by
    rintro _ ⟨⟨u,θ⟩,⟨hu,_⟩,rfl⟩
    simpa only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1,
      Circle.norm_coe,mul_one] using hu.2
  have hWindowOn {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
      e z ∈ F.prefixClosedSlits f depth ↔ z ∈ slitRadialRays base r kept := by
    constructor
    · intro hzCut
      obtain ⟨d,hd⟩ := mem_iUnion.mp hzCut
      have hd' : e z ∈ Γ (Sum.inr ⟨f,d.val⟩) '' I := hd
      obtain ⟨l,hl⟩ := mem_iUnion.mp ((data.cover (Sum.inr ⟨f,d.val⟩)) ▸ hd')
      have hIm := hGraph ▸ (show e z ∈ (⋃ b, periodicGraphClosedEdge Γ p b) ∩
        (e '' closedBall 0 r) from ⟨mem_iUnion.mpr ⟨⟨Sum.inr ⟨f,d.val⟩,l⟩,hl⟩,
          mem_image_of_mem _ (ball_subset_closedBall hz)⟩)
      obtain ⟨v,hv,he⟩ := hIm
      have hvz := e.injOn (hSource (hRs hv)) (hSource (ball_subset_closedBall hz)) he
      obtain ⟨⟨u,θ⟩,⟨hu,i,hi⟩,hv⟩ := hv
      change u ∈ Icc 0 r at hu
      change (nodes i.castSucc : Phase) = θ at hi
      change u • ((slitRayDirection base θ : Circle) : ℂ) = v at hv
      have hZ : z = ray i u := by rw [← hvz, ← hv, ← hi]
      rw [hZ] at hzCut ⊢
      by_cases h0 : u = 0
      · obtain ⟨b,hb,_⟩ := hbase
        subst u
        rw [show ray i 0 = 0 from zero_smul _ _]
        exact ⟨(0,(nodes b.castSucc : Phase)),⟨⟨le_rfl,hr.le⟩,b,hb,rfl⟩,zero_smul _ _⟩
      · exact ⟨(u,(nodes i.castSucc : Phase)),⟨hu,i,(hRayActive i u
          ⟨lt_of_le_of_ne hu.1 (Ne.symm h0),hu.2⟩).mp hzCut,rfl⟩,rfl⟩
    · rintro ⟨⟨u,θ⟩,⟨hu,i,hi,hθ⟩,rfl⟩
      change u ∈ Icc 0 r at hu
      change (nodes i.castSucc : Phase) = θ at hθ
      change e (u • ((slitRayDirection base θ : Circle) : ℂ)) ∈ F.prefixClosedSlits f depth
      rw [← hθ]
      by_cases h0 : u = 0
      · subst u
        simpa only [zero_smul,hCenter] using hxA
      · exact (hRayActive i u ⟨lt_of_le_of_ne hu.1 (Ne.symm h0),hu.2⟩).mpr hi
  have hWindow : (e '' ball (0 : ℂ) r) ∩ F.prefixFace f depth =
      e '' (ball (0 : ℂ) r \ slitRadialRays base r kept) := by
    apply subset_antisymm
    · rintro _ ⟨⟨z,hz,rfl⟩,hp⟩
      exact ⟨z,⟨hz,fun h ↦ hp.2 ((hWindowOn hz).mpr h)⟩,rfl⟩
    · rintro _ ⟨z,⟨hz,hn⟩,rfl⟩
      exact ⟨mem_image_of_mem _ hz, hFace (mem_image_of_mem _ (ball_subset_closedBall hz)),
        fun h ↦ hn ((hWindowOn hz).mp h)⟩
  exact exists_centered_banks_of_retained_radial_slit_phases e base hr hSource hCenter
    nodes hMon hStart hLast J hbase hWindow

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

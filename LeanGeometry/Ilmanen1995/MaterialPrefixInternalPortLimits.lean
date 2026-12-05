module

public import LeanGeometry.Ilmanen1995.MaterialRetainedRadialPorts
public import LeanGeometry.Ilmanen1995.MaterialPrefixInternalBanks
public import LeanGeometry.Ilmanen1995.MaterialBoundaryShoreExtensions
import all LeanGeometry.Ilmanen1995.MaterialSlitVertexGermIncidence

/-! # Exact retained port limits at an actual internal slit vertex -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Filter Function Metric Set Topology

local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1
local notation "Phase" => AddCircle (1 : ℝ)
local notation "N₀" => comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Finite ι]
  {U V : Set M} [Finite (ConnectedComponents ↥U)]
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U) (depth : ℕ)
  (hU : IsOpen U) (hOutside : ∀ i, Disjoint (α i '' I) U)

local notation "Γ" => Sum.elim α F.path
local notation "Edge" => Σ i, Fin (n i)
local notation "K" => RefinedSlitIndex F (n := n) f
set_option quotPrecheck false in
local notation "emb" => fun d : K ↦ (⟨Sum.inr ⟨f,d.1⟩,d.2⟩ : Edge)
set_option quotPrecheck false in
local notation "End(" x ")" => {a : K × Bool // periodicEdgeEndpoint Γ p (emb a.1,a.2) = x}
set_option quotPrecheck false in
local notation "Ret(" x ")" => {a : End(x) × Bool // a.1.val.1.1.val < depth}
local notation "A" => F.finalFace f
local notation "B" => F.prefixFace f depth

include data in
set_option maxHeartbeats 750000 in
/-- At an actual internal vertex with an active port, the retained
signed ports of the given common subdivision have exactly two limits
per bank of the actual prefix. The underlying paths are the same
normalized paths as in the complete slit family. -/
public theorem exists_internalPrefixVertexPortLimitEquiv
    (hLocal : ∀ w : ↥(closure A), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily B w.val ι))
    {x : M} (hx : x ∈ connectedComponentIn U (F.representative f).val) (hMark : x ∈ V)
    (d₀ : End(x)) (hd₀ : d₀.val.1.1.val < depth) :
    let T (u : Ret(x)) := MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f depth) hLocal ∘
      F.refinedSlitVertexPortLift α data f hU hOutside u.val
    (∀ u : Ret(x), ∃ z : MaterialCutOpen B, z.project.val = x ∧ Tendsto (T u) N₀ (𝓝 z)) ∧
      ∀ z : MaterialCutOpen B, z.project.val = x →
        Nonempty (Bool ≃ {u : Ret(x) // Tendsto (T u) N₀ (𝓝 z)}) := by
  classical
  intro T
  let _ : NeBot N₀ := materialShoreOutgoingFilter_neBot
  let k := d₀.val.1.1
  have hk : k.val < depth := hd₀
  have hCut : x ∈ F.path ⟨f,k⟩ '' I := by
    let i := d₀.val.1.2
    let j : Fin (n (Sum.inr ⟨f,k⟩) + 1) := if d₀.val.2 then i.succ else i.castSucc
    have hEnd : F.path ⟨f,k⟩ (p (Sum.inr ⟨f,k⟩) j) = x := by
      have he := d₀.property
      cases hs : d₀.val.2 <;> rw [hs] at he <;> simpa [j,hs,k,i,periodicEdgeEndpoint] using he
    have hOrd := data.ordered (Sum.inr ⟨f,k⟩)
    exact ⟨_,⟨hOrd.2.2.1 ▸ hOrd.2.1.monotone (Fin.zero_le j),
      hOrd.2.2.2 ▸ hOrd.2.1.monotone (Fin.le_last j)⟩,hEnd⟩
  obtain ⟨e,m,hm,order,nodes,base,r,hr,hMon,hStart,hLast,hEval,hCenter,hSource,hFace,_,hFirst,hGraph,hRay,hFullCov,_,_,_,_,_,_⟩ :=
    F.exists_commonSlitGraph_final_sector_patches α data f hU hOutside x hx hMark d₀
  have hWFace : e '' ball (0 : ℂ) r ⊆ connectedComponentIn U (F.representative f).val :=
    (image_mono ball_subset_closedBall).trans hFace
  have hFull : (e '' ball (0 : ℂ) r) ∩ A = F.finalRegion ∩ (e '' ball (0 : ℂ) r) := by
    rw [F.finalFace_eq_inter_finalRegion,← inter_assoc,inter_eq_left.mpr hWFace,inter_comm]
  let P : MaterialSlitRadialBankBasis A x m :=
    ⟨e,r,hr,hSource,hCenter,hm,base,nodes,hMon,hStart,hLast,hFullCov.symm.trans hFull.symm⟩
  let cut (i : Fin m) : Fin (F.cuts f).length := (order i).val.1.1
  let edge (i : Fin m) : Edge := emb (order i).val.1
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
      obtain ⟨w,hw,he⟩ := hIm
      have hwz := e.injOn (hSource (hRs hw)) (hSource (ball_subset_closedBall hz)) he
      obtain ⟨⟨u,θ⟩,⟨hu,i,hi⟩,hw⟩ := hw
      change u ∈ Icc 0 r at hu
      change (nodes i.castSucc : Phase) = θ at hi
      change u • ((slitRayDirection base θ : Circle) : ℂ) = w at hw
      have hZ : z = ray i u := by rw [← hwz, ← hw, ← hi]
      rw [hZ] at hzCut ⊢
      by_cases h0 : u = 0
      · obtain ⟨a,ha,_⟩ := hbase
        subst u
        rw [show ray i 0 = 0 from zero_smul _ _]
        exact ⟨(0,(nodes a.castSucc : Phase)),⟨⟨le_rfl,hr.le⟩,a,ha,rfl⟩,zero_smul _ _⟩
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
  have hWindow : (e '' ball (0 : ℂ) r) ∩ B = e '' (ball (0 : ℂ) r \ slitRadialRays base r kept) := by
    apply subset_antisymm
    · rintro _ ⟨⟨z,hz,rfl⟩,hp⟩
      exact ⟨z,⟨hz,fun h ↦ hp.2 ((hWindowOn hz).mpr h)⟩,rfl⟩
    · rintro _ ⟨z,⟨hz,hn⟩,rfl⟩
      exact ⟨mem_image_of_mem _ hz,hWFace (mem_image_of_mem _ hz),fun h ↦ hn ((hWindowOn hz).mp h)⟩
  obtain ⟨q,v,β,hq,hV,hV0,hV1,hKept,hβ,hVRead⟩ :=
    exists_retained_slit_phase_order hMon hStart hLast J hbase
  have hVCover : (⋃ i : Fin q, e '' slitOpenRadialSector base r (v i.castSucc) (v i.succ)) =
      (e '' ball (0 : ℂ) r) ∩ B := by
    rw [hWindow,← show slitNodalRayPhases v = kept from hKept,
      ← iUnion_slitOpenRadialSector_eq_ball_sdiff hq v hV hV0 hV1 base hr,image_iUnion]
  let Q : MaterialSlitRadialBankBasis B x q :=
    ⟨e,r,hr,hSource,hCenter,hq,base,v,hV,hV0,hV1,hVCover⟩
  obtain ⟨_,_,_,hOther,_,_,_,_⟩ :=
    F.exists_commonSlitGraph_local_radial_decomposition α data f hOutside x hx hMark
  let embed : End(x) ≃ {a : Edge × Bool // periodicEdgeEndpoint Γ p a = x} :=
    Equiv.ofBijective _ (F.incidentLabel_bijective α data f x hOther)
  have hxSlit : x ∈ ⋃ d : F.Cut, F.path d '' I := mem_iUnion.mpr ⟨⟨f,k⟩,hCut⟩
  obtain ⟨_,a,b,_,hab,_⟩ := F.exists_internalSlit_antipodal_endpoint_pair α data f hU hx hxSlit
    P (order.trans embed) hEval hRay
  have hAtLeast : 1 < m := by
    by_contra! h
    exact hab (Fin.ext (by have := a.isLt; have := b.isLt; omega))
  obtain ⟨after,ports,hPorts,hLim⟩ := F.exists_radialSlit_endpointTable α data f hU hOutside
    P order hAtLeast (fun i t ht ↦ hRay i t (Ioo_subset_Ioc_self ht))
  let u (a : Fin m × Bool) := F.refinedSlitVertexPortLift α data f hU hOutside (order a.1,a.2)
  have hOut (i : Fin m) : Tendsto (u (i,after i)) N₀ (𝓝 (P.centerBankLift i)) := by
    simpa only [u,(hPorts i).1] using hLim i false
  have hIn (i : Fin m) : Tendsto (u (finRotate m i,!(after (finRotate m i)))) N₀
      (𝓝 (P.centerBankLift i)) := by
    simpa only [u,(hPorts i).2] using hLim i true
  obtain ⟨table,_,hTLim,hExact⟩ := exists_retainedRadialPortLimitTable P Q
    (F.finalFace_subset_prefixFace f depth) hLocal J β hβ hVRead ⟨rfl,rfl,rfl⟩ after u hOut hIn
  let E : {a : Fin m × Bool // a.1 ∈ J} ≃ Ret(x) :=
    Equiv.subtypeEquiv (Equiv.prodCongr order (Equiv.refl Bool))
      (fun a : Fin m × Bool ↦ by simp [J,cut])
  have hT (a : {a : Fin m × Bool // a.1 ∈ J}) :
      T (E a) = MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f depth) hLocal ∘ u a.val := rfl
  refine ⟨fun a ↦ ?_,fun z hz ↦ ?_⟩
  · obtain ⟨⟨i,s⟩,he⟩ := table.surjective (E.symm a)
    have he' : E (table (i,s)) = a := (congrArg E he).trans (E.apply_symm_apply a)
    exact ⟨Q.centerBankLift i,rfl,he' ▸ ((hT (table (i,s))).symm ▸ hTLim i s)⟩
  · obtain ⟨i,hi⟩ := Q.centerBankLift_bijective.2 ⟨z,hz⟩
    have hZ : Q.centerBankLift i = z := congrArg Subtype.val hi
    let a (b : Bool) : {a : Ret(x) // Tendsto (T a) N₀ (𝓝 z)} :=
      ⟨E (table (i,b)),hZ ▸ ((hT (table (i,b))).symm ▸ hTLim i b)⟩
    refine ⟨Equiv.ofBijective a ⟨?_,?_⟩⟩
    · intro s t h
      exact congrArg Prod.snd (table.injective (E.injective (congrArg Subtype.val h)))
    · rintro ⟨w,hw⟩
      have hw' : Tendsto (MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f depth) hLocal ∘
          u (E.symm w).val) N₀ (𝓝 (Q.centerBankLift i)) := by
        rw [← hT,E.apply_symm_apply,hZ]
        exact hw
      rcases (hExact i (E.symm w)).mp hw' with h | h
      · exact ⟨false,Subtype.ext ((congrArg E h).symm.trans (E.apply_symm_apply w))⟩
      · exact ⟨true,Subtype.ext ((congrArg E h).symm.trans (E.apply_symm_apply w))⟩

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

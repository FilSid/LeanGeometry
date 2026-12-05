module

public import LeanGeometry.Ilmanen1995.MaterialSlitBankBasis
public import LeanGeometry.Ilmanen1995.MaterialSideGermGraphRayLabels
public import LeanGeometry.Ilmanen1995.MaterialFinalFaces
import all LeanGeometry.Ilmanen1995.MaterialSlitLocalRays

/-! # Exact incidence of actual radial banks and common-subdivision edge ends -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology

local notation "S¹" => AddCircle (1 : ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "phase" => ((↑) : ℝ → S¹)

section Angular

variable {m : ℕ} (nodes : Fin (m+1) → ℝ)
  (hMon : StrictMono nodes) (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1)

include hMon hStart hEnd in
private theorem nodalPhase_injective : Injective (fun i : Fin m ↦ (nodes i.castSucc : S¹)) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hI (i : Fin m) : nodes i.castSucc ∈ Ico (0 : ℝ) (0+1) := by
    rw [zero_add]
    exact ⟨hStart ▸ hMon.monotone (Fin.zero_le _),
      (hMon Fin.castSucc_lt_succ).trans_le (hEnd ▸ hMon.monotone (Fin.le_last _))⟩
  intro i j h
  exact Fin.castSucc_inj.mp (hMon.injective ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hI i) (hI j)).mp h))

include hStart hEnd in
private theorem nodalPhase_rotate (j : Fin m) :
    (nodes (finRotate m j).castSucc : S¹) = (nodes j.succ : S¹) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt j.isLt).ne'
  by_cases h : j.val < k
  · have he : finRotate (k+1) j = ⟨j.val+1,Nat.succ_lt_succ h⟩ := finRotate_of_lt h
    rw [he]
    rfl
  · have hj : j = Fin.last k := Fin.ext (by have := j.isLt; simp; omega)
    rw [hj,finRotate_last]
    have hZero : (0 : Fin (k+1)).castSucc = 0 := rfl
    have hLast : (Fin.last k).succ = Fin.last (k+1) := rfl
    rw [hZero,hLast,hStart,hEnd,AddCircle.coe_zero,AddCircle.coe_period]

include hMon hStart hEnd in
/-- An actual nodal ray phase belongs to the angular interval of exactly
its two adjacent closed sectors. The last-to-first seam uses the period
one identification. Both labels are allowed to agree if there is only
one ray. -/
public theorem slitNodalRayPhase_mem_closedInterval_iff (i j : Fin m) :
    (nodes i.castSucc : S¹) ∈ phase '' Icc (nodes j.castSucc) (nodes j.succ) ↔
      i = j ∨ i = finRotate m j := by
  have hL (k : Fin (m+1)) : 0 ≤ nodes k := hStart ▸ hMon.monotone (Fin.zero_le _)
  have hR (k : Fin (m+1)) : nodes k ≤ 1 := hEnd ▸ hMon.monotone (Fin.le_last _)
  have hCell : nodes j.castSucc ≤ nodes j.succ := (hMon Fin.castSucc_lt_succ).le
  constructor
  · intro h
    have hOrder : nodes i.castSucc ≤ nodes j.castSucc ∨ nodes j.succ ≤ nodes i.castSucc := by
      rcases le_or_gt i j with hij | hji
      · exact Or.inl (hMon.monotone hij)
      · exact Or.inr (hMon.monotone (show j.succ ≤ i.castSucc from hji))
    have hBoth : (nodes i.castSucc : S¹) ∈
      (phase '' Icc (nodes i.castSucc) (nodes i.castSucc)) ∩
        (phase '' Icc (nodes j.castSucc) (nodes j.succ)) := ⟨⟨_,⟨le_rfl,le_rfl⟩,rfl⟩,h⟩
    rw [unitPeriodic_closedArcs_inter_eq_common_endpoints
      (hL _) (hR _) (hL _) (hR _) le_rfl hCell hOrder] at hBoth
    rcases mem_insert_iff.mp hBoth.2 with hJ | hJ
    · exact Or.inl (nodalPhase_injective nodes hMon hStart hEnd hJ)
    · have hJ' : (nodes i.castSucc : S¹) = (nodes j.succ : S¹) := hJ
      rw [← nodalPhase_rotate nodes hStart hEnd j] at hJ'
      exact Or.inr (nodalPhase_injective nodes hMon hStart hEnd hJ')
  · rintro (rfl | rfl)
    · exact mem_image_of_mem _ (left_mem_Icc.mpr hCell)
    · rw [nodalPhase_rotate nodes hStart hEnd j]
      exact mem_image_of_mem _ (right_mem_Icc.mpr hCell)

private theorem rayPoint_mem_slitClosedRadialSector_iff (base : Circle)
    {r t : ℝ} (ht : t ∈ Ioc 0 r) {θ : S¹} {a b : ℝ} :
    t • ((slitRayDirection base θ : Circle) : ℂ) ∈ slitClosedRadialSector base r a b ↔
      θ ∈ phase '' Icc a b := by
  constructor
  · rintro ⟨⟨u,φ⟩,⟨hu,hφ⟩,he⟩
    have he' : u • ((slitRayDirection base φ : Circle) : ℂ) =
        t • ((slitRayDirection base θ : Circle) : ℂ) := he
    have hUT : u = t := by
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1,abs_of_pos ht.1,Circle.norm_coe,
        mul_one] using congrArg norm he'
    have hPhase : φ = θ := (slitRayDirection base).injective (Circle.coe_injective
      (smul_right_injective ℂ ht.1.ne' (hUT ▸ he')))
    exact hPhase ▸ hφ
  · intro h
    exact ⟨(t,θ),⟨Ioc_subset_Icc_self ht,h⟩,rfl⟩

/-- After any positive truncation, the actual material point of ray
`i` lies in the closure of precisely the banks adjacent to `i`. -/
public theorem MaterialSlitRadialBankBasis.ray_mem_closure_bank_iff
    {M : Type*} [TopologicalSpace M] [T2Space M] {A : Set M} {x : M} {m : ℕ}
    (B : MaterialSlitRadialBankBasis A x m)
    {s t : ℝ} (hs : 0 < s) (hsR : s ≤ B.radius) (ht : t ∈ Ioc 0 s)
    (i j : Fin m) :
    B.chart (t • ((slitRayDirection B.base (B.nodes i.castSucc : S¹) : Circle) : ℂ)) ∈
        closure (B.bank s j) ↔
      i = j ∨ i = finRotate m j := by
  rw [B.closure_bank hs hsR j]
  let z := t • ((slitRayDirection B.base (B.nodes i.castSucc : S¹) : Circle) : ℂ)
  have hS : closedBall (0 : ℂ) s ⊆ B.chart.source :=
    (closedBall_subset_closedBall hsR).trans B.source
  have hz : z ∈ closedBall (0 : ℂ) s := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,Circle.norm_coe,mul_one]
    exact ht.2
  have hPre : B.chart z ∈ B.chart '' slitClosedRadialSector B.base s
      (B.nodes j.castSucc) (B.nodes j.succ) ↔
      z ∈ slitClosedRadialSector B.base s (B.nodes j.castSucc) (B.nodes j.succ) := by
    refine ⟨?_,mem_image_of_mem _⟩
    rintro ⟨w,hw,he⟩
    exact B.chart.injOn (hS (slitClosedRadialSector_subset_closedBall _ _ _ _ hw)) (hS hz) he ▸ hw
  exact hPre.trans ((rayPoint_mem_slitClosedRadialSector_iff B.base ht).trans
    (slitNodalRayPhase_mem_closedInterval_iff B.nodes B.strictMono_nodes B.first_node B.last_node i j))

end Angular

namespace MaterialFaceSlitFamily

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U)

local notation "Γ" => Sum.elim α F.path
local notation "Edge" => (Σ i, Fin (n i))
local notation "K" => (Σ j : Fin (F.cuts f).length, Fin (n (Sum.inr (Sigma.mk f j))))
local notation "lift" => fun d : K ↦ (Sigma.mk (Sum.inr (Sigma.mk f (Sigma.fst d))) (Sigma.snd d) : Edge)
local notation "D(" x ")" =>
  {a : K × Bool // periodicEdgeEndpoint Γ p (lift (Prod.fst a),Prod.snd a) = x}
local notation "Ends(" x ")" => {d : Edge × Bool // periodicEdgeEndpoint Γ p d = x}
local notation "OriginalFace" => connectedComponentIn U (Subtype.val (F.representative f))

omit [T2Space M] in
include data in
private theorem incidentLabel_bijective (x : M)
    (hOther : ∀ d : Edge, x ∈ periodicGraphClosedEdge Γ p d → d ∈ range lift) :
    Bijective (fun a : D(x) ↦ (⟨(lift a.val.1,a.val.2),a.property⟩ : Ends(x))) := by
  refine ⟨?_,?_⟩
  · intro a b h
    have hv : (lift a.val.1,a.val.2) = (lift b.val.1,b.val.2) := congrArg Subtype.val h
    have hFirst : a.val.1 = b.val.1 := lift_injective F f (congrArg Prod.fst hv)
    have hSecond : a.val.2 = b.val.2 := congrArg (fun d : Edge × Bool ↦ d.2) hv
    exact Subtype.ext (Prod.ext hFirst hSecond)
  · rintro ⟨⟨d,b⟩,hd⟩
    have hlt : p d.1 d.2.castSucc ≤ p d.1 d.2.succ :=
      (data.ordered d.1).2.1.monotone (Fin.castSucc_le_succ d.2)
    have hC : x ∈ periodicGraphClosedEdge Γ p d := by
      rw [← hd]
      cases b
      · exact mem_image_of_mem _ (left_mem_Icc.mpr hlt)
      · exact mem_image_of_mem _ (right_mem_Icc.mpr hlt)
    obtain ⟨k,rfl⟩ := hOther d hC
    exact ⟨⟨(k,b),hd⟩,rfl⟩

include data in
/-- The real internal fan of a common-subdivision vertex orders all
incident endpoint copies. For every positive smaller radius, the outgoing
ray of each label is on its actual open edge and bounds precisely the
two indicated banks. This retains the full list even if many slits
attach at the same material point. -/
public theorem exists_internalSlit_vertexGermIncidence [Finite ι]
    [Finite (ConnectedComponents ↥U)]
    (hU : IsOpen U) (hαOutside : ∀ i, Disjoint (α i '' I) U)
    (x : M) (hx : x ∈ OriginalFace) (hMark : x ∈ V)
    (hVertex : x ∈ periodicGraphVertices Γ p) :
    ∃ (m : ℕ) (B : MaterialSlitRadialBankBasis (F.finalFace f) x m)
      (order : Fin m ≃ Ends(x)),
      (∀ z, B.chart z = (F.chart f).symm ((F.chart f) x+z)) ∧
      ∀ {s t : ℝ}, 0 < s → s ≤ B.radius → t ∈ Ioc 0 s → ∀ i : Fin m,
        let z := B.chart (t • ((slitRayDirection B.base (B.nodes i.castSucc : S¹) : Circle) : ℂ))
        z ∈ periodicGraphOpenEdge Γ p (order i).val.1 ∧
          ∀ j, z ∈ closure (B.bank s j) ↔ i = j ∨ i = finRotate m j := by
  obtain ⟨_,_,_,hOther,_,_,_,_⟩ :=
    F.exists_commonSlitGraph_local_radial_decomposition α data f hαOutside x hx hMark
  let Label : D(x) ≃ Ends(x) := Equiv.ofBijective
    (fun a ↦ ⟨(lift a.val.1,a.val.2),a.property⟩) (F.incidentLabel_bijective α data f x hOther)
  obtain ⟨d,hd⟩ := hVertex
  obtain ⟨e,m,hm,ord,nodes,base,r,hr,hMon,hStart,hEnd,hEval,hZero,hS,hC,_,_,_,hRay,hCover,_,_,_,_,_,_⟩ :=
    F.exists_commonSlitGraph_final_sector_patches α data f hU hαOutside x hx hMark (Label.symm ⟨d,hd⟩)
  have hWC : e '' ball (0 : ℂ) r ⊆ OriginalFace := (image_mono ball_subset_closedBall).trans hC
  have hw : (e '' ball (0 : ℂ) r) ∩ F.finalFace f = F.finalRegion ∩ (e '' ball (0 : ℂ) r) := by
    rw [F.finalFace_eq_inter_finalRegion, ← inter_assoc, inter_eq_left.mpr hWC, inter_comm]
  let B : MaterialSlitRadialBankBasis (F.finalFace f) x m :=
    ⟨e,r,hr,hS,hZero,hm,base,nodes,hMon,hStart,hEnd,hCover.symm.trans hw.symm⟩
  exact ⟨m,B,ord.trans Label,hEval,fun hs hsR ht i ↦
    ⟨hRay i _ ⟨ht.1,ht.2.trans hsR⟩,fun j ↦ B.ray_mem_closure_bank_iff hs hsR ht i j⟩⟩

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995

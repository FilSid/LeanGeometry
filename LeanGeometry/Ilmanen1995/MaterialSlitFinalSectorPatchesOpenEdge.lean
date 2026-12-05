module

public import LeanGeometry.Ilmanen1995.MaterialSlitFinalSectorPatches
import all LeanGeometry.Ilmanen1995.MaterialSlitFinalSectorPatches
import all LeanGeometry.Ilmanen1995.MaterialSlitLocalRays
import Mathlib.Tactic.Linarith

/-! # The two ordinary material banks of an open refined slit edge -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Metric Set Topology
open scoped Topology

local notation "Plane" => ℝ × ℝ

/-- The two open half-boxes divided by a straight slit. -/
@[expose] public def slitStraightOpenBank (r : ℝ) (side : Bool) : Set Plane :=
  Ioo (-r) r ×ˢ if side then Ioo 0 r else Ioo (-r) 0

/-- The two separately labeled closed half-boxes. -/
@[expose] public def slitStraightClosedBank (r : ℝ) (side : Bool) : Set Plane :=
  Icc (-r) r ×ˢ if side then Icc 0 r else Icc (-r) 0

private theorem straightBank_closed_subset_box {r : ℝ} (hr : 0 ≤ r) (b : Bool) :
    slitStraightClosedBank r b ⊆ Icc (-r) r ×ˢ Icc (-r) r := by
  cases b
  · exact prod_mono_right (Icc_subset_Icc le_rfl hr)
  · exact prod_mono_right (Icc_subset_Icc (neg_nonpos.mpr hr) le_rfl)

private theorem straightBank_open_closed (r : ℝ) (b : Bool) :
    slitStraightOpenBank r b ⊆ slitStraightClosedBank r b := by
  cases b <;> exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

private theorem closure_straightBank {r : ℝ} (hr : 0 < r) (b : Bool) :
    closure (slitStraightOpenBank r b) = slitStraightClosedBank r b := by
  have hn := neg_neg_of_pos hr
  cases b <;> simp [slitStraightOpenBank,slitStraightClosedBank,closure_prod_eq,
    closure_Ioo (hn.trans hr).ne,closure_Ioo hn.ne,closure_Ioo hr.ne]

private theorem isOpen_straightBank (r : ℝ) (b : Bool) : IsOpen (slitStraightOpenBank r b) := by
  cases b <;> exact isOpen_Ioo.prod isOpen_Ioo

private theorem isConnected_straightBank {r : ℝ} (hr : 0 < r) (b : Bool) :
    IsConnected (slitStraightOpenBank r b) := by
  have hn := neg_neg_of_pos hr
  cases b
  · exact (isConnected_Ioo (hn.trans hr)).prod (isConnected_Ioo hn)
  · exact (isConnected_Ioo (hn.trans hr)).prod (isConnected_Ioo hr)

private theorem isCompact_straightBank (r : ℝ) (b : Bool) : IsCompact (slitStraightClosedBank r b) := by
  cases b <;> exact isCompact_Icc.prod isCompact_Icc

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
local notation "Graph" => (⋃ d : E, periodicGraphClosedEdge Γ p d)
local notation "Slits" => (⋃ d : F.Cut, F.path d '' Icc (0 : ℝ) 1)
local notation "OriginalFace" => connectedComponentIn U (Subtype.val (F.representative f))

include data in
set_option maxHeartbeats 1000000 in
/-- At a point of a genuine open edge of the full common slit graph,
one chart contains exactly two open banks. Their closures are the
corresponding closed banks and meet exactly on the actual material
edge. Each open bank lies in a final connected face. -/
public theorem exists_commonSlitGraph_open_edge_two_final_banks [Finite ι]
    [Finite (ConnectedComponents ↥U)] (hU : IsOpen U)
    (hαOutside : ∀ i, Disjoint (α i '' Icc (0 : ℝ) 1) U) (d : K) (x : M)
    (hx : x ∈ OriginalFace) (hxE : x ∈ periodicGraphOpenEdge Γ p (lift d)) :
    ∃ (e : OpenPartialHomeomorph Plane M) (r : ℝ), 0 < r ∧
      let S := Icc (-r) r ×ˢ Icc (-r) r
      let B := Ioo (-r) r ×ˢ Ioo (-r) r
      let axis := Icc (-r) r ×ˢ ({0} : Set ℝ)
      let O (b : Bool) := e '' slitStraightOpenBank r b
      let P (b : Bool) := e '' slitStraightClosedBank r b
      let final := U \ Slits
      e 0 = x ∧ S ⊆ e.source ∧ e '' S ⊆ OriginalFace ∧ e '' B ∈ 𝓝 x ∧
      Graph ∩ (e '' S) = e '' axis ∧ e '' axis ⊆ periodicGraphOpenEdge Γ p (lift d) ∧
      final ∩ (e '' B) = O false ∪ O true ∧ Disjoint (O false) (O true) ∧
      (∀ b, IsOpen (O b) ∧ IsConnected (O b) ∧ closure (O b) = P b ∧
        ∀ y ∈ O b, O b ⊆ connectedComponentIn final y) ∧
      P false ∩ P true = e '' axis := by
  classical
  let c := F.chart f
  let a := c (periodicEdgeEndpoint Γ p (lift d,false))
  let b := c (periodicEdgeEndpoint Γ p (lift d,true))
  obtain ⟨hne,hT,hClosed,hOpen⟩ := refinedSlit_in_chart F α data f d
  change a ≠ b at hne
  change segment ℝ a b ⊆ c.target at hT
  change periodicGraphClosedEdge Γ p (lift d) = c.symm '' segment ℝ a b at hClosed
  change periodicGraphOpenEdge Γ p (lift d) = c.symm '' openSegment ℝ a b at hOpen
  have hw : b-a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hTarget : c x ∈ c.target := c.map_source (F.closure_source f (subset_closure hx))
  obtain ⟨z,hz,heq⟩ : x ∈ c.symm '' openSegment ℝ a b := hOpen ▸ hxE
  have hzT : z ∈ c.target := hT (openSegment_subset_segment ℝ a b hz)
  have hzEq : z = c x := (c.right_inv hzT).symm.trans (congrArg c heq)
  rw [hzEq, openSegment_eq_image_lineMap] at hz
  obtain ⟨s,hs,hsEq⟩ := hz
  let A : Plane ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph.trans
    ((Homeomorph.mulRight₀ (b-a) hw).trans (Homeomorph.addLeft (c x)))
  have hA (t : ℝ) : A (t,0) = lineMap a b (s+t) := by
    change c x + Complex.equivRealProdCLM.symm (t,0) * (b-a) = _
    rw [← hsEq, Complex.equivRealProdCLM_symm_apply, lineMap_apply_module', lineMap_apply_module']
    simp [Complex.real_smul, add_mul, add_assoc, add_comm]
  let e : OpenPartialHomeomorph Plane M := A.transOpenPartialHomeomorph c.symm
  have hA0 : A 0 = c x := by
    change A ((0 : ℝ),0) = c x
    rw [hA,add_zero,hsEq]
  have hES (z : Plane) (hz : z ∈ e.source) : A z ∈ c.target := hz
  have hE0 : (0 : Plane) ∈ e.source := by change A 0 ∈ c.target; rwa [hA0]
  have hZero : e 0 = x := by
    change c.symm (A 0) = x
    rw [hA0,c.left_inv (F.closure_source f (subset_closure hx))]
  let W := U ∩ ⋂ j : {j : E // j ≠ lift d}, (periodicGraphClosedEdge Γ p j.val)ᶜ
  have hW : IsOpen W := hU.inter (isOpen_iInter_of_finite fun j ↦ by
    rw [← data.carrier j.val,image_eq_range]
    exact (data.embed j.val).isClosed_range.isOpen_compl)
  have hxW : x ∈ W := ⟨connectedComponentIn_subset U _ hx,
    mem_iInter.mpr fun j hj ↦ disjoint_left.mp (data.avoids_other _ _ j.property.symm) hxE hj⟩
  have hWN : e.source ∩ e ⁻¹' W ∈ 𝓝 (0 : Plane) := inter_mem (e.open_source.mem_nhds hE0)
    ((e.continuousAt hE0).preimage_mem_nhds (hZero.symm ▸ hW.mem_nhds hxW))
  obtain ⟨ε,hε,hSmall⟩ := Metric.mem_nhds_iff.mp hWN
  let r := min (ε/2) ((min s (1-s))/2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos (lt_min hs.1 (sub_pos.mpr hs.2)))
  have hrs : r < s := (min_le_right _ _).trans_lt
    ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans_lt (half_lt_self hs.1))
  have hr₁ : r < 1-s := (min_le_right _ _).trans_lt
    ((div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans_lt (half_lt_self (sub_pos.mpr hs.2)))
  have hrε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let S := Icc (-r) r ×ˢ Icc (-r) r
  let B := Ioo (-r) r ×ˢ Ioo (-r) r
  let axis := Icc (-r) r ×ˢ ({0} : Set ℝ)
  have hBSub : B ⊆ S := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hAxSub : axis ⊆ S := prod_mono_right (singleton_subset_iff.mpr ⟨neg_nonpos.mpr hr.le,hr.le⟩)
  have hSW : S ⊆ e.source ∩ e ⁻¹' W := by
    intro z hz
    apply hSmall
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    change |z.1 - 0| < ε ∧ |z.2 - 0| < ε
    simp only [sub_zero]
    exact ⟨(abs_le.mpr hz.1).trans_lt hrε,(abs_le.mpr hz.2).trans_lt hrε⟩
  have hS : S ⊆ e.source := hSW.trans inter_subset_left
  have hSU : e '' S ⊆ U := by rintro _ ⟨z,hz,rfl⟩; exact ((hSW hz).2 : e z ∈ W).1
  have hzS : (0 : Plane) ∈ S := ⟨⟨neg_nonpos.mpr hr.le,hr.le⟩,neg_nonpos.mpr hr.le,hr.le⟩
  have hFace : e '' S ⊆ OriginalFace := by
    have hCon := ((convex_Icc (-r) r).prod (convex_Icc (-r) r)).isPreconnected.image e (e.continuousOn.mono hS)
    rw [connectedComponentIn_eq hx]
    exact hCon.subset_connectedComponentIn ⟨0,hzS,hZero⟩ hSU
  have hAxisPath : e '' axis ⊆ periodicGraphOpenEdge Γ p (lift d) := by
    rintro _ ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩
    change y = 0 at hy
    subst y
    rw [hOpen]
    refine ⟨A (t,0),?_ ,rfl⟩
    rw [hA,openSegment_eq_image_lineMap]
    exact ⟨s+t,⟨by linarith [ht.1],by linarith [ht.2]⟩,rfl⟩
  have hGraph : Graph ∩ e '' S = e '' axis := by
    apply subset_antisymm
    · rintro _ ⟨hG,z,hz,rfl⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hG
      have hEq : j = lift d := by
        by_contra hNe
        exact mem_iInter.mp ((show e z ∈ W from (hSW hz).2).2) ⟨j,hNe⟩ hj
      subst j
      rw [hClosed] at hj
      obtain ⟨y,hy,he⟩ := hj
      have hyEq : y = A z := c.symm.injOn (hT hy) (hES z (hS hz)) he
      obtain ⟨t,ht,hA'⟩ := (segment_eq_image_lineMap ℝ a b) ▸ hy
      have hZ : (t-s,0) = z := A.injective ((hA (t-s)).trans (by rw [show s+(t-s) = t by ring,hA',hyEq]))
      have h2 : z.2 = 0 := (congrArg Prod.snd hZ).symm
      exact ⟨z,⟨hz.1,h2⟩,rfl⟩
    · intro y hy
      exact ⟨mem_iUnion.mpr ⟨lift d,image_mono Ioo_subset_Icc_self (hAxisPath hy)⟩,image_mono hAxSub hy⟩
  let O (b : Bool) := e '' slitStraightOpenBank r b
  let P (b : Bool) := e '' slitStraightClosedBank r b
  let final := U \ Slits
  have hOP (b : Bool) : slitStraightOpenBank r b ⊆ e.source :=
    (straightBank_open_closed r b).trans ((straightBank_closed_subset_box hr.le b).trans hS)
  have hPS (b : Bool) : slitStraightClosedBank r b ⊆ e.source :=
    (straightBank_closed_subset_box hr.le b).trans hS
  have hOut (z : Plane) (hz : z ∈ B) : e z ∈ final ↔ z.2 ≠ 0 := by
    have hzS := hBSub hz
    have hu := hSU (mem_image_of_mem _ hzS)
    have hG : e z ∈ Graph ↔ z.2 = 0 := by
      constructor
      · intro hy
        obtain ⟨w,hw,he⟩ := hGraph ▸ (show e z ∈ Graph ∩ e '' S from ⟨hy,mem_image_of_mem _ hzS⟩)
        have hwz := e.injOn (hS (hAxSub hw)) (hS hzS) he
        exact hwz ▸ hw.2
      · intro h2
        have hi : e z ∈ e '' axis := mem_image_of_mem _ ⟨hzS.1,h2⟩
        exact (hGraph.symm ▸ hi).1
    exact ⟨fun hz h2 ↦ hz.2 ((graph_mem_iff_slits_of_mem_original F α data hαOutside hu).mp (hG.mpr h2)),
      fun hz ↦ ⟨hu,fun h ↦ hz (hG.mp ((graph_mem_iff_slits_of_mem_original F α data hαOutside hu).mpr h))⟩⟩
  have hCover : final ∩ e '' B = O false ∪ O true := by
    apply subset_antisymm
    · rintro _ ⟨hy,z,hz,rfl⟩
      rcases lt_or_gt_of_ne ((hOut z hz).mp hy) with h | h
      · exact Or.inl (mem_image_of_mem _ ⟨hz.1,hz.2.1,h⟩)
      · exact Or.inr (mem_image_of_mem _ ⟨hz.1,h,hz.2.2⟩)
    · rintro _ (⟨z,⟨h₁,h₂⟩,rfl⟩ | ⟨z,⟨h₁,h₂⟩,rfl⟩)
      · have hz : z ∈ B := ⟨h₁,h₂.1,h₂.2.trans hr⟩
        exact ⟨(hOut z hz).mpr h₂.2.ne,mem_image_of_mem _ hz⟩
      · have hz : z ∈ B := ⟨h₁,(neg_neg_of_pos hr).trans h₂.1,h₂.2⟩
        exact ⟨(hOut z hz).mpr h₂.1.ne',mem_image_of_mem _ hz⟩
  have hnbhd : e '' B ∈ 𝓝 x := by
    apply (e.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (hBSub.trans hS)).mem_nhds
    exact ⟨0,⟨⟨neg_neg_of_pos hr,hr⟩,neg_neg_of_pos hr,hr⟩,hZero⟩
  refine ⟨e,r,hr,hZero,hS,hFace,hnbhd,hGraph,hAxisPath,hCover,?_,?_,?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    have h := e.injOn (hOP true hw) (hOP false hz) he
    subst w
    exact (not_lt_of_ge hw.2.1.le) hz.2.2
  · intro b
    have hSub : O b ⊆ final := by
      intro y hy
      have hh : y ∈ O false ∪ O true := by cases b; exact Or.inl hy; exact Or.inr hy
      exact (hCover.symm ▸ hh).1
    have hCon := (isConnected_straightBank hr b).image e (e.continuousOn.mono (hOP b))
    refine ⟨e.isOpen_image_of_subset_source (isOpen_straightBank r b) (hOP b),hCon,?_,
      fun y hy ↦ hCon.isPreconnected.subset_connectedComponentIn hy hSub⟩
    have hCl := closure_straightBank hr b
    have hCont := e.continuousOn.mono (hPS b)
    apply subset_antisymm
    · exact closure_minimal (image_mono (straightBank_open_closed r b))
        ((isCompact_straightBank r b).image_of_continuousOn hCont).isClosed
    · change e '' slitStraightClosedBank r b ⊆ _
      rw [← hCl]
      exact (hCl.symm ▸ hCont).image_closure
  · change e '' _ ∩ e '' _ = _
    rw [← e.injOn.image_inter (hPS false) (hPS true)]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨hx,h₁⟩,⟨_,h₂⟩⟩
      exact ⟨hx,le_antisymm h₁.2 h₂.1⟩
    · rintro ⟨hx,h₂⟩
      change z.2 = 0 at h₂
      exact ⟨⟨hx,⟨h₂ ▸ neg_nonpos.mpr hr.le,h₂.le⟩⟩,⟨hx,⟨h₂.ge,h₂ ▸ hr.le⟩⟩⟩

end

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995

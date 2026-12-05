module

public import LeanGeometry.Ilmanen1995.StraightSlitLocalRays

/-! # The actual refined slit graph near a material face vertex -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open AffineMap Filter Function Set Topology
open scoped Topology

local notation "I" => Icc (0 : ℝ) 1

section Refined

variable {M ι : Type*} [TopologicalSpace M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U)

local notation "Γ" => Sum.elim α F.path
local notation "E" => Σ i, Fin (n i)
local notation "K" => Σ j : Fin (F.cuts f).length, Fin (n (Sum.inr (Sigma.mk f j)))
local notation "lift" => fun d : K ↦ (Sigma.mk (Sum.inr (Sigma.mk f (Sigma.fst d))) (Sigma.snd d) : E)

private theorem lift_injective : Injective lift := by
  rintro ⟨j,k⟩ ⟨j',k'⟩ h
  have hj : j = j' := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Sigma.fst h))).2
  subst j'
  have hk : k = k' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  subst k'
  rfl

include data in
private theorem refinedSlit_in_chart (d : K) :
    let b (s : Bool) := (F.chart f) (periodicEdgeEndpoint Γ p (lift d,s))
    b false ≠ b true ∧
    segment ℝ (b false) (b true) ⊆ (F.chart f).target ∧
    periodicGraphClosedEdge Γ p (lift d) = (F.chart f).symm '' segment ℝ (b false) (b true) ∧
    periodicGraphOpenEdge Γ p (lift d) = (F.chart f).symm '' openSegment ℝ (b false) (b true) := by
  intro b
  let i := (lift d).1
  let l := p i d.2.castSucc
  let r := p i d.2.succ
  let A : ℝ →ᵃ[ℝ] ℂ := lineMap ((F.cuts f)[d.1.val]).1 ((F.cuts f)[d.1.val]).2
  have hn (k : Fin (n i+1)) : p i k ∈ I :=
    ⟨(data.ordered i).2.2.1 ▸ (data.ordered i).2.1.monotone (Fin.zero_le k),
     (data.ordered i).2.2.2 ▸ (data.ordered i).2.1.monotone (Fin.le_last k)⟩
  have hl : l ∈ I := hn _
  have hr : r ∈ I := hn _
  have hlr : l < r := (data.ordered i).2.1 Fin.castSucc_lt_succ
  have ht {t : ℝ} (ht : t ∈ I) : A t ∈ (F.chart f).target :=
    F.segment_target f d.1 (lineMap_mem_segment ℝ _ _ ht)
  have hb₀ : b false = A l := (F.chart f).right_inv (ht hl)
  have hb₁ : b true = A r := (F.chart f).right_inv (ht hr)
  have hC : A '' Icc l r = segment ℝ (A l) (A r) := by
    rw [← segment_eq_Icc hlr.le, image_segment]
  have hO : A '' Ioo l r = openSegment ℝ (A l) (A r) := by
    rw [← openSegment_eq_Ioo hlr, image_openSegment]
  rw [hb₀,hb₁]
  refine ⟨?_,?_,?_,?_⟩
  · intro he
    have hE := (F.embedding f d.1).injective (a₁ := (⟨l,hl⟩ : I)) (a₂ := (⟨r,hr⟩ : I))
      (show (F.chart f).symm (A l) = (F.chart f).symm (A r) from congrArg (F.chart f).symm he)
    exact hlr.ne (congrArg Subtype.val hE)
  · rw [← hC]
    rintro y ⟨t,ht',rfl⟩
    exact ht (Icc_subset_Icc hl.1 hr.2 ht')
  · rw [← hC, image_image]
    rfl
  · rw [← hO, image_image]
    rfl

include data in
/-- The jointly subdivided slit edges in a material face have the genuine
finite radial germ at each marked point in the face. Endpoint labels stay
distinct even when several incidences have the same physical point. -/
public theorem exists_refinedSlit_local_radial_decomposition (x : M)
    (hx : x ∈ connectedComponentIn U (F.representative f).val) (hxV : x ∈ V)
    {W : Set M} (hW : W ∈ nhds x) :
    let u (d : K) := (F.chart f) (periodicEdgeEndpoint Γ p (lift d,false))
    let v (d : K) := (F.chart f) (periodicEdgeEndpoint Γ p (lift d,true))
    let D := {a : K × Bool // periodicEdgeEndpoint Γ p (lift a.1,a.2) = x}
    let ray (a : D) := straightSegmentOutgoingUnitRay u v ((F.chart f) x) a.val
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball ((F.chart f) x) ρ ⊆ (F.chart f).target ∧
      (F.chart f).symm '' Metric.ball ((F.chart f) x) ρ ⊆ W ∧
      (∀ a : D, ‖ray a‖ = 1) ∧ Injective ray ∧
      (((⋃ d : K, periodicGraphClosedEdge Γ p (lift d)) ∩ ((F.chart f).symm '' Metric.ball ((F.chart f) x) ρ)) =
        ⋃ a : D, (fun t : ℝ ↦ (F.chart f).symm ((F.chart f) x+t • ray a)) '' Ico 0 ρ) ∧
      ∀ a : D, ∀ t ∈ Ioo 0 ρ, (F.chart f).symm ((F.chart f) x+t • ray a) ∈ periodicGraphOpenEdge Γ p (lift a.val.1) := by
  classical
  intro u v D ray
  have hxS : x ∈ (F.chart f).source := F.closure_source f (subset_closure hx)
  have hxT : (F.chart f) x ∈ (F.chart f).target := (F.chart f).map_source hxS
  have hne : ∀ d : K, u d ≠ v d := fun d ↦ (refinedSlit_in_chart F α data f d).1
  have hT (d : K) : segment ℝ (u d) (v d) ⊆ (F.chart f).target :=
    (refinedSlit_in_chart F α data f d).2.1
  have hC (d : K) : periodicGraphClosedEdge Γ p (lift d) = (F.chart f).symm '' segment ℝ (u d) (v d) :=
    (refinedSlit_in_chart F α data f d).2.2.1
  have hO (d : K) : periodicGraphOpenEdge Γ p (lift d) = (F.chart f).symm '' openSegment ℝ (u d) (v d) :=
    (refinedSlit_in_chart F α data f d).2.2.2
  have hEnd (a : K × Bool) : (F.chart f).symm (straightSegmentEndpoint u v a) =
      periodicEdgeEndpoint Γ p (lift a.1,a.2) := by
    obtain ⟨d,s⟩ := a
    have h : periodicEdgeEndpoint Γ p (lift d,s) ∈ (F.chart f).source := by
      have hlo : p (lift d).1 d.2.castSucc ≤ p (lift d).1 d.2.succ :=
        (data.ordered _).2.1.monotone (Fin.castSucc_le_succ _)
      have hm : periodicEdgeEndpoint Γ p (lift d,s) ∈ periodicGraphClosedEdge Γ p (lift d) := by
        cases s
        · exact ⟨_,left_mem_Icc.mpr hlo,rfl⟩
        · exact ⟨_,right_mem_Icc.mpr hlo,rfl⟩
      rw [hC] at hm
      obtain ⟨y,hy,heq⟩ := hm
      exact heq ▸ (F.chart f).map_target (hT d hy)
    cases s <;> exact (F.chart f).left_inv h
  have hVert (a : K × Bool) : straightSegmentEndpoint u v a = (F.chart f) x ↔
      periodicEdgeEndpoint Γ p (lift a.1,a.2) = x := by
    refine ⟨fun h ↦ (hEnd a).symm.trans ((congrArg (F.chart f).symm h).trans ((F.chart f).left_inv hxS)),?_⟩
    obtain ⟨d,s⟩ := a
    cases s <;> exact congrArg (F.chart f)
  let D' := {a : K × Bool // straightSegmentEndpoint u v a = (F.chart f) x}
  let e : D ≃ D' :=
    { toFun := fun a ↦ ⟨a.val,(hVert _).mpr a.property⟩
      invFun := fun a ↦ ⟨a.val,(hVert _).mp a.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hMarked (d : K) : (F.chart f) x ∉ openSegment ℝ (u d) (v d) := by
    intro h
    apply disjoint_left.mp (data.avoids_marks (lift d)) _ hxV
    rw [hO]
    exact ⟨_,h,(F.chart f).left_inv hxS⟩
  have hDis (d d' : K) (hd : d ≠ d') :
      Disjoint (openSegment ℝ (u d) (v d)) (segment ℝ (u d') (v d')) := by
    refine disjoint_left.mpr fun y hy hy' ↦ ?_
    apply disjoint_left.mp (data.avoids_other (lift d) (lift d')
      (fun h ↦ hd (lift_injective F f h)))
    · rw [hO]
      exact ⟨y,hy,rfl⟩
    · rw [hC]
      exact ⟨y,hy',rfl⟩
  have hW' : (F.chart f).target ∩ (F.chart f).symm ⁻¹' W ∈ nhds ((F.chart f) x) := by
    have hMap := (F.chart f).symm.continuousAt hxT
    have hh : W ∈ nhds ((F.chart f).symm ((F.chart f) x)) := by
      rw [(F.chart f).left_inv hxS]
      exact hW
    exact inter_mem ((F.chart f).open_target.mem_nhds hxT) (hMap hh)
  obtain ⟨ρ,hρ,hball',hNorm,hInj,hGraph,hOpen⟩ :=
    exists_straightEdge_local_radial_decomposition hne hMarked hDis hW'
  have hball : Metric.ball ((F.chart f) x) ρ ⊆ (F.chart f).target := hball'.trans inter_subset_left
  refine ⟨ρ,hρ,hball,image_subset_iff.mpr (hball'.trans inter_subset_right),fun a ↦ hNorm (e a),fun _ _ h ↦ e.injective (hInj h),?_,?_⟩
  · ext y
    constructor
    · rintro ⟨hy,z,hz,rfl⟩
      have hy' : z ∈ (⋃ d : K, segment ℝ (u d) (v d)) ∩ Metric.ball ((F.chart f) x) ρ := by
        obtain ⟨d,hd⟩ := mem_iUnion.mp hy
        rw [hC] at hd
        obtain ⟨z',hz',heq⟩ := hd
        have hzz' := (F.chart f).symm.injOn (hT d hz') (hball hz) heq
        exact ⟨mem_iUnion.mpr ⟨d,hzz' ▸ hz'⟩,hz⟩
      rw [hGraph] at hy'
      obtain ⟨a,t,ht,equal⟩ := mem_iUnion.mp hy'
      exact mem_iUnion.mpr ⟨e.symm a,t,ht,congrArg (F.chart f).symm equal⟩
    · intro hy
      obtain ⟨a,t,ht,rfl⟩ := mem_iUnion.mp hy
      have hy' : (F.chart f) x+t • ray a ∈
          (⋃ d : K, segment ℝ (u d) (v d)) ∩ Metric.ball ((F.chart f) x) ρ := by
        rw [hGraph]
        exact mem_iUnion.mpr ⟨e a,t,ht,rfl⟩
      obtain ⟨d,hd⟩ := mem_iUnion.mp hy'.1
      refine ⟨mem_iUnion.mpr ⟨d,?_⟩,mem_image_of_mem (F.chart f).symm hy'.2⟩
      rw [hC]
      exact mem_image_of_mem (F.chart f).symm hd
  · intro a t ht
    rw [hO]
    exact mem_image_of_mem (F.chart f).symm (hOpen (e a) t ht)

include data in
/-- At a marked vertex in an open original face, the entire original-and-slit
graph has the genuine straight radial germ. The original boundary edges
and the refined edges in all other original faces miss a common chart ball. -/
public theorem exists_commonSlitGraph_local_radial_decomposition [Finite ι]
    [Finite (ConnectedComponents ↥U)]
    (hαOutside : ∀ i, Disjoint (α i '' I) U) (x : M)
    (hx : x ∈ connectedComponentIn U (F.representative f).val) (hxV : x ∈ V) :
    let u (d : K) := (F.chart f) (periodicEdgeEndpoint Γ p (lift d,false))
    let v (d : K) := (F.chart f) (periodicEdgeEndpoint Γ p (lift d,true))
    let D := {a : K × Bool // periodicEdgeEndpoint Γ p (lift a.1,a.2) = x}
    let ray (a : D) := straightSegmentOutgoingUnitRay u v ((F.chart f) x) a.val
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball ((F.chart f) x) ρ ⊆ (F.chart f).target ∧
      (∀ d : E, x ∈ periodicGraphClosedEdge Γ p d → d ∈ range lift) ∧
      (∀ a : D, ‖ray a‖ = 1) ∧ Injective ray ∧
      (((⋃ d : E, periodicGraphClosedEdge Γ p d) ∩
          ((F.chart f).symm '' Metric.ball ((F.chart f) x) ρ)) =
        ⋃ a : D, (fun t : ℝ ↦ (F.chart f).symm ((F.chart f) x+t • ray a)) '' Ico 0 ρ) ∧
      ∀ a : D, ∀ t ∈ Ioo 0 ρ,
        (F.chart f).symm ((F.chart f) x+t • ray a) ∈ periodicGraphOpenEdge Γ p (lift a.val.1) := by
  classical
  intro u v D ray
  have hxU := connectedComponentIn_subset U _ hx
  have hOther (d : E) (hd : x ∈ periodicGraphClosedEdge Γ p d) : d ∈ range lift := by
    have hfull : x ∈ Γ d.1 '' I := by
      rw [data.cover]
      exact mem_iUnion.mpr ⟨d.2,hd⟩
    rcases d with ⟨i,j⟩
    rcases i with i | d
    · exact (disjoint_left.mp (hαOutside i) hfull hxU).elim
    · obtain ⟨g,k⟩ := d
      have hxG : x ∈ connectedComponentIn U (F.representative g).val :=
        closure_connectedComponentIn_inter_subset
          ⟨F.closed_path_subset_face_closure ⟨g,k⟩ hfull,hxU⟩
      have hfg : f = g := by
        rw [connectedComponentIn_eq_image (F.representative f).property] at hx
        rw [connectedComponentIn_eq_image (F.representative g).property] at hxG
        obtain ⟨xf,hf,hxf⟩ := hx
        obtain ⟨xg,hg,hxg⟩ := hxG
        have hEq : xf = xg := Subtype.ext (hxf.trans hxg.symm)
        have hf' := ConnectedComponents.coe_eq_coe'.2 hf
        have hg' := ConnectedComponents.coe_eq_coe'.2 hg
        exact (F.represents f).symm.trans (hf'.symm.trans
          ((congrArg ConnectedComponents.mk hEq).trans (hg'.trans (F.represents g))))
      subst g
      exact ⟨⟨k,j⟩,rfl⟩
  let Other := {d : E // d ∉ range lift}
  let W := ⋂ d : Other, (periodicGraphClosedEdge Γ p d.val)ᶜ
  have hW : IsOpen W := by
    apply isOpen_iInter_of_finite
    intro d
    rw [← data.carrier d.val, image_eq_range]
    exact (data.embed d.val).isClosed_range.isOpen_compl
  have hxW : x ∈ W := mem_iInter.mpr fun d hd ↦ d.property (hOther d.val hd)
  obtain ⟨ρ,hρ,hTarget,hBall,hNorm,hInj,hLocal,hOpen⟩ :=
    exists_refinedSlit_local_radial_decomposition F α data f x hx hxV (hW.mem_nhds hxW)
  refine ⟨ρ,hρ,hTarget,hOther,hNorm,hInj,?_,hOpen⟩
  rw [← hLocal]
  ext y
  constructor
  · rintro ⟨hy,hyB⟩
    obtain ⟨d,hd⟩ := mem_iUnion.mp hy
    have hSel : d ∈ range lift := by
      by_contra hn
      exact (mem_iInter.mp (hBall hyB) ⟨d,hn⟩) hd
    obtain ⟨k,rfl⟩ := hSel
    exact ⟨mem_iUnion.mpr ⟨k,hd⟩,hyB⟩
  · rintro ⟨hy,hyB⟩
    obtain ⟨d,hd⟩ := mem_iUnion.mp hy
    exact ⟨mem_iUnion.mpr ⟨lift d,hd⟩,hyB⟩

end Refined

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

module

public import LeanGeometry.Ilmanen1995.MaterialCommonSlitSubdivision
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! # Actual outgoing rays near a vertex of a finite straight slit graph -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped Topology

/-- Read the initial or final point of a straight edge in its actual
orientation. The endpoint index is kept apart from the material point. -/
@[expose] public def straightSegmentEndpoint {ι V : Type*}
    (u v : ι → V) (d : ι × Bool) : V :=
  if d.2 then v d.1 else u d.1

/-- The unit outgoing direction of an endpoint in a straight material
coordinate chart. -/
@[expose] public noncomputable def straightSegmentOutgoingUnitRay {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u v : ι → V) (x : V) (d : ι × Bool) : V :=
  let w := straightSegmentEndpoint u v (slitDartReverse ι d) - x
  ‖w‖⁻¹ • w

section StraightRay

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {u v : ι → V} {x : V}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem opposite_endpoint_ne (hne : ∀ i, u i ≠ v i)
    (d : ι × Bool) (hd : straightSegmentEndpoint u v d = x) :
    straightSegmentEndpoint u v (slitDartReverse ι d) ≠ x := by
  rcases d with ⟨i,b⟩
  cases b
  · exact fun h ↦ hne i (hd.trans h.symm)
  · exact fun h ↦ hne i (h.trans hd.symm)

private theorem segment_at_endpoint (d : ι × Bool) (hd : straightSegmentEndpoint u v d = x) :
    segment ℝ (u d.1) (v d.1) =
      segment ℝ x (straightSegmentEndpoint u v (slitDartReverse ι d)) := by
  rcases d with ⟨i,b⟩
  cases b
  · change u i = x at hd
    rw [← hd]
    rfl
  · change v i = x at hd
    rw [← hd]
    exact segment_symm ℝ _ _

private theorem openSegment_at_endpoint (d : ι × Bool) (hd : straightSegmentEndpoint u v d = x) :
    openSegment ℝ (u d.1) (v d.1) =
      openSegment ℝ x (straightSegmentEndpoint u v (slitDartReverse ι d)) := by
  rcases d with ⟨i,b⟩
  cases b
  · change u i = x at hd
    rw [← hd]
    rfl
  · change v i = x at hd
    rw [← hd]
    exact openSegment_symm ℝ _ _

omit [NormedSpace ℝ V] in
private theorem ray_length_pos (hne : ∀ i, u i ≠ v i)
    (d : ι × Bool) (hd : straightSegmentEndpoint u v d = x) :
    0 < ‖straightSegmentEndpoint u v (slitDartReverse ι d)-x‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (opposite_endpoint_ne hne d hd))

/-- An actual endpoint gives a nonzero unit direction, whose positive
steps shorter than the edge lie on the original open segment. -/
public theorem straightSegmentOutgoingUnitRay_geometry (hne : ∀ i, u i ≠ v i)
    (d : ι × Bool) (hd : straightSegmentEndpoint u v d = x) :
    let L := ‖straightSegmentEndpoint u v (slitDartReverse ι d)-x‖
    let w := straightSegmentOutgoingUnitRay u v x d
    0 < L ∧ ‖w‖ = 1 ∧
      (∀ t ∈ Icc 0 L, x+t • w ∈ segment ℝ (u d.1) (v d.1)) ∧
      ∀ t ∈ Ioo 0 L, x+t • w ∈ openSegment ℝ (u d.1) (v d.1) := by
  intro L w
  let q := straightSegmentEndpoint u v (slitDartReverse ι d)
  have hL : 0 < L := ray_length_pos hne d hd
  have hNorm : ‖w‖ = 1 := by
    change ‖L⁻¹ • (q-x)‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL)]
    exact inv_mul_cancel₀ hL.ne'
  have hPara (t : ℝ) : x+t • w = lineMap x q (t/L) := by
    change x+t • (L⁻¹ • (q-x)) = _
    rw [lineMap_apply_module',smul_smul,div_eq_mul_inv,add_comm]
  refine ⟨hL,hNorm,?_,?_⟩
  · intro t ht
    rw [segment_at_endpoint d hd,hPara]
    exact lineMap_mem_segment ℝ _ _
      ⟨div_nonneg ht.1 hL.le,(div_le_one hL).mpr ht.2⟩
  · intro t ht
    rw [openSegment_at_endpoint d hd,hPara]
    exact lineMap_mem_openSegment ℝ _ _
      ⟨div_pos ht.1 hL,(div_lt_one hL).mpr ht.2⟩

private theorem straight_segment_eq_radial_ray (hne : ∀ i, u i ≠ v i)
    (d : ι × Bool) (hd : straightSegmentEndpoint u v d = x) :
    let L := ‖straightSegmentEndpoint u v (slitDartReverse ι d)-x‖
    segment ℝ (u d.1) (v d.1) =
      (fun t : ℝ ↦ x+t • straightSegmentOutgoingUnitRay u v x d) '' Icc 0 L := by
  intro L
  let q := straightSegmentEndpoint u v (slitDartReverse ι d)
  have hGeo := straightSegmentOutgoingUnitRay_geometry hne d hd
  have hL : 0 < L := hGeo.1
  refine subset_antisymm ?_ ?_
  · rw [segment_at_endpoint d hd,segment_eq_image_lineMap]
    rintro _ ⟨s,hs,rfl⟩
    have hB : s*L ∈ Icc (0 : ℝ) L :=
      ⟨mul_nonneg hs.1 hL.le,by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2 hL.le⟩
    refine ⟨s*L,hB,?_⟩
    change x+(s*L) • (L⁻¹ • (q-x)) = lineMap x q s
    rw [lineMap_apply_module',smul_smul,mul_assoc,mul_inv_cancel₀ hL.ne',mul_one,add_comm]
  · rintro _ ⟨t,ht,rfl⟩
    exact hGeo.2.2.1 t ht

private theorem outward_ray_dist (hne : ∀ i, u i ≠ v i) {d : ι × Bool}
    (hd : straightSegmentEndpoint u v d = x) {t : ℝ} (ht : 0 ≤ t) :
    dist (x+t • straightSegmentOutgoingUnitRay u v x d) x = t := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,
    (straightSegmentOutgoingUnitRay_geometry hne d hd).2.1,mul_one]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem endpoint_index_injective (hne : ∀ i, u i ≠ v i) :
    Injective (fun d : {d : ι × Bool // straightSegmentEndpoint u v d = x} ↦ d.val.1) := by
  rintro ⟨⟨i,s⟩,hs⟩ ⟨⟨j,t⟩,ht⟩ h
  change i = j at h
  subst j
  apply Subtype.ext
  cases s <;> cases t
  · rfl
  · exact (hne i (hs.trans ht.symm)).elim
  · exact (hne i (ht.trans hs.symm)).elim
  · rfl

/-- Distinct outgoing endpoint copies of the refined straight edges
have distinct directions. Equal directions would force a positive
length overlap with the interior of one edge. -/
public theorem straightSegmentOutgoingUnitRay_injective
    (hne : ∀ i, u i ≠ v i)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (openSegment ℝ (u i) (v i)) (segment ℝ (u j) (v j))) :
    Injective (fun d : {d : ι × Bool // straightSegmentEndpoint u v d = x} ↦
      straightSegmentOutgoingUnitRay u v x d.val) := by
  intro d e h
  by_contra hde
  have hij : d.val.1 ≠ e.val.1 := fun hv ↦ hde (endpoint_index_injective hne hv)
  let Ld := ‖straightSegmentEndpoint u v (slitDartReverse ι d.val)-x‖
  let Le := ‖straightSegmentEndpoint u v (slitDartReverse ι e.val)-x‖
  have hd : 0 < Ld := ray_length_pos hne d.val d.property
  have he : 0 < Le := ray_length_pos hne e.val e.property
  let t := min Ld Le/2
  have ht₀ : 0 < t := half_pos (lt_min hd he)
  have ht₁ : t < Ld := (half_lt_self (lt_min hd he)).trans_le (min_le_left _ _)
  have ht₂ : t ≤ Le := (half_lt_self (lt_min hd he)).le.trans (min_le_right _ _)
  change straightSegmentOutgoingUnitRay u v x d.val = straightSegmentOutgoingUnitRay u v x e.val at h
  exact disjoint_left.mp (hDisjoint d.val.1 e.val.1 hij)
    ((straightSegmentOutgoingUnitRay_geometry hne d.val d.property).2.2.2 t ⟨ht₀,ht₁⟩)
    (h.symm ▸ (straightSegmentOutgoingUnitRay_geometry hne e.val e.property).2.2.1 t ⟨ht₀.le,ht₂⟩)

/-- At a marked vertex the actual straight graph agrees on a sufficiently
small ball with the radial union of all incident endpoint copies.
All unrelated closed edges are excluded by one finite neighborhood
choice. Every nonzero radial point is on its own open material edge. -/
public theorem exists_straightEdge_local_radial_decomposition [Finite ι]
    (hne : ∀ i, u i ≠ v i)
    (hMarked : ∀ i, x ∉ openSegment ℝ (u i) (v i))
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (openSegment ℝ (u i) (v i)) (segment ℝ (u j) (v j)))
    {W : Set V} (hW : W ∈ nhds x) :
    let D := {d : ι × Bool // straightSegmentEndpoint u v d = x}
    let ray (d : D) := straightSegmentOutgoingUnitRay u v x d.val
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x ρ ⊆ W ∧
      (∀ d : D, ‖ray d‖ = 1) ∧ Injective ray ∧
      (((⋃ i, segment ℝ (u i) (v i)) ∩ Metric.ball x ρ) =
        ⋃ d : D, (fun t : ℝ ↦ x+t • ray d) '' Ico 0 ρ) ∧
      ∀ d : D, ∀ t ∈ Ioo 0 ρ, x+t • ray d ∈ openSegment ℝ (u d.val.1) (v d.val.1) := by
  classical
  intro D ray
  have hAvoid (i : ι) : ∀ᶠ y in nhds x, y ∈ segment ℝ (u i) (v i) → x ∈ segment ℝ (u i) (v i) := by
    by_cases h : x ∈ segment ℝ (u i) (v i)
    · exact Eventually.of_forall fun _ _ ↦ h
    · have hClose : IsClosed (segment ℝ (u i) (v i)) := by
        rw [segment_eq_image_lineMap]
        exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
      have hN : ∀ᶠ y in nhds x, y ∉ segment ℝ (u i) (v i) :=
        hClose.isOpen_compl.mem_nhds h
      exact hN.mono fun _ hy hy' ↦ (hy hy').elim
  let L (d : D) := ‖straightSegmentEndpoint u v (slitDartReverse ι d.val)-x‖
  have hL (d : D) : 0 < L d := ray_length_pos hne d.val d.property
  have hSmall (d : D) : ∀ᶠ y in nhds x, dist y x < L d :=
    Metric.ball_mem_nhds _ (hL d)
  have hh : {y : V | y ∈ W ∧
      (∀ i, y ∈ segment ℝ (u i) (v i) → x ∈ segment ℝ (u i) (v i)) ∧
      (∀ d : D, dist y x < L d)} ∈ nhds x := by
    have hW' : ∀ᶠ y in nhds x, y ∈ W := hW
    exact hW'.and ((eventually_all.mpr hAvoid).and (eventually_all.mpr hSmall))
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨ρ,hρ,fun _ hy ↦ (hball hy).1,?_,straightSegmentOutgoingUnitRay_injective hne hDisjoint,?_,?_⟩
  · intro d
    exact (straightSegmentOutgoingUnitRay_geometry hne d.val d.property).2.1
  · ext y
    constructor
    · rintro ⟨hy,hyBall⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      have hx : x ∈ segment ℝ (u i) (v i) := (hball hyBall).2.1 i hi
      obtain ⟨s,hs,hsx⟩ := (segment_eq_image_lineMap ℝ _ _).subset hx
      have hEnd : ∃ d : Bool, straightSegmentEndpoint u v (i,d) = x := by
        by_cases h0 : s = 0
        · exact ⟨false,(lineMap_apply_zero _ _).symm.trans (h0 ▸ hsx)⟩
        by_cases h1 : s = 1
        · exact ⟨true,(lineMap_apply_one _ _).symm.trans (h1 ▸ hsx)⟩
        have hsOpen : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm h0),lt_of_le_of_ne hs.2 h1⟩
        exact (hMarked i (hsx ▸ lineMap_mem_openSegment ℝ _ _ hsOpen)).elim
      obtain ⟨s,hs⟩ := hEnd
      let d : D := ⟨(i,s),hs⟩
      have hi' : y ∈ (fun t : ℝ ↦ x+t • ray d) '' Icc 0 (L d) :=
        straight_segment_eq_radial_ray hne d.val d.property ▸ hi
      obtain ⟨t,ht,hEq⟩ := hi'
      have ht' : t < ρ := by
        have hN := outward_ray_dist hne d.property ht.1
        change x+t • straightSegmentOutgoingUnitRay u v x d.val = y at hEq
        rw [hEq] at hN
        exact hN ▸ Metric.mem_ball.mp hyBall
      exact mem_iUnion.mpr ⟨d,t,⟨ht.1,ht'⟩,hEq⟩
    · intro hy
      obtain ⟨d,t,ht,rfl⟩ := mem_iUnion.mp hy
      have hb : x+t • ray d ∈ Metric.ball x ρ := by
        change dist (x+t • straightSegmentOutgoingUnitRay u v x d.val) x < ρ
        rw [outward_ray_dist hne d.property ht.1]
        exact ht.2
      have ht' : t < L d := (outward_ray_dist hne d.property ht.1) ▸ (hball hb).2.2 d
      exact ⟨mem_iUnion.mpr ⟨d.val.1,
        (straightSegmentOutgoingUnitRay_geometry hne d.val d.property).2.2.1 t ⟨ht.1,ht'.le⟩⟩,hb⟩
  · intro d t ht
    have hb : x+t • ray d ∈ Metric.ball x ρ := by
      change dist (x+t • straightSegmentOutgoingUnitRay u v x d.val) x < ρ
      rw [outward_ray_dist hne d.property ht.1.le]
      exact ht.2
    have ht' : t < L d := (outward_ray_dist hne d.property ht.1.le) ▸ (hball hb).2.2 d
    exact (straightSegmentOutgoingUnitRay_geometry hne d.val d.property).2.2.2 t ⟨ht.1,ht'⟩

end StraightRay

end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.Ilmanen1995.MixedPeriodicFaceWalks

/-! # Inset segments for distinct visits to a crossing

An inset segment in each quadrant joins the two sides of a smaller square. The two
shifts from the original rays are inward, so even adjacent visits have disjoint
endpoints. The construction takes place in the material crossing chart.
-/

namespace LeanGeometry.Ilmanen1995

open Set Topology
open scoped Topology

local notation "Plane" => ℝ × ℝ

private def signedCoordinate (positive : Bool) (u : ℝ) : ℝ :=
  if positive then u else -u

private theorem abs_signedCoordinate (s : Bool) {u : ℝ} (hu : 0 ≤ u) :
    |signedCoordinate s u| = u := by
  cases s <;> simp [signedCoordinate, abs_of_nonneg hu]

private theorem signedCoordinate_injective (s : Bool) : Function.Injective (signedCoordinate s) := by
  cases s <;> simp [signedCoordinate, Function.Injective]

private theorem signedCoordinate_mem_half (s : Bool) {R u : ℝ} (hu : 0 < u) (hR : u < R) :
    signedCoordinate s u ∈ crossingOpenHalf R s := by
  cases s
  · simp only [signedCoordinate, crossingOpenHalf, Bool.false_eq_true, ↓reduceIte, mem_Ioo]
    exact ⟨neg_lt_neg hR, neg_lt_zero.mpr hu⟩
  · simpa [signedCoordinate, crossingOpenHalf] using And.intro hu hR

private theorem crossingOpenHalf_disjoint_of_ne {R : ℝ} {s s' : Bool} (hne : s ≠ s') :
    Disjoint (crossingOpenHalf R s) (crossingOpenHalf R s') := by
  rw [Set.disjoint_left]
  intro x hx hy
  cases s <;> cases s'
  · exact hne rfl
  · exact (show x < 0 from hx.2).not_gt hy.1
  · exact (show x < 0 from hy.2).not_gt hx.1
  · exact hne rfl

/-- The segment for a corner visit, at square radius `r`, with displacement
`δ` from the original rays at its endpoints. The quadrant lists the signs
of its first and second coordinates. -/
public def crossingTrimPoint (r δ : ℝ) (q : Bool × Bool) (t : ℝ) : Plane :=
  (signedCoordinate q.1 (r - (r - δ) * t), signedCoordinate q.2 (δ + (r - δ) * t))

private theorem crossingTrimPoint_continuous (r δ : ℝ) (q : Bool × Bool) :
    Continuous (crossingTrimPoint r δ q) := by
  rcases q with ⟨s,s'⟩
  cases s <;> cases s' <;> unfold crossingTrimPoint signedCoordinate <;> simp <;> exact ⟨by fun_prop, by fun_prop⟩

private theorem crossingTrimPoint_injective {r δ : ℝ} (hδr : δ < r) (q : Bool × Bool) :
    Function.Injective (crossingTrimPoint r δ q) := by
  intro t u h
  have h₁ := signedCoordinate_injective q.1 (congrArg Prod.fst h)
  have heq : (r - δ) * t = (r - δ) * u := by
    change r - (r - δ) * t = r - (r - δ) * u at h₁
    linarith
  exact mul_left_cancel₀ (sub_ne_zero.mpr hδr.ne') heq

/-- A corner segment stays in its own open chart quadrant. It reaches the
radius-`r` square in the first coordinate only at the initial endpoint,
and in the second coordinate only at the terminal endpoint. -/
public theorem crossingTrimPoint_geometry {R r δ t : ℝ} (hδ : 0 < δ) (hδr : δ < r)
    (hrR : r < R) (q : Bool × Bool) (ht : t ∈ Icc (0 : ℝ) 1) :
    crossingTrimPoint r δ q t ∈ crossingOpenHalf R q.1 ×ˢ crossingOpenHalf R q.2 ∧
    crossingTrimPoint r δ q t ∈ Icc (-r) r ×ˢ Icc (-r) r ∧
    (|(crossingTrimPoint r δ q t).1| = r ↔ t = 0) ∧
    (|(crossingTrimPoint r δ q t).2| = r ↔ t = 1) := by
  have hn : 0 < r - δ := sub_pos.mpr hδr
  have hm0 := mul_nonneg hn.le ht.1
  have hm1 := mul_le_mul_of_nonneg_left ht.2 hn.le
  rw [mul_one] at hm1
  have hx0 : 0 < r - (r - δ) * t := by linarith
  have hy0 : 0 < δ + (r - δ) * t := by linarith
  have hx1 : r - (r - δ) * t ≤ r := by linarith
  have hy1 : δ + (r - δ) * t ≤ r := by linarith
  have hx : |(crossingTrimPoint r δ q t).1| = r - (r - δ) * t :=
    abs_signedCoordinate q.1 hx0.le
  have hy : |(crossingTrimPoint r δ q t).2| = δ + (r - δ) * t :=
    abs_signedCoordinate q.2 hy0.le
  refine ⟨⟨signedCoordinate_mem_half q.1 hx0 (hx1.trans_lt hrR),
    signedCoordinate_mem_half q.2 hy0 (hy1.trans_lt hrR)⟩,
    ⟨abs_le.mp (hx.trans_le hx1), abs_le.mp (hy.trans_le hy1)⟩, ?_, ?_⟩
  · rw [hx, sub_eq_self, mul_eq_zero]
    simp [hn.ne']
  · rw [hy]
    constructor
    · intro h
      have ht' : (r - δ) * t = (r - δ) * 1 := by linarith
      exact mul_left_cancel₀ hn.ne' ht'
    · rintro rfl
      ring

private theorem crossingOpenHalf_subset_Ioo {R : ℝ} (hR : 0 < R) {s : Bool} :
    crossingOpenHalf R s ⊆ Ioo (-R) R := by
  intro x hx
  cases s
  · exact ⟨hx.1,hx.2.trans hR⟩
  · exact ⟨(neg_lt_zero.mpr hR).trans hx.1,hx.2⟩

private theorem crossingSectors_disjoint {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) {R : ℝ} (hR : 0 < R)
    (hTarget : Ioo (-R) R ×ˢ Ioo (-R) R ⊆ e.target) :
    Pairwise (fun q q' : Bool × Bool ↦
      Disjoint (crossingChartSector e R q.1 q.2) (crossingChartSector e R q'.1 q'.2)) := by
  intro q q' hne
  rw [Set.disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ ⟨z',hz',heq⟩
  have hzT := hTarget (Set.prod_mono (crossingOpenHalf_subset_Ioo hR)
    (crossingOpenHalf_subset_Ioo hR) hz)
  have hz'T := hTarget (Set.prod_mono (crossingOpenHalf_subset_Ioo hR)
    (crossingOpenHalf_subset_Ioo hR) hz')
  have hzz := e.symm.injOn hz'T hzT heq
  subst z'
  by_cases h₁ : q.1 = q'.1
  · have h₂ : q.2 ≠ q'.2 := fun h ↦ hne (Prod.ext h₁ h)
    exact Set.disjoint_left.mp (crossingOpenHalf_disjoint_of_ne h₂) hz.2 hz'.2
  · exact Set.disjoint_left.mp (crossingOpenHalf_disjoint_of_ne h₁) hz.1 hz'.1

private theorem crossingChartRay_after_injective :
    Function.Injective (fun u : Bool × Bool ↦
      crossingChartRayQuadrant u (crossingChartRayAfter u)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | cases h

/-- Every visit is realized by an embedded inset segment in its own
material quadrant. Distinct visits at the same crossing have disjoint
closed images, even when they bound the same connected face. -/
public theorem crossingChart_trim_visits {D M : Type*} [TopologicalSpace M] [T2Space M]
    (ray : D ≃ Bool × Bool) (e : OpenPartialHomeomorph M Plane) {R r δ : ℝ}
    (hδ : 0 < δ) (hδr : δ < r) (hrR : r < R)
    (hTarget : Ioo (-R) R ×ˢ Ioo (-R) R ⊆ e.target) :
    let q := fun d : D ↦ crossingChartRayQuadrant (ray d) (crossingChartRayAfter (ray d))
    let A := fun d (t : Icc (0 : ℝ) 1) ↦ e.symm (crossingTrimPoint r δ (q d) t.val)
    (∀ d, IsClosedEmbedding (A d) ∧ range (A d) ⊆ crossingChartSector e R (q d).1 (q d).2) ∧
    Pairwise (fun d d' ↦ Disjoint (range (A d)) (range (A d'))) := by
  intro q A
  have hR := ((hδ.trans hδr).trans hrR)
  have hQuad (d : D) (t : Icc (0 : ℝ) 1) :
      crossingTrimPoint r δ (q d) t.val ∈ crossingOpenHalf R (q d).1 ×ˢ crossingOpenHalf R (q d).2 :=
    (crossingTrimPoint_geometry hδ hδr hrR (q d) t.property).1
  have hMap (d : D) (t : Icc (0 : ℝ) 1) : crossingTrimPoint r δ (q d) t.val ∈ e.target :=
    hTarget (Set.prod_mono (crossingOpenHalf_subset_Ioo hR)
      (crossingOpenHalf_subset_Ioo hR) (hQuad d t))
  have hRange (d : D) : range (A d) ⊆ crossingChartSector e R (q d).1 (q d).2 := by
    rintro _ ⟨t,rfl⟩
    exact mem_image_of_mem _ (hQuad d t)
  refine ⟨fun d ↦ ⟨?_,hRange d⟩, ?_⟩
  · let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hCont := e.continuousOn_symm.comp_continuous
      ((crossingTrimPoint_continuous r δ (q d)).comp continuous_subtype_val) (hMap d)
    exact hCont.isClosedEmbedding (fun t u h ↦ Subtype.ext
      (crossingTrimPoint_injective hδr (q d) (e.symm.injOn (hMap d t) (hMap d u) h)))
  · intro d d' hne
    have hq : q d ≠ q d' := (crossingChartRay_after_injective.comp ray.injective).ne hne
    exact (crossingSectors_disjoint e hR hTarget hq).mono (hRange d) (hRange d')

/-- Push the point of longitudinal chart coordinate `r` on a ray
a distance `δ` towards the given side, in the transverse coordinate. -/
public def crossingOffsetRayPoint (r δ : ℝ) (u : Bool × Bool) (side : Bool) : Plane :=
  crossingChartAxisPoint u.1 (signedCoordinate u.2 r) +
    crossingChartAxisPoint (!u.1) (signedCoordinate side δ)

/-- The inset segment meets the side-offset versions of exactly the two
rays of the visit. If the initial ray is vertical, the parametrization
of the segment is reversed to go from that ray to its positive successor. -/
public theorem crossingTrimPoint_ray_endpoints (r δ : ℝ) (u : Bool × Bool) :
    let q := crossingChartRayQuadrant u (crossingChartRayAfter u)
    let v := crossingChartRayRotate u
    crossingTrimPoint r δ q (if u.1 then 1 else 0) =
      crossingOffsetRayPoint r δ u (crossingChartRayAfter u) ∧
    crossingTrimPoint r δ q (if u.1 then 0 else 1) =
      crossingOffsetRayPoint r δ v (!(crossingChartRayAfter v)) := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [crossingTrimPoint, crossingOffsetRayPoint, crossingChartAxisPoint,
      crossingChartRayQuadrant, crossingChartRayAfter, crossingChartRayRotate, signedCoordinate]

/-- Given any material neighborhood of the crossing, the whole closed
inset segments can be chosen inside that neighborhood simultaneously. -/
public theorem exists_crossingChart_trim_in_neighborhood {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) {R : ℝ} (hR : 0 < R)
    (hTarget : Ioo (-R) R ×ˢ Ioo (-R) R ⊆ e.target)
    {W : Set M} (hW : W ∈ 𝓝 (e.symm (0,0))) :
    ∃ r, 0 < r ∧ r < R ∧ ∀ (δ : ℝ), 0 < δ → δ < r → ∀ (q : Bool × Bool)
      (t : Icc (0 : ℝ) 1), e.symm (crossingTrimPoint r δ q t.val) ∈ W := by
  have h0 := hTarget (show ((0,0) : Plane) ∈ Ioo (-R) R ×ˢ Ioo (-R) R from
    ⟨⟨neg_lt_zero.mpr hR,hR⟩, ⟨neg_lt_zero.mpr hR,hR⟩⟩)
  have hN := (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds h0)).preimage_mem_nhds hW
  obtain ⟨a,ha,hBall⟩ := Metric.mem_nhds_iff.mp hN
  let r := min (R / 2) (a / 2)
  have hr : 0 < r := lt_min (half_pos hR) (half_pos ha)
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hra : r < a := (min_le_right _ _).trans_lt (half_lt_self ha)
  refine ⟨r,hr,hrR,fun δ hδ hδr q t ↦ hBall ?_⟩
  have hz := (crossingTrimPoint_geometry hδ hδr hrR q t.property).2.1
  apply Metric.mem_ball.mpr
  rw [Prod.dist_eq]
  apply lt_of_le_of_lt _ hra
  apply max_le
  · simpa [Real.dist_eq] using abs_le.mpr hz.1
  · simpa [Real.dist_eq] using abs_le.mpr hz.2

/-- For the actual physical side of a graph edge at the crossing, the
inset segment lies in its incident material face. Distinct visits give
disjoint segments even if incidence assigns them to the same face. -/
public theorem MaterialGraphCrossingChart.trim_face_visits
    {ι D M : Type*} [TopologicalSpace M] [T2Space M]
    {B : ι → Set M} {S : Set M} {Q : ι → Bool → Set M} {center : M} {owner : Bool → ι}
    (chart : MaterialGraphCrossingChart B S Q center owner) (ray : D ≃ Bool × Bool)
    {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (hrR : r < chart.radius)
    (I : D → Set M)
    (hRays : ∀ d, ∃ u ∈ crossingOpenHalf chart.radius (ray d).2,
      chart.chart.symm (crossingChartAxisPoint (ray d).1 u) ∈ I d)
    (seed : M) :
    let C := connectedComponentIn S seed
    let q := fun d : D ↦ crossingChartRayQuadrant (ray d) (crossingChartRayAfter (ray d))
    let A := fun d (t : Icc (0 : ℝ) 1) ↦ chart.chart.symm (crossingTrimPoint r δ (q d) t.val)
    let side := fun d : D ↦ Q (owner (ray d).1) (crossingChartRayAfter (ray d))
    (∀ d, IsClosedEmbedding (A d) ∧
      (((I d ∩ closure (C ∩ side d)).Nonempty → I d ⊆ closure (C ∩ side d)) →
        (I d ∩ closure (C ∩ side d)).Nonempty → range (A d) ⊆ C)) ∧
    Pairwise (fun d d' ↦ Disjoint (range (A d)) (range (A d'))) := by
  intro C q A side
  obtain ⟨hEach,hDisj⟩ :=
    crossingChart_trim_visits ray chart.chart hδ hδr hrR chart.target_eq.symm.subset
  refine ⟨fun d ↦ ?_, hDisj⟩
  refine ⟨(hEach d).1, fun hProp hInc ↦ (hEach d).2.trans ?_⟩
  have h := crossingChartRay_edge_incidence_iff chart.chart chart.radius_pos
    chart.target_eq.symm.subset S chart.complement (Q ∘ owner) chart.side seed (I d)
    (ray d) (crossingChartRayAfter (ray d)) (hRays d)
  exact (h hProp).mp hInc

/-- Shrink the squares around a finite set of actual material vertices
so that all inset visit segments are pairwise disjoint. The separation at
a single vertex holds independently of separation between vertices. -/
public theorem exists_pairwise_disjoint_crossingChart_trim_visits
    {M : Type*} [TopologicalSpace M] [T2Space M] {V : Set M} (hV : V.Finite)
    {D : V → Type*} (ray : ∀ v, D v ≃ Bool × Bool)
    (e : V → OpenPartialHomeomorph M Plane) (R : V → ℝ)
    (hR : ∀ v, 0 < R v)
    (hCenter : ∀ v, (e v).symm (0, 0) = v.val)
    (hTarget : ∀ v, Ioo (-R v) (R v) ×ˢ Ioo (-R v) (R v) ⊆ (e v).target) :
    ∃ r : V → ℝ, (∀ v, 0 < r v ∧ r v < R v) ∧
      ∀ (δ : V → ℝ), (∀ v, 0 < δ v ∧ δ v < r v) →
        let q := fun (d : Σ v, D v) ↦
          crossingChartRayQuadrant (ray d.1 d.2) (crossingChartRayAfter (ray d.1 d.2))
        let A := fun (d : Σ v, D v) (t : Icc (0 : ℝ) 1) ↦
          (e d.1).symm (crossingTrimPoint (r d.1) (δ d.1) (q d) t.val)
        (∀ d, IsClosedEmbedding (A d)) ∧
          Pairwise (fun d d' ↦ Disjoint (range (A d)) (range (A d'))) := by
  classical
  obtain ⟨U,hU,hDisj⟩ := hV.t2_separation
  have hW (v : V) : U v.val ∈ 𝓝 ((e v).symm (0,0)) := by
    rw [hCenter v]
    exact (hU v.val).2.mem_nhds (hU v.val).1
  choose r hr hrR hStay using fun v : V ↦
    exists_crossingChart_trim_in_neighborhood (e v) (hR v) (hTarget v) (hW v)
  refine ⟨r,fun v ↦ ⟨hr v,hrR v⟩,fun δ hδ ↦ ?_⟩
  intro q A
  have hTrim (v : V) :=
    crossingChart_trim_visits (ray v) (e v) (hδ v).1 (hδ v).2 (hrR v) (hTarget v)
  have hSub (d : Σ v, D v) : range (A d) ⊆ U d.1.val := by
    rintro _ ⟨t,rfl⟩
    exact hStay d.1 (δ d.1) (hδ d.1).1 (hδ d.1).2 (q d) t
  refine ⟨fun d ↦ ((hTrim d.1).1 d.2).1, ?_⟩
  rintro ⟨v,d⟩ ⟨v',d'⟩ hne
  by_cases hv : v = v'
  · subst v'
    exact (hTrim v).2 (fun heq ↦ hne (by cases heq; rfl))
  · exact (hDisj v.property v'.property (fun heq ↦ hv (Subtype.ext heq))).mono (hSub _) (hSub _)

end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.Ilmanen1995.PrescribedLevelEdgeNeighborhood

/-! # Complementary face incidence at a transverse crossing

The open sectors in a rectangular crossing chart label the connections
between physical sides of the two incoming graph rays.
-/

namespace LeanGeometry.Ilmanen1995

open Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M]

/-- The positive or negative open half of the coordinate interval of radius `r`. -/
@[expose] public def crossingOpenHalf (r : ℝ) (positive : Bool) : Set ℝ :=
  if positive then Ioo 0 r else Ioo (-r) 0

private theorem crossingOpenHalf_subset_interval {r : ℝ} (hr : 0 < r) (s : Bool) :
    crossingOpenHalf r s ⊆ Ioo (-r) r := by
  intro t ht
  cases s
  · exact ⟨ht.1, ht.2.trans hr⟩
  · exact ⟨(neg_lt_zero.mpr hr).trans ht.1, ht.2⟩

private theorem ne_zero_of_mem_crossingOpenHalf {r t : ℝ} {s : Bool}
    (ht : t ∈ crossingOpenHalf r s) : t ≠ 0 := by
  cases s
  · exact (show t < 0 from ht.2).ne
  · exact (show 0 < t from ht.1).ne'

private theorem mem_crossingOpenHalf_iff_sign {r t : ℝ} (ht : t ∈ Ioo (-r) r) (s : Bool) :
    t ∈ crossingOpenHalf r s ↔ if s then 0 < t else t < 0 := by
  cases s
  · exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht.1,h⟩⟩
  · exact ⟨fun h ↦ h.1, fun h ↦ ⟨h,ht.2⟩⟩

private theorem isConnected_crossingOpenHalf {r : ℝ} (hr : 0 < r) (s : Bool) :
    IsConnected (crossingOpenHalf r s) := by
  cases s
  · exact isConnected_Ioo (neg_lt_zero.mpr hr)
  · exact isConnected_Ioo hr

private theorem isOpen_crossingOpenHalf (r : ℝ) (s : Bool) : IsOpen (crossingOpenHalf r s) := by
  cases s <;> exact isOpen_Ioo

private theorem zero_mem_closure_crossingOpenHalf {r : ℝ} (hr : 0 < r) (s : Bool) :
    (0 : ℝ) ∈ closure (crossingOpenHalf r s) := by
  cases s
  · change 0 ∈ closure (Ioo (-r) 0)
    rw [closure_Ioo (neg_lt_zero.mpr hr).ne]
    exact ⟨(neg_lt_zero.mpr hr).le, le_rfl⟩
  · change 0 ∈ closure (Ioo 0 r)
    rw [closure_Ioo hr.ne]
    exact ⟨le_rfl, hr.le⟩

/-- A signed open sector expressed in material coordinates. The first
sign chooses one half of the first axis and the second chooses one half
of the second axis. Other sectors may belong to the same global face. -/
@[expose] public def crossingChartSector
    (e : OpenPartialHomeomorph M Plane) (r : ℝ) (a b : Bool) : Set M :=
  e.symm '' (crossingOpenHalf r a ×ˢ crossingOpenHalf r b)

private theorem sector_subset_connectedComponentIn_of_meeting
    {S A : Set M} {x y : M} (hA : IsConnected A) (hAS : A ⊆ S)
    (hyA : y ∈ A) (hy : y ∈ connectedComponentIn S x) :
    A ⊆ connectedComponentIn S x := by
  rw [connectedComponentIn_eq hy]
  exact hA.isPreconnected.subset_connectedComponentIn hyA hAS

private theorem ray_side_closure_iff_sector_subset
    (e : OpenPartialHomeomorph M Plane) {T P : Set Plane} {S Q : Set M} {z₀ : Plane}
    (hTo : IsOpen T) (hT : T ⊆ e.target) (hPT : P ⊆ T) (hPc : IsConnected P)
    (hz₀ : z₀ ∈ T) (hz₀P : z₀ ∈ closure P)
    (hPS : e.symm '' P ⊆ S) (hQ : ∀ z ∈ T, e.symm z ∈ Q ↔ z ∈ P) (x : M) :
    let C := connectedComponentIn S x
    e.symm z₀ ∈ closure (C ∩ Q) ↔ e.symm '' P ⊆ C := by
  intro C
  have hCont : ContinuousOn e.symm P := e.continuousOn_symm.mono (hPT.trans hT)
  have hImage : IsConnected (e.symm '' P) := hPc.image _ hCont
  constructor
  · intro h
    obtain ⟨_, ⟨z,hz,rfl⟩, hyC, hyQ⟩ := mem_closure_iff.mp h (e.symm '' T)
      (e.isOpen_image_symm_of_subset_target hTo hT) (mem_image_of_mem _ hz₀)
    exact sector_subset_connectedComponentIn_of_meeting hImage hPS
      (mem_image_of_mem _ ((hQ z hz).mp hyQ)) hyC
  · intro h
    have hside : e.symm '' P ⊆ C ∩ Q := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨h (mem_image_of_mem _ hz), (hQ z (hPT hz)).mpr hz⟩
    exact closure_mono hside (mem_closure_image
      (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hT hz₀))) hz₀P)

/-- The two ray incidences bounding a given quadrant are both equivalent
to the quadrant lying in the face. The graph complement in the chart is
specified by the two nonvanishing coordinates. A physical side is matched
by its coordinate sign on the chart. -/
public theorem crossing_sector_ray_incidence
    (e : OpenPartialHomeomorph M Plane) {r : ℝ} (hr : 0 < r)
    (hChart : Ioo (-r) r ×ˢ Ioo (-r) r ⊆ e.target)
    {S Qh Qv : Set M}
    (hAxes : ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r, e.symm z ∈ S ↔ z.1 ≠ 0 ∧ z.2 ≠ 0)
    (a b : Bool)
    (hHorizontal : ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r, e.symm z ∈ Qh ↔ z.2 ∈ crossingOpenHalf r b)
    (hVertical : ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r, e.symm z ∈ Qv ↔ z.1 ∈ crossingOpenHalf r a)
    (x : M) :
    let C := connectedComponentIn S x
    let A := crossingChartSector e r a b
    (∀ u ∈ crossingOpenHalf r a, e.symm (u,0) ∈ closure (C ∩ Qh) ↔ A ⊆ C) ∧
    (∀ v ∈ crossingOpenHalf r b, e.symm (0,v) ∈ closure (C ∩ Qv) ↔ A ⊆ C) := by
  intro C A
  let P := crossingOpenHalf r a ×ˢ crossingOpenHalf r b
  have ha := crossingOpenHalf_subset_interval hr a
  have hb := crossingOpenHalf_subset_interval hr b
  have hf : e.symm '' P ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hAxes z ⟨ha hz.1,hb hz.2⟩).mpr
      ⟨ne_zero_of_mem_crossingOpenHalf hz.1, ne_zero_of_mem_crossingOpenHalf hz.2⟩
  have hc : IsConnected P := (isConnected_crossingOpenHalf hr a).prod (isConnected_crossingOpenHalf hr b)
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  constructor
  · intro u hu
    let T := crossingOpenHalf r a ×ˢ Ioo (-r) r
    have hTo : IsOpen T := (isOpen_crossingOpenHalf r a).prod isOpen_Ioo
    have hT : T ⊆ e.target := (Set.prod_mono ha Subset.rfl).trans hChart
    have hP : P ⊆ T := Set.prod_mono Subset.rfl hb
    have h0P : (u,0) ∈ closure P := by
      change (u,0) ∈ closure (_ ×ˢ _)
      rw [closure_prod_eq]
      exact ⟨subset_closure hu,zero_mem_closure_crossingOpenHalf hr b⟩
    exact ray_side_closure_iff_sector_subset e hTo hT hP hc ⟨hu,h0⟩ h0P hf
      (fun z hz ↦ (hHorizontal z ⟨ha hz.1,hz.2⟩).trans ⟨fun h ↦ ⟨hz.1,h⟩, fun h ↦ h.2⟩) x
  · intro v hv
    let T := Ioo (-r) r ×ˢ crossingOpenHalf r b
    have hTo : IsOpen T := isOpen_Ioo.prod (isOpen_crossingOpenHalf r b)
    have hT : T ⊆ e.target := (Set.prod_mono Subset.rfl hb).trans hChart
    have hP : P ⊆ T := Set.prod_mono ha Subset.rfl
    have h0P : (0,v) ∈ closure P := by
      change (0,v) ∈ closure (_ ×ˢ _)
      rw [closure_prod_eq]
      exact ⟨zero_mem_closure_crossingOpenHalf hr a,subset_closure hv⟩
    exact ray_side_closure_iff_sector_subset e hTo hT hP hc ⟨h0,hv⟩ h0P hf
      (fun z hz ↦ (hVertical z ⟨hz.1,hb hz.2⟩).trans ⟨fun h ↦ ⟨h,hz.2⟩, fun h ↦ h.1⟩) x

/-- The crossing vertex is on the frontier of a face exactly when at
least one of the four actual open sectors lies in that face. The
existential sector condition permits several sectors for the same face. -/
public theorem crossing_vertex_mem_face_frontier_iff
    (e : OpenPartialHomeomorph M Plane) {r : ℝ} (hr : 0 < r)
    (hChart : Ioo (-r) r ×ˢ Ioo (-r) r ⊆ e.target) {S : Set M}
    (hAxes : ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r, e.symm z ∈ S ↔ z.1 ≠ 0 ∧ z.2 ≠ 0)
    (x : M) :
    let C := connectedComponentIn S x
    e.symm (0,0) ∈ frontier C ↔ ∃ a b, crossingChartSector e r a b ⊆ C := by
  intro C
  let R := Ioo (-r) r ×ˢ Ioo (-r) r
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  have h0R : ((0,0) : Plane) ∈ R := ⟨h0,h0⟩
  have hS : e.symm (0,0) ∉ S := fun h ↦ ((hAxes _ h0R).mp h).1 rfl
  have hW : IsOpen (e.symm '' R) :=
    e.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) hChart
  constructor
  · intro hf
    obtain ⟨_,⟨z,hz,rfl⟩,hzC⟩ := mem_closure_iff.mp hf.1 (e.symm '' R) hW (mem_image_of_mem _ h0R)
    have hne := (hAxes z hz).mp (connectedComponentIn_subset _ _ hzC)
    have pick (u : ℝ) (hu : u ∈ Ioo (-r) r) (hu₀ : u ≠ 0) : ∃ a, u ∈ crossingOpenHalf r a := by
      rcases lt_or_gt_of_ne hu₀ with hn | hp
      · exact ⟨false,hu.1,hn⟩
      · exact ⟨true,hp,hu.2⟩
    obtain ⟨a,ha⟩ := pick z.1 hz.1 hne.1
    obtain ⟨b,hb⟩ := pick z.2 hz.2 hne.2
    let P := crossingOpenHalf r a ×ˢ crossingOpenHalf r b
    let A := crossingChartSector e r a b
    have hP : P ⊆ R :=
      Set.prod_mono (crossingOpenHalf_subset_interval hr a) (crossingOpenHalf_subset_interval hr b)
    have hC : IsConnected A := ((isConnected_crossingOpenHalf hr a).prod
      (isConnected_crossingOpenHalf hr b)).image _ (e.continuousOn_symm.mono (hP.trans hChart))
    have hAS : A ⊆ S := by
      rintro _ ⟨w,hw,rfl⟩
      exact (hAxes w (hP hw)).mpr
        ⟨ne_zero_of_mem_crossingOpenHalf hw.1,ne_zero_of_mem_crossingOpenHalf hw.2⟩
    exact ⟨a,b,sector_subset_connectedComponentIn_of_meeting hC hAS
      (mem_image_of_mem _ (show z ∈ P from ⟨ha,hb⟩)) hzC⟩
  · rintro ⟨a,b,hA⟩
    have hc : e.symm (0,0) ∈ closure (crossingChartSector e r a b) := by
      apply mem_closure_image (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hChart h0R)))
      rw [closure_prod_eq]
      exact ⟨zero_mem_closure_crossingOpenHalf hr a, zero_mem_closure_crossingOpenHalf hr b⟩
    exact ⟨closure_mono hA hc,fun h ↦ hS (connectedComponentIn_subset _ _ (interior_subset h))⟩

/-- Two adjacent edge sides have the same incidence with a face when
their ray representatives border the same chart quadrant. The two
propagation premises are the whole-edge conclusions furnished for
circle edges and prescribed regular-level edges. -/
public theorem adjacent_edge_incidence_iff_of_crossing_chart
    (e : OpenPartialHomeomorph M Plane) {r : ℝ} (hr : 0 < r)
    (hChart : Ioo (-r) r ×ˢ Ioo (-r) r ⊆ e.target)
    {S Qh Qv Ih Iv : Set M}
    (hAxes : ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r, e.symm z ∈ S ↔ z.1 ≠ 0 ∧ z.2 ≠ 0)
    (a b : Bool)
    (hHorizontal : ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r, e.symm z ∈ Qh ↔ z.2 ∈ crossingOpenHalf r b)
    (hVertical : ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r, e.symm z ∈ Qv ↔ z.1 ∈ crossingOpenHalf r a)
    {u v : ℝ} (hu : u ∈ crossingOpenHalf r a) (hv : v ∈ crossingOpenHalf r b)
    (hRayH : e.symm (u,0) ∈ Ih) (hRayV : e.symm (0,v) ∈ Iv) (x : M) :
    let C := connectedComponentIn S x
    ((Ih ∩ closure (C ∩ Qh)).Nonempty → Ih ⊆ closure (C ∩ Qh)) →
    ((Iv ∩ closure (C ∩ Qv)).Nonempty → Iv ⊆ closure (C ∩ Qv)) →
    ((Ih ∩ closure (C ∩ Qh)).Nonempty ↔ (Iv ∩ closure (C ∩ Qv)).Nonempty) := by
  intro C hPropH hPropV
  obtain ⟨hh,hv'⟩ := crossing_sector_ray_incidence e hr hChart hAxes a b hHorizontal hVertical x
  have hRay := (hh u hu).trans (hv' v hv).symm
  exact ⟨fun h ↦ ⟨_,hRayV,hRay.mp (hPropH h hRayH)⟩,
    fun h ↦ ⟨_,hRayH,hRay.mpr (hPropV h hRayV)⟩⟩

private theorem mem_circle_carrier_iff_radius
    (d : OpenPartialHomeomorph M ℂ) {c : ℂ} {r : ℝ} (hSphere : Metric.sphere c r ⊆ d.target)
    {y : M} (hy : y ∈ d.source) :
    y ∈ coordinateCircleCarrier d c r ↔ dist (d y) c = r := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    simpa only [d.right_inv (hSphere hz)] using (Metric.mem_sphere.mp hz)
  · intro h
    exact ⟨d y,Metric.mem_sphere.mpr h,d.left_inv hy⟩

private theorem mem_circle_side_iff_crossingOpenHalf
    (d : OpenPartialHomeomorph M ℂ) {c : ℂ} {r R : ℝ} (hr : 0 < r)
    {y : M} (hy : y ∈ d.source) {t : ℝ} (ht : t ∈ Ioo (-R) R)
    (htEq : t = dist (d y) c ^ 2 - r ^ 2) (s : Bool) :
    y ∈ coordinateCircleSide d c r s ↔ t ∈ crossingOpenHalf R s := by
  rw [mem_crossingOpenHalf_iff_sign ht]
  cases s
  · rw [htEq, sub_lt_zero, sq_lt_sq₀ dist_nonneg hr.le]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hy,h⟩⟩
  · rw [htEq, sub_pos, sq_lt_sq₀ hr.le dist_nonneg]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hy,h⟩⟩

/-- At a prescribed-level and circle crossing, the actual mixed face
assigns the same incidence to the adjacent physical sides selected by a
quadrant. The chart coordinates are the signed level and squared-radius
offsets. The radius labels and the prescribed-level labels therefore
agree with the chart signs without relabelling either edge. -/
public theorem mixed_corner_sector_edge_incidence [T2Space M]
    {ι : Type*} [Finite ι] (d : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ j, 0 < r j) (hSphere : ∀ j, Metric.sphere (c j) (r j) ⊆ (d j).target)
    {U : Set M} (hU : IsOpen U) (f : M → ℝ) (hf : Continuous f) {t : ℝ} (i : ι)
    (e : OpenPartialHomeomorph M Plane) {R : ℝ} (hR : 0 < R)
    (hChart : Ioo (-R) R ×ˢ Ioo (-R) R ⊆ e.target)
    (hChartSource : ∀ z ∈ Ioo (-R) R ×ˢ Ioo (-R) R, e.symm z ∈ U ∩ (d i).source)
    (hChartOther : ∀ z ∈ Ioo (-R) R ×ˢ Ioo (-R) R, ∀ j, j ≠ i →
      e.symm z ∉ coordinateCircleCarrier (d j) (c j) (r j))
    (hChartCoord : ∀ z ∈ Ioo (-R) R ×ˢ Ioo (-R) R,
      z.1 = f (e.symm z) - t ∧ z.2 = dist (d i (e.symm z)) (c i) ^ 2 - r i ^ 2)
    {γc γl : ℝ → M} (hγc : Continuous γc) (hγl : Continuous γl) {lc uc ll ul : ℝ}
    (hc : lc < uc) (hl : ll < ul)
    (hCircle : ∀ y ∈ γc '' Ioo lc uc, (y ∈ U ∧ f y ≠ t) ∧
      y ∈ coordinateCircleCarrier (d i) (c i) (r i) ∧
      ∀ j, j ≠ i → y ∉ coordinateCircleCarrier (d j) (c j) (r j))
    (hLevel : ∀ y ∈ γl '' Ioo ll ul, y ∈ U ∧ f y = t ∧
      ∀ j, y ∉ coordinateCircleCarrier (d j) (c j) (r j))
    (hReg : ∀ y ∈ γl '' Ioo ll ul, ∃ k : OpenPartialHomeomorph M Plane,
      y ∈ k.source ∧ ContDiffOn ℝ 1 (f ∘ k.symm) k.target ∧
        fderiv ℝ (f ∘ k.symm) (k y) ≠ 0)
    (a b : Bool) {u v : ℝ} (hu : u ∈ crossingOpenHalf R a) (hv : v ∈ crossingOpenHalf R b)
    (hRayH : e.symm (u,0) ∈ γc '' Ioo lc uc) (hRayV : e.symm (0,v) ∈ γl '' Ioo ll ul) (x : M) :
    let G := {y | f y = t} ∪ ⋃ j, coordinateCircleCarrier (d j) (c j) (r j)
    let C := connectedComponentIn (U \ G) x
    let Ql : Set M := if a then {y | t < f y} else {y | f y < t}
    let Qc := coordinateCircleSide (d i) (c i) (r i) b
    ((γc '' Ioo lc uc) ∩ closure (C ∩ Qc)).Nonempty ↔
      ((γl '' Ioo ll ul) ∩ closure (C ∩ Ql)).Nonempty := by
  intro G C Ql Qc
  have hAxis (z : Plane) (hz : z ∈ Ioo (-R) R ×ˢ Ioo (-R) R) :
      e.symm z ∈ U \ G ↔ z.1 ≠ 0 ∧ z.2 ≠ 0 := by
    have hCirc : e.symm z ∈ coordinateCircleCarrier (d i) (c i) (r i) ↔ z.2 = 0 := by
      rw [(hChartCoord z hz).2, sub_eq_zero, sq_eq_sq₀ dist_nonneg (hr i).le]
      exact mem_circle_carrier_iff_radius (d i) (hSphere i) (hChartSource z hz).2
    have hLevel' : f (e.symm z) = t ↔ z.1 = 0 := by
      rw [(hChartCoord z hz).1, sub_eq_zero]
    have hGraph : e.symm z ∈ G ↔ z.1 = 0 ∨ z.2 = 0 := by
      constructor
      · rintro (hy | hy)
        · exact Or.inl (hLevel'.mp hy)
        · obtain ⟨j,hj⟩ := mem_iUnion.mp hy
          by_cases heq : j = i
          · subst j
            exact Or.inr (hCirc.mp hj)
          · exact (hChartOther z hz j heq hj).elim
      · rintro (h1 | h2)
        · exact Or.inl (hLevel'.mpr h1)
        · exact Or.inr (mem_iUnion.mpr ⟨i,hCirc.mpr h2⟩)
    simp only [mem_sdiff, (hChartSource z hz).1, true_and, hGraph, not_or]
  have hH (z : Plane) (hz : z ∈ Ioo (-R) R ×ˢ Ioo (-R) R) :
      e.symm z ∈ Qc ↔ z.2 ∈ crossingOpenHalf R b :=
    mem_circle_side_iff_crossingOpenHalf (d i) (hr i) (hChartSource z hz).2 hz.2
      (hChartCoord z hz).2 b
  have hV (z : Plane) (hz : z ∈ Ioo (-R) R ×ˢ Ioo (-R) R) :
      e.symm z ∈ Ql ↔ z.1 ∈ crossingOpenHalf R a := by
    rw [mem_crossingOpenHalf_iff_sign hz.1, (hChartCoord z hz).1]
    cases a
    · exact sub_lt_zero.symm
    · exact sub_pos.symm
  have hcProp := (coordinate_circle_edge_face_incidence d c r hr hSphere hU
    (isClosed_eq hf continuous_const) i hγc hc hCircle x).1 b
  have hlProp := (prescribed_regular_level_edge_face_incidence d c r hSphere hU f
    hγl hl hLevel hReg x).1 a
  exact adjacent_edge_incidence_iff_of_crossing_chart e hR hChart hAxis a b hH hV hu hv hRayH hRayV x
    (fun h ↦ (image_mono Ioo_subset_Icc_self).trans (hcProp h))
    (fun h ↦ (image_mono Ioo_subset_Icc_self).trans (hlProp h))

/-- At a crossing of two coordinate-circle edges, each physical side
keeps its own circle radius convention. The horizontal ray
belongs to the circle of the second coordinate, and the vertical ray to
that of the first coordinate. Both sides selected by one quadrant have
the same face incidence. A further closed part of the graph is allowed
away from the crossing chart and these edge interiors. -/
public theorem circle_corner_sector_edge_incidence [T2Space M]
    {ι : Type*} [Finite ι] (d : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ j, 0 < r j) (hSphere : ∀ j, Metric.sphere (c j) (r j) ⊆ (d j).target)
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (owner : Bool → ι)
    (e : OpenPartialHomeomorph M Plane) {R : ℝ} (hR : 0 < R)
    (hChart : Ioo (-R) R ×ˢ Ioo (-R) R ⊆ e.target)
    (hChartSource : ∀ z ∈ Ioo (-R) R ×ˢ Ioo (-R) R, e.symm z ∈ U \ K ∧
      ∀ t, e.symm z ∈ (d (owner t)).source)
    (hChartOther : ∀ z ∈ Ioo (-R) R ×ˢ Ioo (-R) R, ∀ j, j ≠ owner false → j ≠ owner true →
      e.symm z ∉ coordinateCircleCarrier (d j) (c j) (r j))
    (hChartCoord : ∀ z ∈ Ioo (-R) R ×ˢ Ioo (-R) R,
      ∀ t : Bool, (if t then z.2 else z.1) =
        dist (d (owner t) (e.symm z)) (c (owner t)) ^ 2 - r (owner t) ^ 2)
    (γ : Bool → ℝ → M) (hγ : ∀ t, Continuous (γ t)) (l u : Bool → ℝ) (hlu : ∀ t, l t < u t)
    (hEdge : ∀ t y, y ∈ γ t '' Ioo (l t) (u t) → y ∈ U \ K ∧
      y ∈ coordinateCircleCarrier (d (owner t)) (c (owner t)) (r (owner t)) ∧
      ∀ j, j ≠ owner t → y ∉ coordinateCircleCarrier (d j) (c j) (r j))
    (a b : Bool) {s t : ℝ} (hs : s ∈ crossingOpenHalf R a) (ht : t ∈ crossingOpenHalf R b)
    (hRayH : e.symm (s,0) ∈ γ true '' Ioo (l true) (u true))
    (hRayV : e.symm (0,t) ∈ γ false '' Ioo (l false) (u false)) (x : M) :
    let G := K ∪ ⋃ j, coordinateCircleCarrier (d j) (c j) (r j)
    let C := connectedComponentIn (U \ G) x
    let I (j : Bool) := γ j '' Ioo (l j) (u j)
    let Q (j : Bool) := coordinateCircleSide (d (owner j)) (c (owner j)) (r (owner j))
    (I true ∩ closure (C ∩ Q true b)).Nonempty ↔ (I false ∩ closure (C ∩ Q false a)).Nonempty := by
  intro G C I Q
  have hAxis (z : Plane) (hz : z ∈ Ioo (-R) R ×ˢ Ioo (-R) R) :
      e.symm z ∈ U \ G ↔ z.1 ≠ 0 ∧ z.2 ≠ 0 := by
    have hCircle (t : Bool) :
        e.symm z ∈ coordinateCircleCarrier (d (owner t)) (c (owner t)) (r (owner t)) ↔
          (if t then z.2 else z.1) = 0 := by
      rw [hChartCoord z hz t, sub_eq_zero, sq_eq_sq₀ dist_nonneg (hr (owner t)).le]
      exact mem_circle_carrier_iff_radius (d (owner t)) (hSphere (owner t)) ((hChartSource z hz).2 t)
    have hGraph : e.symm z ∈ G ↔ z.1 = 0 ∨ z.2 = 0 := by
      constructor
      · rintro (hy | hy)
        · exact ((hChartSource z hz).1.2 hy).elim
        · obtain ⟨j,hj⟩ := mem_iUnion.mp hy
          by_cases h₁ : j = owner false
          · rw [h₁] at hj
            exact Or.inl ((hCircle false).mp hj)
          · by_cases h₂ : j = owner true
            · rw [h₂] at hj
              exact Or.inr ((hCircle true).mp hj)
            · exact (hChartOther z hz j h₁ h₂ hj).elim
      · rintro (h1 | h2)
        · exact Or.inr (mem_iUnion.mpr ⟨owner false,(hCircle false).mpr h1⟩)
        · exact Or.inr (mem_iUnion.mpr ⟨owner true,(hCircle true).mpr h2⟩)
    simp only [mem_sdiff, (hChartSource z hz).1.1, true_and, hGraph, not_or]
  have hH (z : Plane) (hz : z ∈ Ioo (-R) R ×ˢ Ioo (-R) R) :
      e.symm z ∈ Q true b ↔ z.2 ∈ crossingOpenHalf R b :=
    mem_circle_side_iff_crossingOpenHalf (d (owner true)) (hr (owner true))
      ((hChartSource z hz).2 true) hz.2 (hChartCoord z hz true) b
  have hV (z : Plane) (hz : z ∈ Ioo (-R) R ×ˢ Ioo (-R) R) :
      e.symm z ∈ Q false a ↔ z.1 ∈ crossingOpenHalf R a :=
    mem_circle_side_iff_crossingOpenHalf (d (owner false)) (hr (owner false))
      ((hChartSource z hz).2 false) hz.1 (hChartCoord z hz false) a
  have hProp (j k : Bool) : (I j ∩ closure (C ∩ Q j k)).Nonempty →
      I j ⊆ closure (C ∩ Q j k) :=
    fun h ↦ (image_mono Ioo_subset_Icc_self).trans
      ((coordinate_circle_edge_face_incidence d c r hr hSphere hU hK
        (owner j) (hγ j) (hlu j) (hEdge j) x).1 k h)
  exact adjacent_edge_incidence_iff_of_crossing_chart e hR hChart hAxis a b hH hV hs ht hRayH hRayV x
    (hProp true b) (hProp false a)

/-- At a regular subdivision node, incidence on a fixed physical side
of the open edge can be tested at the endpoint. The endpoint closure
condition works for either adjacent edge with the same physical side. -/
public theorem edge_side_incidence_iff_of_regular_endpoint
    {S I Q W : Set M} {v : M} (hv : v ∈ closure I) (hIS : I ⊆ Sᶜ)
    (hW : IsOpen W) (hvW : v ∈ W) (hQS : W ∩ Q ⊆ S) (hSide : IsPreconnected (W ∩ Q))
    (hWall : W \ S ⊆ closure (W ∩ Q)) (x : M) :
    let C := connectedComponentIn S x
    ((I ∩ closure (C ∩ Q)).Nonempty → closure I ⊆ closure (C ∩ Q)) →
    ((I ∩ closure (C ∩ Q)).Nonempty ↔ v ∈ closure (C ∩ Q)) := by
  intro C hProp
  refine ⟨fun h ↦ hProp h hv, ?_⟩
  intro h
  obtain ⟨z,hzW,hzC,hzQ⟩ := mem_closure_iff.mp h W hW hvW
  have hWQ : W ∩ Q ⊆ C ∩ Q := by
    have hLocal : W ∩ Q ⊆ C := by
      change W ∩ Q ⊆ connectedComponentIn S x
      rw [connectedComponentIn_eq hzC]
      exact hSide.subset_connectedComponentIn ⟨hzW,hzQ⟩ hQS
    exact fun _ hw ↦ ⟨hLocal hw,hw.2⟩
  obtain ⟨y,hyW,hyI⟩ := mem_closure_iff.mp hv W hW hvW
  exact ⟨y,hyI,closure_mono hWQ (hWall ⟨hyW,hIS hyI⟩)⟩

private theorem edge_side_incidence_iff_of_split_regular_endpoint
    {S I W : Set M} {v : M} (hv : v ∈ closure I) (hIS : I ⊆ Sᶜ)
    (hW : IsOpen W) (hvW : v ∈ W) (Q : Bool → Set M)
    (hSplit : W ∩ S = (W ∩ Q false) ∪ (W ∩ Q true))
    (hNeg : IsConnected (W ∩ Q false)) (hPos : IsConnected (W ∩ Q true))
    (hWall : W \ S ⊆ closure (W ∩ Q false) ∩ closure (W ∩ Q true))
    (x : M) (k : Bool) :
    let C := connectedComponentIn S x
    ((I ∩ closure (C ∩ Q k)).Nonempty → closure I ⊆ closure (C ∩ Q k)) →
    ((I ∩ closure (C ∩ Q k)).Nonempty ↔ v ∈ closure (C ∩ Q k)) := by
  cases k
  · exact edge_side_incidence_iff_of_regular_endpoint hv hIS hW hvW
      (fun y hy ↦ (show y ∈ W ∩ S from hSplit.symm ▸ Or.inl hy).2)
      hNeg.isPreconnected (fun y hy ↦ (hWall hy).1) x
  · exact edge_side_incidence_iff_of_regular_endpoint hv hIS hW hvW
      (fun y hy ↦ (show y ∈ W ∩ S from hSplit.symm ▸ Or.inr hy).2)
      hPos.isPreconnected (fun y hy ↦ (hWall hy).2) x

/-- On an actual circle edge, incidence along either physical side is
equivalent to incidence on that side at its regular endpoint. Any two
circle edges joined at such a node therefore agree on the same side. -/
public theorem circle_side_incidence_iff_of_regular_endpoint [T2Space M]
    {ι : Type*} [Finite ι] (d : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ j, 0 < r j) (hSphere : ∀ j, Metric.sphere (c j) (r j) ⊆ (d j).target)
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (i : ι)
    {γ : ℝ → M} (hγ : Continuous γ) {l u : ℝ} (hlu : l < u)
    (hEdge : ∀ y ∈ γ '' Ioo l u, y ∈ U \ K ∧ y ∈ coordinateCircleCarrier (d i) (c i) (r i) ∧
      ∀ j, j ≠ i → y ∉ coordinateCircleCarrier (d j) (c j) (r j))
    {v : M} (hv : v ∈ γ '' Icc l u) (hvU : v ∈ U \ K)
    (hvCircle : v ∈ coordinateCircleCarrier (d i) (c i) (r i))
    (hvOther : ∀ j, j ≠ i → v ∉ coordinateCircleCarrier (d j) (c j) (r j))
    (x : M) (k : Bool) :
    let G := K ∪ ⋃ j, coordinateCircleCarrier (d j) (c j) (r j)
    let C := connectedComponentIn (U \ G) x
    let Q := coordinateCircleSide (d i) (c i) (r i) k
    ((γ '' Ioo l u) ∩ closure (C ∩ Q)).Nonempty ↔ v ∈ closure (C ∩ Q) := by
  intro G C Q
  have hE := closure_open_edge_image_eq_closed_edge hγ hlu
  have hIS : γ '' Ioo l u ⊆ (U \ G)ᶜ := by
    intro y hy hyS
    exact hyS.2 (Or.inr (mem_iUnion.mpr ⟨i,(hEdge y hy).2.1⟩))
  obtain ⟨W,hW,hvW,_,_,_,hNeg,hPos,hSplit,hWall⟩ :=
    exists_two_sided_neighborhood_of_finite_circle_graph d c r hr hSphere hU hK hvU hvCircle hvOther
  exact edge_side_incidence_iff_of_split_regular_endpoint (hE.symm ▸ hv) hIS hW hvW
    (coordinateCircleSide (d i) (c i) (r i)) hSplit hNeg hPos hWall x k
    (fun h ↦ hE.symm ▸ (coordinate_circle_edge_face_incidence d c r hr hSphere hU hK
      i hγ hlu hEdge x).1 k h)

/-- The analogous endpoint test on a prescribed regular-level edge.
Both edges meeting at a regular subdivision node use the same global
level-set sign as the physical side. -/
public theorem prescribed_level_side_incidence_iff_of_regular_endpoint [T2Space M]
    {ι : Type*} [Finite ι] (d : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hSphere : ∀ j, Metric.sphere (c j) (r j) ⊆ (d j).target)
    {U : Set M} (hU : IsOpen U) (f : M → ℝ) {t : ℝ}
    {γ : ℝ → M} (hγ : Continuous γ) {l u : ℝ} (hlu : l < u)
    (hEdge : ∀ y ∈ γ '' Ioo l u, y ∈ U ∧ f y = t ∧
      ∀ j, y ∉ coordinateCircleCarrier (d j) (c j) (r j))
    (hReg : ∀ y ∈ γ '' Ioo l u, ∃ e : OpenPartialHomeomorph M Plane,
      y ∈ e.source ∧ ContDiffOn ℝ 1 (f ∘ e.symm) e.target ∧
        fderiv ℝ (f ∘ e.symm) (e y) ≠ 0)
    {v : M} (hv : v ∈ γ '' Icc l u) (hvU : v ∈ U) (hvLevel : f v = t)
    (hvOther : ∀ j, v ∉ coordinateCircleCarrier (d j) (c j) (r j))
    (ev : OpenPartialHomeomorph M Plane) (hvs : v ∈ ev.source)
    (hf : ContDiffOn ℝ 1 (f ∘ ev.symm) ev.target) (hvReg : fderiv ℝ (f ∘ ev.symm) (ev v) ≠ 0)
    (x : M) (k : Bool) :
    let G := {y | f y = t} ∪ ⋃ j, coordinateCircleCarrier (d j) (c j) (r j)
    let C := connectedComponentIn (U \ G) x
    let Q : Set M := if k then {y | t < f y} else {y | f y < t}
    ((γ '' Ioo l u) ∩ closure (C ∩ Q)).Nonempty ↔ v ∈ closure (C ∩ Q) := by
  intro G C Q
  have hE := closure_open_edge_image_eq_closed_edge hγ hlu
  have hIS : γ '' Ioo l u ⊆ (U \ G)ᶜ := by
    intro y hy hyS
    exact hyS.2 (Or.inl (hEdge y hy).2.1)
  obtain ⟨W,hW,hvW,_,_,_,hNeg,hPos,hSplit,hWall⟩ :=
    exists_two_sided_neighborhood_of_prescribed_regular_level d c r hSphere ev hU f hf
      ⟨hvU,hvs⟩ hvLevel hvReg hvOther
  exact edge_side_incidence_iff_of_split_regular_endpoint (hE.symm ▸ hv) hIS hW hvW
    (fun b ↦ if b then {y | t < f y} else {y | f y < t}) hSplit hNeg hPos hWall x k
    (fun h ↦ hE.symm ▸ (prescribed_regular_level_edge_face_incidence d c r hSphere hU f
      hγ hlu hEdge hReg x).1 k h)

end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.Ilmanen1995.GraphFaceFrontier
public import LeanGeometry.Ilmanen1995.CoordinateCircleArrangement
public import LeanGeometry.Ilmanen1995.RegularProductCharts
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! # The sides of a regular graph edge in material coordinates -/

namespace LeanGeometry.Ilmanen1995

open Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M]

/-- A graph given locally by a regular scalar level has a neighborhood whose
complement consists of two connected open sides. The scalar labels the two
sides, and every point on the wall lies in the closure of both sides. -/
public theorem exists_two_sided_neighborhood_of_local_regular_graph
    (e : OpenPartialHomeomorph M Plane) {U G : Set M} (hU : IsOpen U)
    {f : Plane → ℝ} (hf : ContDiffOn ℝ 1 f e.target) {a : ℝ} {x : M}
    (hx : x ∈ U ∩ e.source) (hxa : f (e x) = a) (hreg : fderiv ℝ f (e x) ≠ 0)
    (hG : ∀ y ∈ U ∩ e.source, y ∈ G ↔ f (e y) = a) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∩ e.source ∧
      let A := W ∩ {y | f (e y) < a}
      let B := W ∩ {y | a < f (e y)}
      IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      W ∩ (U \ G) = A ∪ B ∧ W \ (U \ G) ⊆ closure A ∩ closure B := by
  let U₀ := U ∩ e.source
  let V := e '' U₀
  have hV : IsOpen V := e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right
  have hVt : V ⊆ e.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_source hy.2
  obtain ⟨d, hxd, hdV, _, _, hd⟩ :=
    exists_regular_product_chart one_ne_zero hV (hf.mono hVt) (mem_image_of_mem _ hx) hreg
  let k := e.trans d
  have hxk : x ∈ k.source := ⟨hx.2, hxd⟩
  have hks : k.source ⊆ U₀ := by
    intro y hy
    rcases hdV hy.2 with ⟨⟨z, hz, hezy⟩, _⟩
    rwa [← e.injOn hz.2 hy.1 hezy]
  have hkf (y : M) (hy : y ∈ k.source) : (k y).1 = f (e y) := hd (e y) hy.2
  have hkxa : (k x).1 = a := (hkf x hxk).trans hxa
  let b := (k x).2
  obtain ⟨δ, hδ, hδk⟩ := Metric.mem_nhds_iff.mp (k.open_target.mem_nhds (k.map_source hxk))
  let J := Ioo (b - δ) (b + δ)
  let R := Ioo (a - δ) (a + δ) ×ˢ J
  let R₁ := Ioo (a - δ) a ×ˢ J
  let R₂ := Ioo a (a + δ) ×ˢ J
  have hR : R = Metric.ball (k x) δ := by
    change Ioo (a - δ) (a + δ) ×ˢ Ioo ((k x).2 - δ) ((k x).2 + δ) = _
    rw [← hkxa, ← Real.ball_eq_Ioo, ← Real.ball_eq_Ioo, ball_prod_same]
  have hRt : R ⊆ k.target := hR.symm ▸ hδk
  have hR₁ : R₁ ⊆ R := fun _ hz ↦ ⟨⟨hz.1.1, hz.1.2.trans (lt_add_of_pos_right a hδ)⟩, hz.2⟩
  have hR₂ : R₂ ⊆ R := fun _ hz ↦ ⟨⟨(sub_lt_self a hδ).trans hz.1.1, hz.1.2⟩, hz.2⟩
  let W := k.symm '' R
  let A := k.symm '' R₁
  let B := k.symm '' R₂
  have hWs : W ⊆ k.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact k.map_target (hRt hz)
  have hWU : W ⊆ U₀ := hWs.trans hks
  have hxW : x ∈ W :=
    ⟨k x, hR.symm ▸ Metric.mem_ball_self hδ, k.left_inv hxk⟩
  have hA : A = W ∩ {y | f (e y) < a} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hyW : k.symm z ∈ W := mem_image_of_mem _ (hR₁ hz)
      refine ⟨hyW, ?_⟩
      change f (e (k.symm z)) < a
      rw [← hkf _ (hWs hyW), k.right_inv (hRt (hR₁ hz))]
      exact hz.1.2
    · rintro ⟨⟨z,hz,rfl⟩, hyf⟩
      have hyW : k.symm z ∈ W := mem_image_of_mem _ hz
      have hyf' : z.1 < a := by
        change f (e (k.symm z)) < a at hyf
        rwa [← hkf _ (hWs hyW), k.right_inv (hRt hz)] at hyf
      exact ⟨z, ⟨⟨hz.1.1,hyf'⟩, hz.2⟩, rfl⟩
  have hB : B = W ∩ {y | a < f (e y)} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hyW : k.symm z ∈ W := mem_image_of_mem _ (hR₂ hz)
      refine ⟨hyW, ?_⟩
      change a < f (e (k.symm z))
      rw [← hkf _ (hWs hyW), k.right_inv (hRt (hR₂ hz))]
      exact hz.1.1
    · rintro ⟨⟨z,hz,rfl⟩, hyf⟩
      have hyW : k.symm z ∈ W := mem_image_of_mem _ hz
      have hyf' : a < z.1 := by
        change a < f (e (k.symm z)) at hyf
        rwa [← hkf _ (hWs hyW), k.right_inv (hRt hz)] at hyf
      exact ⟨z, ⟨⟨hyf', hz.1.2⟩, hz.2⟩, rfl⟩
  have hAo : IsOpen A := k.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) (hR₁.trans hRt)
  have hBo : IsOpen B := k.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) (hR₂.trans hRt)
  have hJ : IsConnected J := isConnected_Ioo (by linarith : b - δ < b + δ)
  have hAc : IsConnected A :=
    ((isConnected_Ioo (sub_lt_self a hδ)).prod hJ).image _ (k.continuousOn_symm.mono (hR₁.trans hRt))
  have hBc : IsConnected B :=
    ((isConnected_Ioo (lt_add_of_pos_right a hδ)).prod hJ).image _ (k.continuousOn_symm.mono (hR₂.trans hRt))
  have hSplit : W ∩ (U \ G) = A ∪ B := by
    rw [hA, hB]
    ext y
    constructor
    · rintro ⟨hyW, _, hyG⟩
      have hyf : f (e y) ≠ a := fun hf' ↦ hyG ((hG y (hWU hyW)).mpr hf')
      exact (lt_or_gt_of_ne hyf).imp (fun h ↦ ⟨hyW,h⟩) (fun h ↦ ⟨hyW,h⟩)
    · intro hy
      obtain ⟨hyW, hyn⟩ : y ∈ W ∧ f (e y) ≠ a := by
        rcases hy with hy | hy
        · exact ⟨hy.1, (show f (e y) < a from hy.2).ne⟩
        · exact ⟨hy.1, (show a < f (e y) from hy.2).ne'⟩
      exact ⟨hyW, (hWU hyW).1, fun hg ↦ hyn ((hG y (hWU hyW)).mp hg)⟩
  have hWall : W \ (U \ G) ⊆ closure A ∩ closure B := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzc⟩
    have hzW : k.symm z ∈ W := mem_image_of_mem _ hz
    have hzG : k.symm z ∈ G := not_not.mp (fun h ↦ hzc ⟨(hWU hzW).1, h⟩)
    have hza : z.1 = a := by
      rw [← k.right_inv (hRt hz), hkf _ (hWs hzW)]
      exact (hG _ (hWU hzW)).mp hzG
    have hc := k.continuousOn_symm.continuousAt (k.open_target.mem_nhds (hRt hz))
    refine ⟨mem_closure_image hc ?_, mem_closure_image hc ?_⟩
    · rw [closure_prod_eq, closure_Ioo (sub_lt_self a hδ).ne]
      exact ⟨⟨hz.1.1.le, hza.le⟩, subset_closure hz.2⟩
    · rw [closure_prod_eq, closure_Ioo (lt_add_of_pos_right a hδ).ne]
      exact ⟨⟨hza.ge, hz.1.2.le⟩, subset_closure hz.2⟩
  refine ⟨W, k.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) hRt, hxW, hWU, ?_⟩
  rw [← hA, ← hB]
  exact ⟨hAo, hBo, hAc, hBc, hSplit, hWall⟩

/-- The edge interior of an isolated positive-radius coordinate circle has
actual open connected sides. Their labels are the inside and outside of the
circle in its chosen chart. -/
public theorem exists_two_sided_neighborhood_of_coordinate_circle
    (e : OpenPartialHomeomorph M ℂ) {U G : Set M} (hU : IsOpen U)
    {c : ℂ} {r : ℝ} (hr : 0 < r) {x : M} (hx : x ∈ U ∩ e.source)
    (hxS : e x ∈ Metric.sphere c r)
    (hG : ∀ y ∈ U ∩ e.source, y ∈ G ↔ e y ∈ Metric.sphere c r) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∩ e.source ∧
      let A := W ∩ {y | dist (e y) c < r}
      let B := W ∩ {y | r < dist (e y) c}
      IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      W ∩ (U \ G) = A ∪ B ∧ W \ (U \ G) ⊆ closure A ∩ closure B := by
  let E := Complex.equivRealProdCLM
  let e' := e.trans E.toHomeomorph.toOpenPartialHomeomorph
  let g (z : Plane) := ‖E.symm z - c‖ ^ 2
  have hg : ContDiff ℝ 1 g := (E.symm.contDiff.sub contDiff_const).norm_sq ℝ
  have he' (y : M) : g (e' y) = dist (e y) c ^ 2 := by
    change ‖E.symm (E (e y)) - c‖ ^ 2 = _
    rw [E.symm_apply_apply, dist_eq_norm]
  have hsrc : e'.source = e.source := by
    rw [OpenPartialHomeomorph.trans_source]
    simp [Homeomorph.toOpenPartialHomeomorph]
  have hnorm : ‖e x - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hxS
  have hreg : fderiv ℝ g (e' x) ≠ 0 := by
    have hD := ((E.symm.hasFDerivAt (x := e' x)).sub_const c).norm_sq
    change HasFDerivAt g _ (e' x) at hD
    intro hzero
    have h := congrArg (fun D : Plane →L[ℝ] ℝ ↦ D (E (e x - c))) (hD.fderiv.symm.trans hzero)
    change (2 • (innerSL ℝ (E.symm (E (e x)) - c)).comp
      (E.symm : Plane →L[ℝ] ℂ)) (E (e x - c)) = 0 at h
    rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      E.symm_apply_apply, E.symm_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      hnorm, two_smul] at h
    exact (add_pos (sq_pos_of_pos hr) (sq_pos_of_pos hr)).ne' h
  have hG' (y : M) (hy : y ∈ U ∩ e'.source) : y ∈ G ↔ g (e' y) = r ^ 2 := by
    rw [he', sq_eq_sq₀ dist_nonneg hr.le]
    exact hG y (hsrc ▸ hy)
  obtain ⟨W, hWo, hxW, hWs, hA, hB, hAc, hBc, hSplit, hWall⟩ :=
    exists_two_sided_neighborhood_of_local_regular_graph e' hU hg.contDiffOn
      (hsrc.symm ▸ hx) (by rw [he', Metric.mem_sphere.mp hxS]) hreg hG'
  have hInside : W ∩ {y | g (e' y) < r ^ 2} = W ∩ {y | dist (e y) c < r} := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, he', sq_lt_sq₀ dist_nonneg hr.le]
  have hOutside : W ∩ {y | r ^ 2 < g (e' y)} = W ∩ {y | r < dist (e y) c} := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, he', sq_lt_sq₀ hr.le dist_nonneg]
  rw [hInside] at hA hAc hSplit hWall
  rw [hOutside] at hB hBc hSplit hWall
  exact ⟨W,hWo,hxW,hsrc ▸ hWs,hA,hB,hAc,hBc,hSplit,hWall⟩

/-- The actual carrier of a material coordinate circle. -/
@[expose] public noncomputable def coordinateCircleCarrier
    (e : OpenPartialHomeomorph M ℂ) (c : ℂ) (r : ℝ) : Set M :=
  e.symm '' Metric.sphere c r

public theorem isClosed_coordinateCircleCarrier [T2Space M]
    (e : OpenPartialHomeomorph M ℂ) (c : ℂ) (r : ℝ) (h : Metric.sphere c r ⊆ e.target) :
    IsClosed (coordinateCircleCarrier e c r) :=
  ((isCompact_sphere c r).image_of_continuousOn (e.continuousOn_symm.mono h)).isClosed

/-- The inside (`false`) and outside (`true`) of a material coordinate circle,
within its chart. Each label records a separate side of the graph edge. -/
@[expose] public def coordinateCircleSide
    (e : OpenPartialHomeomorph M ℂ) (c : ℂ) (r : ℝ) (outside : Bool) : Set M :=
  e.source ∩ {y | if outside then r < dist (e y) c else dist (e y) c < r}

/-- Away from crossings and a closed prescribed part of the graph, each
circle yields two connected open sides of the actual finite graph complement. -/
public theorem exists_two_sided_neighborhood_of_finite_circle_graph [T2Space M]
    {ι : Type*} [Finite ι] (e : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ j, 0 < r j) (hSphere : ∀ j, Metric.sphere (c j) (r j) ⊆ (e j).target)
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) {i : ι} {x : M} (hx : x ∈ U \ K)
    (hi : x ∈ coordinateCircleCarrier (e i) (c i) (r i))
    (hOther : ∀ j, j ≠ i → x ∉ coordinateCircleCarrier (e j) (c j) (r j)) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∩ (e i).source ∧
      let G := K ∪ ⋃ j, coordinateCircleCarrier (e j) (c j) (r j)
      let A := W ∩ coordinateCircleSide (e i) (c i) (r i) false
      let B := W ∩ coordinateCircleSide (e i) (c i) (r i) true
      IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      W ∩ (U \ G) = A ∪ B ∧ W \ (U \ G) ⊆ closure A ∩ closure B := by
  classical
  let C (j : ι) := coordinateCircleCarrier (e j) (c j) (r j)
  let L := ⋃ j : {j // j ≠ i}, C j.val
  let U' := U \ (K ∪ L)
  let G := K ∪ ⋃ j, C j
  have hLc : IsClosed L := isClosed_iUnion_of_finite
    (fun j ↦ isClosed_coordinateCircleCarrier (e j.val) (c j.val) (r j.val) (hSphere j.val))
  have hU'o : IsOpen U' := hU.sdiff (hK.union hLc)
  have hxU' : x ∈ U' := ⟨hx.1, fun h ↦ h.elim hx.2 (by
    intro hxL
    obtain ⟨j,hxj⟩ := mem_iUnion.mp hxL
    exact hOther j.val j.property hxj)⟩
  have hxSrc : x ∈ (e i).source := by
    obtain ⟨z,hz,rfl⟩ := hi
    exact (e i).map_target (hSphere i hz)
  have hEquiv (y : M) (hy : y ∈ (e i).source) :
      y ∈ C i ↔ e i y ∈ Metric.sphere (c i) (r i) := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      rwa [(e i).right_inv (hSphere i hz)]
    · intro hz
      exact ⟨e i y,hz,(e i).left_inv hy⟩
  have hGraph (y : M) (hy : y ∈ U' ∩ (e i).source) :
      y ∈ G ↔ e i y ∈ Metric.sphere (c i) (r i) := by
    rw [← hEquiv y hy.2]
    constructor
    · intro hyG
      rcases hyG with hyK | hyUnion
      · exact (hy.1.2 (Or.inl hyK)).elim
      · obtain ⟨j,hyj⟩ := mem_iUnion.mp hyUnion
        by_cases hij : j = i
        · rwa [← hij]
        · exact (hy.1.2 (Or.inr (mem_iUnion.mpr ⟨⟨j,hij⟩,hyj⟩))).elim
    · intro hyC
      exact Or.inr (mem_iUnion.mpr ⟨i,hyC⟩)
  obtain ⟨W,hWo,hxW,hWs,hAo,hBo,hAc,hBc,hSplit,hWall⟩ :=
    exists_two_sided_neighborhood_of_coordinate_circle (e i) hU'o (hr i) ⟨hxU',hxSrc⟩
      ((hEquiv x hxSrc).mp hi) hGraph
  have hA : W ∩ {y | dist (e i y) (c i) < r i} =
      W ∩ coordinateCircleSide (e i) (c i) (r i) false := by
    ext y
    exact ⟨fun h ↦ ⟨h.1,(hWs h.1).2,h.2⟩, fun h ↦ ⟨h.1,h.2.2⟩⟩
  have hB : W ∩ {y | r i < dist (e i y) (c i)} =
      W ∩ coordinateCircleSide (e i) (c i) (r i) true := by
    ext y
    exact ⟨fun h ↦ ⟨h.1,(hWs h.1).2,h.2⟩, fun h ↦ ⟨h.1,h.2.2⟩⟩
  rw [hA] at hAo hAc hSplit hWall
  rw [hB] at hBo hBc hSplit hWall
  have hSubdomain : W ∩ (U' \ G) = W ∩ (U \ G) :=
    subset_antisymm (fun _ h ↦ ⟨h.1,h.2.1.1,h.2.2⟩)
      (fun _ h ↦ ⟨h.1,(hWs h.1).1,h.2.2⟩)
  have hWall' : W \ (U' \ G) = W \ (U \ G) :=
    subset_antisymm (fun _ h ↦ ⟨h.1,fun hm ↦ h.2 ⟨(hWs h.1).1,hm.2⟩⟩)
      (fun _ h ↦ ⟨h.1,fun hm ↦ h.2 ⟨hm.1.1,hm.2⟩⟩)
  rw [hSubdomain] at hSplit
  rw [hWall'] at hWall
  exact ⟨W,hWo,hxW,fun _ h ↦ ⟨(hWs h).1.1,(hWs h).2⟩,hAo,hBo,hAc,hBc,hSplit,hWall⟩

/-- In a finite circle graph, each side of a parametrized edge is incident
to a face along the entire closed edge as soon as it is incident at one
interior point. An interior frontier point of the face has at least one such
label, and both labels can be retained when they lead to the same face. -/
public theorem coordinate_circle_edge_face_incidence [T2Space M]
    {ι : Type*} [Finite ι] (e : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ j, 0 < r j) (hSphere : ∀ j, Metric.sphere (c j) (r j) ⊆ (e j).target)
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (i : ι)
    {γ : ℝ → M} (hγ : Continuous γ) {a b : ℝ} (hab : a < b)
    (hEdge : ∀ y ∈ γ '' Ioo a b, y ∈ U \ K ∧ y ∈ coordinateCircleCarrier (e i) (c i) (r i) ∧
      ∀ j, j ≠ i → y ∉ coordinateCircleCarrier (e j) (c j) (r j))
    (x : M) :
    let G := K ∪ ⋃ j, coordinateCircleCarrier (e j) (c j) (r j)
    let C := connectedComponentIn (U \ G) x
    let side := coordinateCircleSide (e i) (c i) (r i)
    (∀ k, ((γ '' Ioo a b) ∩ closure (C ∩ side k)).Nonempty →
      γ '' Icc a b ⊆ closure (C ∩ side k)) ∧
    ∀ y ∈ γ '' Ioo a b, y ∈ frontier C ↔ ∃ k, y ∈ closure (C ∩ side k) := by
  intro G C side
  have hIns (y : M) (hy : y ∈ γ '' Ioo a b) : y ∉ U \ G := by
    intro hyS
    exact hyS.2 (Or.inr (mem_iUnion.mpr ⟨i,(hEdge y hy).2.1⟩))
  have hLocal (y : M) (hy : y ∈ γ '' Ioo a b) :
      ∃ W : Set M, IsOpen W ∧ y ∈ W ∧
        IsConnected (W ∩ side false) ∧ IsConnected (W ∩ side true) ∧
        W ∩ (U \ G) = (W ∩ side false) ∪ (W ∩ side true) ∧
        W \ (U \ G) ⊆ closure (W ∩ side false) ∩ closure (W ∩ side true) := by
    obtain ⟨hyU,hyC,hyO⟩ := hEdge y hy
    obtain ⟨W, hWo, hyW, _, _, _, hAc, hBc, hSplit, hWall⟩ :=
      exists_two_sided_neighborhood_of_finite_circle_graph e c r hr hSphere hU hK hyU hyC hyO
    exact ⟨W,hWo,hyW,hAc,hBc,hSplit,hWall⟩
  constructor
  · intro k hMeet
    rw [← closure_open_edge_image_eq_closed_edge hγ hab]
    refine closure_subset_side_closure_of_edge
      ((isConnected_Ioo hab).image γ hγ.continuousOn) hIns ?_ hMeet
    intro y hy
    obtain ⟨W,hWo,hyW,hAc,hBc,hSplit,hWall⟩ := hLocal y hy
    refine ⟨W,hWo,hyW,?_⟩
    cases k
    · exact ⟨fun z hz ↦ (show z ∈ W ∩ (U \ G) from hSplit.symm ▸ Or.inl hz).2,
        hAc.isPreconnected, fun z hz ↦ (hWall hz).1⟩
    · exact ⟨fun z hz ↦ (show z ∈ W ∩ (U \ G) from hSplit.symm ▸ Or.inr hz).2,
        hBc.isPreconnected, fun z hz ↦ (hWall hz).2⟩
  · intro y hy
    constructor
    · intro hyF
      obtain ⟨W,hWo,hyW,_,_,hSplit,_⟩ := hLocal y hy
      rcases mem_side_closure_of_mem_face_closure hWo hyW hSplit hyF.1 with hA | hB
      · exact ⟨false,hA⟩
      · exact ⟨true,hB⟩
    · rintro ⟨k,hyk⟩
      exact ⟨closure_mono inter_subset_left hyk,
        fun hyC ↦ hIns y hy (connectedComponentIn_subset _ _ (interior_subset hyC))⟩

/-- The frontier of an actual face of a finite circle arrangement is the
union of incident closed coordinate edges and remaining frontier vertices,
within the ambient open region. An edge is indexed separately for each
incident side. The covering assumption just supplies its finite interval
subdivision and vertices. -/
public theorem frontier_face_eq_incident_coordinate_circle_edges [T2Space M] [LocallyConnectedSpace M]
    {ι α : Type*} [Finite ι] (e : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ j, 0 < r j) (hSphere : ∀ j, Metric.sphere (c j) (r j) ⊆ (e j).target)
    {U V : Set M} (hU : IsOpen U) (owner : α → ι)
    (γ : α → ℝ → M) (hγ : ∀ k, Continuous (γ k))
    (a b : α → ℝ) (hab : ∀ k, a k < b k)
    (hCover : U ∩ (⋃ j, coordinateCircleCarrier (e j) (c j) (r j)) ⊆
      (⋃ k, γ k '' Ioo (a k) (b k)) ∪ V)
    (hEdge : ∀ k y, y ∈ γ k '' Ioo (a k) (b k) →
      y ∈ U ∧ y ∈ coordinateCircleCarrier (e (owner k)) (c (owner k)) (r (owner k)) ∧
      ∀ j, j ≠ owner k → y ∉ coordinateCircleCarrier (e j) (c j) (r j))
    (x : M) :
    let G := ⋃ j, coordinateCircleCarrier (e j) (c j) (r j)
    let C := connectedComponentIn (U \ G) x
    let side (k : α) := coordinateCircleSide (e (owner k)) (c (owner k)) (r (owner k))
    let incident (k : α × Bool) :=
      ((γ k.1 '' Ioo (a k.1) (b k.1)) ∩ closure (C ∩ side k.1 k.2)).Nonempty
    frontier C ∩ U =
      ((⋃ k : {k // incident k}, γ k.val.1 '' Icc (a k.val.1) (b k.val.1)) ∪ (V ∩ frontier C)) ∩ U := by
  intro G C side incident
  have hGc : IsClosed G := isClosed_iUnion_of_finite
    (fun j ↦ isClosed_coordinateCircleCarrier (e j) (c j) (r j) (hSphere j))
  have hF := frontier_connectedComponentIn_sdiff_inter_subset hU hGc x
  have hInc (k : α) :
      (∀ s, incident (k,s) → γ k '' Icc (a k) (b k) ⊆ closure (C ∩ side k s)) ∧
      ∀ y ∈ γ k '' Ioo (a k) (b k), y ∈ frontier C ↔ ∃ s, y ∈ closure (C ∩ side k s) := by
    have h := coordinate_circle_edge_face_incidence e c r hr hSphere hU isClosed_empty
      (owner k) (hγ k) (hab k) (fun y hy ↦
        ⟨⟨(hEdge k y hy).1, notMem_empty y⟩, (hEdge k y hy).2⟩) x
    simpa only [empty_union] using h
  refine subset_antisymm ?_ ?_
  · intro y hy
    refine ⟨?_,hy.2⟩
    rcases hCover ⟨hy.2,hF hy⟩ with hk | hv
    · obtain ⟨k,hky⟩ := mem_iUnion.mp hk
      obtain ⟨s,hs⟩ := ((hInc k).2 y hky).mp hy.1
      exact Or.inl (mem_iUnion.mpr ⟨⟨(k,s),y,hky,hs⟩, image_mono Ioo_subset_Icc_self hky⟩)
    · exact Or.inr ⟨hv,hy.1⟩
  · rintro y ⟨hy,hyU⟩
    refine ⟨?_,hyU⟩
    rcases hy with hk | hv
    · obtain ⟨k,hky⟩ := mem_iUnion.mp hk
      have hyC := closure_mono inter_subset_left ((hInc k.val.1).1 k.val.2 k.property hky)
      have hEdgeG : γ k.val.1 '' Icc (a k.val.1) (b k.val.1) ⊆ G := by
        rw [← closure_open_edge_image_eq_closed_edge (hγ k.val.1) (hab k.val.1)]
        exact closure_minimal (fun z hz ↦ mem_iUnion.mpr ⟨owner k.val.1,(hEdge _ z hz).2.1⟩) hGc
      exact ⟨hyC, fun h ↦ (connectedComponentIn_subset _ _ (interior_subset h)).2 (hEdgeG hky)⟩
    · exact hv.2

/-- Finite material circles with finite pairwise intersections admit an
embedded interval subdivision whose complementary face frontiers are
given by the incident signed closed edges and frontier vertices. The
actual nodes, closed embeddings, and graph incidence are produced by the
subdivision theorem. -/
public theorem exists_coordinate_circle_subdivision_with_signed_face_frontiers
    [T2Space M] [LocallyConnectedSpace M] {ι : Type*} [Finite ι]
    (e : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hSphere : ∀ i, Metric.sphere (c i) (r i) ⊆ (e i).target)
    (hFin : ∀ i j, i ≠ j →
      (coordinateCircleCarrier (e i) (c i) (r i) ∩ coordinateCircleCarrier (e j) (c j) (r j)).Finite)
    {P : Set M} (hP : P.Finite) :
    ∃ (n : ι → ℕ) (p : ∀ i, Fin (n i + 1) → ℝ),
      let C (i : ι) := coordinateCircleCarrier (e i) (c i) (r i)
      let γ (i : ι) := materialCoordinateCircle (e i) (c i) (r i)
      let L (f : Σ i, Fin (n i)) := p f.1 f.2.castSucc
      let R (f : Σ i, Fin (n i)) := p f.1 f.2.succ
      let E (f : Σ i, Fin (n i)) := γ f.1 '' Icc (L f) (R f)
      let I (f : Σ i, Fin (n i)) := γ f.1 '' Ioo (L f) (R f)
      let V (f : Σ i, Fin (n i)) : Set M := {γ f.1 (L f), γ f.1 (R f)}
      let G := ⋃ i, C i
      (∀ i, 2 ≤ n i ∧ StrictMono (p i) ∧ p i 0 = -Real.pi ∧ p i (Fin.last (n i)) = Real.pi) ∧
      (∀ i, P ∩ C i ⊆ range (γ i ∘ p i)) ∧
      (∀ f, Topology.IsClosedEmbedding (fun t : Icc (L f) (R f) ↦ γ f.1 t.val)) ∧
      (∀ f g, f ≠ g → E f ∩ E g = V f ∩ V g) ∧
      ∀ {U : Set M}, IsOpen U → G ⊆ U → ∀ x : M,
        let F := connectedComponentIn (U \ G) x
        let incident (q : (Σ i, Fin (n i)) × Bool) :=
          (I q.1 ∩ closure (F ∩ coordinateCircleSide (e q.1.1) (c q.1.1) (r q.1.1) q.2)).Nonempty
        frontier F ∩ U = ((⋃ q : {q // incident q}, E q.val.1) ∪
          ((⋃ f, V f) ∩ frontier F)) ∩ U := by
  let C (i : ι) := coordinateCircleCarrier (e i) (c i) (r i)
  let γ (i : ι) := materialCoordinateCircle (e i) (c i) (r i)
  have hp (i : ι) := materialCoordinateCircle_period (e i) (c i) (hr i) (hSphere i)
  have hPC (i : ι) : γ i '' Ioc (-Real.pi) Real.pi = C i := (hp i).2.2.2
  have hFin' (i j : ι) (hij : i ≠ j) :
      (γ i '' Ioc (-Real.pi) Real.pi ∩ γ j '' Ioc (-Real.pi) Real.pi).Finite := by
    rw [hPC, hPC]
    exact hFin i j hij
  obtain ⟨n,p,hOrdered,hPeriodicCover,hPmarks,hEmbed,hDecomp,hDisj,hOpp,_⟩ :=
    exists_finite_periodic_edge_subdivision γ (fun _ ↦ -Real.pi) (fun _ ↦ Real.pi)
      (fun _ ↦ neg_lt_self Real.pi_pos) (fun i ↦ (hp i).1)
      (fun i ↦ (hp i).2.1) (fun i ↦ (hp i).2.2.1) hFin' hP
  refine ⟨n,p,hOrdered,?_,hEmbed,hOpp,?_⟩
  · intro i
    change P ∩ C i ⊆ range (γ i ∘ p i)
    rw [← hPC i]
    exact hPmarks i
  intro U hU hGU x
  let L (f : Σ i, Fin (n i)) := p f.1 f.2.castSucc
  let R (f : Σ i, Fin (n i)) := p f.1 f.2.succ
  let E (f : Σ i, Fin (n i)) := γ f.1 '' Icc (L f) (R f)
  let I (f : Σ i, Fin (n i)) := γ f.1 '' Ioo (L f) (R f)
  let V (f : Σ i, Fin (n i)) : Set M := {γ f.1 (L f), γ f.1 (R f)}
  have hCoverC (i : ι) : C i = ⋃ j : Fin (n i), E ⟨i,j⟩ := (hPC i).symm.trans (hPeriodicCover i)
  have hCover : U ∩ (⋃ i, C i) ⊆ (⋃ f, I f) ∪ (⋃ f, V f) := by
    rintro y ⟨_,hy⟩
    obtain ⟨i,hyi⟩ := mem_iUnion.mp hy
    obtain ⟨j,hyj⟩ := mem_iUnion.mp (hCoverC i ▸ hyi)
    have hy' : y ∈ I ⟨i,j⟩ ∪ V ⟨i,j⟩ := hDecomp ⟨i,j⟩ ▸ hyj
    exact hy'.imp (fun h ↦ mem_iUnion.mpr ⟨⟨i,j⟩,h⟩) (fun h ↦ mem_iUnion.mpr ⟨⟨i,j⟩,h⟩)
  have hOwner (f : Σ i, Fin (n i)) (y : M) (hy : y ∈ I f) :
      y ∈ U ∧ y ∈ C f.1 ∧ ∀ j, j ≠ f.1 → y ∉ C j := by
    have hyE : y ∈ E f := image_mono Ioo_subset_Icc_self hy
    have hyC : y ∈ C f.1 := (hCoverC f.1).symm ▸ mem_iUnion.mpr ⟨f.2,hyE⟩
    refine ⟨hGU (mem_iUnion.mpr ⟨f.1,hyC⟩),hyC,?_⟩
    intro j hj hyj
    obtain ⟨q,hyq⟩ := mem_iUnion.mp (hCoverC j ▸ hyj)
    have hne : f ≠ ⟨j,q⟩ := fun h ↦ hj (congrArg Sigma.fst h.symm)
    have hEnds : y ∈ V f ∩ V ⟨j,q⟩ :=
      hOpp f ⟨j,q⟩ hne ▸ (show y ∈ E f ∩ E ⟨j,q⟩ from ⟨hyE,hyq⟩)
    exact disjoint_left.mp (hDisj f f) hy hEnds.1
  exact frontier_face_eq_incident_coordinate_circle_edges e c r hr hSphere hU
    Sigma.fst (fun f ↦ γ f.1) (fun f ↦ (hp f.1).1) L R
    (fun f ↦ (hOrdered f.1).2.1 Fin.castSucc_lt_succ) hCover hOwner x

end LeanGeometry.Ilmanen1995

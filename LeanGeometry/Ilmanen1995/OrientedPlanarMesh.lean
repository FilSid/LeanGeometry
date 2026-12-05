module

public import LeanGeometry.Ilmanen1995.MaterialTriangleRealization
public import LeanGeometry.Ilmanen1995.RadialWedgeOrientation
public import LeanGeometry.Ilmanen1995.FaceGeodesicCurvature
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Positively oriented parameter maps on actual planar simplex faces -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Geometry Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

/-- The affine displacement of a geometrically ordered triangle. -/
@[expose] public def planarMeshTriangleLinear (v : Fin 3 → Plane) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (v 1 - v 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (v 2 - v 0)

/-- The affine map of the standard triangle with its actual geometric vertices. -/
@[expose] public def planarMeshTriangle (v : Fin 3 → Plane) (z : Plane) : Plane :=
  v 0 + planarMeshTriangleLinear v z

public theorem planarMeshTriangle_apply (v : Fin 3 → Plane) (z : Plane) :
    planarMeshTriangle v z = (1-z.1-z.2) • v 0 + z.1 • v 1 + z.2 • v 2 := by
  ext <;> simp [planarMeshTriangle, planarMeshTriangleLinear] <;> ring

/-- The barycentric face chart is smooth on a neighborhood of its closed face. -/
public theorem contDiff_planarMeshTriangle (v : Fin 3 → Plane) : ContDiff ℝ ∞ (planarMeshTriangle v) :=
  contDiff_const.add (planarMeshTriangleLinear v).contDiff

/-- The actual Cartesian Jacobian of the face chart is its oriented vertex
determinant, at every chart point. -/
public theorem basis_det_fderiv_planarMeshTriangle (v : Fin 3 → Plane) (z : Plane) :
    (Module.Basis.finTwoProd ℝ).det ![fderiv ℝ (planarMeshTriangle v) z (1,0),
        fderiv ℝ (planarMeshTriangle v) z (0,1)] =
      planarEdgeCross (v 1 - v 0) (v 2 - v 0) := by
  have hd : HasFDerivAt (planarMeshTriangle v) (planarMeshTriangleLinear v) z :=
    (planarMeshTriangleLinear v).hasFDerivAt.const_add (v 0)
  rw [hd.fderiv, basis_det_finTwoProd_eq_planarEdgeCross]
  simp [planarMeshTriangleLinear]

private theorem planar_cross_ne_zero_of_affineIndependent {v : Fin 3 → Plane}
    (hv : AffineIndependent ℝ v) :
    planarEdgeCross (v 1 - v 0) (v 2 - v 0) ≠ 0 := by
  let k : Fin 2 ↪ {j : Fin 3 // j ≠ 0} :=
    ⟨fun i ↦ ⟨i.succ, Fin.succ_ne_zero _⟩, fun i j hij ↦ Fin.succ_injective _ (congrArg Subtype.val hij)⟩
  have h := ((affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv).comp k k.injective
  have hEq : (fun i : Fin 2 ↦ v (k i) -ᵥ v 0) = ![v 1 - v 0, v 2 - v 0] := by
    funext i
    fin_cases i <;> rfl
  change LinearIndependent ℝ (fun i : Fin 2 ↦ v (k i) -ᵥ v 0) at h
  rw [hEq] at h
  have hSpan := h.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_prod])
  have hd := (Module.Basis.is_basis_iff_det (Module.Basis.finTwoProd ℝ)).mp ⟨h, hSpan⟩
  rw [basis_det_finTwoProd_eq_planarEdgeCross] at hd
  exact hd.ne_zero

/-- Every genuine triangular face of the mesh admits a positive geometric
vertex order. The vertices are identified by an equivalence with the face. -/
public theorem exists_positive_ordered_planar_mesh_face
    (K : SimplicialComplex ℝ Plane) {s : Finset Plane} (hs : s ∈ K.faces) (hCard : s.card = 3) :
    ∃ v : Fin 3 ≃ s, 0 < planarEdgeCross ((v 1).val - (v 0).val) ((v 2).val - (v 0).val) := by
  classical
  let v : Fin 3 ≃ s := (s.equivFin.trans (finCongr hCard)).symm
  have hv := (K.indep hs).comp_embedding v.toEmbedding
  have hnz := planar_cross_ne_zero_of_affineIndependent hv
  rcases lt_or_gt_of_ne hnz with h | h
  · let w := (Equiv.swap (1 : Fin 3) 2).trans v
    refine ⟨w, ?_⟩
    have he : planarEdgeCross ((w 1).val - (w 0).val) ((w 2).val - (w 0).val) =
        -planarEdgeCross ((v 1).val - (v 0).val) ((v 2).val - (v 0).val) := by
      simp [w, Equiv.swap_apply_of_ne_of_ne, planarEdgeCross]
      ring
    rw [he]
    exact neg_pos.mpr h
  · exact ⟨v,h⟩

/-- The affine chart covers exactly the closed face of the actual mesh. -/
public theorem planarMeshTriangle_image_eq_mesh_face
    (K : SimplicialComplex ℝ Plane) {s : Finset Plane} (hs : s ∈ K.faces) (v : Fin 3 ≃ s) :
    planarMeshTriangle (fun i ↦ (v i).val) '' standardCoordinateTriangle = convexHull ℝ (s : Set Plane) := by
  let w (i : Fin 3) : Plane := (v i).val
  have hr : range w = (s : Set Plane) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (v i).property, fun hx ↦
      ⟨v.symm ⟨x,hx⟩, congrArg Subtype.val (v.apply_symm_apply _)⟩⟩
  obtain ⟨e, he⟩ := exists_standardCoordinateTriangle_homeomorph_convexHull w
    ((K.indep hs).comp_embedding v.toEmbedding)
  have he' (z : standardCoordinateTriangle) : (e z).val = planarMeshTriangle w z.val :=
    (he z).trans (planarMeshTriangle_apply w z.val).symm
  rw [← hr]
  change planarMeshTriangle w '' standardCoordinateTriangle = convexHull ℝ (range w)
  apply subset_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    rw [← he' ⟨z,hz⟩]
    exact (e ⟨z,hz⟩).property
  · intro z hz
    let q := e.symm ⟨z,hz⟩
    refine ⟨q, q.property, ?_⟩
    rw [← he' q]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)

/-- The positive traversal of a standard parameter edge maps to the
native affine segment in its geometric vertex order. -/
public theorem planarMeshTriangle_coordinateTriangleEdge
    (v : Fin 3 → Plane) (i : Fin 3) (t : ℝ) :
    planarMeshTriangle v (coordinateTriangleEdge i t) =
      lineMap (v i) (v (finRotate 3 i)) t := by
  fin_cases i <;>
  ext <;>
  simp [planarMeshTriangle_apply, coordinateTriangleEdge, lineMap_apply,
    show finRotate 3 (0 : Fin 3) = 1 from rfl, show finRotate 3 (1 : Fin 3) = 2 from rfl,
    show finRotate 3 (2 : Fin 3) = 0 from rfl] <;> ring


private theorem planarMeshTriangle_mem_hull (a b c : Plane) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 1) :
    planarMeshTriangle ![a,b,c] (x,y) ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
  have hRange : range (![a,b,c] : Fin 3 → Plane) = {a,b,c} := by
    ext w
    simp
    tauto
  let weights : Fin 3 → ℝ := ![1-x-y,x,y]
  have hsum : ∑ i : Fin 3, weights i = 1 := by
    rw [Fin.sum_univ_three]
    change (1-x-y)+x+y = 1
    ring
  have hn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ weights i := by
    intro i _
    fin_cases i
    · change 0 ≤ 1-x-y
      linarith
    · exact hx
    · exact hy
  rw [← hRange]
  have h := affineCombination_mem_convexHull (v := ![a,b,c]) hn hsum
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at h
  simpa [planarMeshTriangle_apply, weights, Fin.sum_univ_three] using h

private theorem planarCross_of_lineMap (a b : Plane) (t : ℝ) :
    planarEdgeCross (b-a) (lineMap a b t-a) = 0 := by
  simp [planarEdgeCross, lineMap_apply]
  ring

private theorem exists_overlap_of_two_left_triangles (a b c d : Plane)
    (hc : 0 < planarEdgeCross (b-a) (c-a)) (hd : 0 < planarEdgeCross (b-a) (d-a)) :
    ∃ z ∈ convexHull ℝ ({a,b,c} : Set Plane),
      z ∈ convexHull ℝ ({a,b,d} : Set Plane) ∧ 0 < planarEdgeCross (b-a) (z-a) := by
  let U := b-a
  let V := c-a
  let W := d-a
  let alpha := planarEdgeCross W V / planarEdgeCross U V
  let μ := planarEdgeCross U W / planarEdgeCross U V
  have hμ : 0 < μ := div_pos hd hc
  have hLin : W = alpha • U + μ • V := by
    apply Prod.ext
    · change W.1 = alpha * U.1 + μ * V.1
      dsimp only [alpha, μ]
      field_simp [show planarEdgeCross U V ≠ 0 from hc.ne']
      simp only [planarEdgeCross]
      ring
    · change W.2 = alpha * U.2 + μ * V.2
      dsimp only [alpha, μ]
      field_simp [show planarEdgeCross U V ≠ 0 from hc.ne']
      simp only [planarEdgeCross]
      ring
  have hX : ContinuousAt (fun t : ℝ ↦ 1/2 + t*alpha) 0 := by fun_prop
  have hY : ContinuousAt (fun t : ℝ ↦ (1/2 + t*alpha) + t*μ) 0 := by fun_prop
  have hLt : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1/2 :=
    continuousAt_id.eventually_lt continuousAt_const (by norm_num)
  have hN : ∀ᶠ t in 𝓝 (0 : ℝ), (0 : ℝ) < 1/2 + t*alpha ∧ (1/2 + t*alpha) + t*μ < 1 ∧ t < 1/2 :=
    (continuousAt_const.eventually_lt hX (by norm_num)).and
      ((hY.eventually_lt continuousAt_const (by norm_num)).and hLt)
  obtain ⟨t, ⟨hx, hs, hLt⟩, (ht : 0 < t)⟩ :=
    ((hN.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[Ioi (0 : ℝ)] 0)).exists
  let z := planarMeshTriangle ![a,b,d] (1/2,t)
  have hz : z = planarMeshTriangle ![a,b,c] (1/2 + t*alpha,t*μ) := by
    change a + ((1/2 : ℝ) • U + t • W) = a + (((1/2 + t*alpha : ℝ)) • U + (t*μ) • V)
    rw [hLin, smul_add, smul_smul, smul_smul, add_smul, add_assoc]
  have hzCross : planarEdgeCross U (z-a) = t * planarEdgeCross U W := by
    change planarEdgeCross U ((a + ((1/2 : ℝ) • U + t • W))-a) = _
    simp [planarEdgeCross]
    ring
  refine ⟨z, ?_, planarMeshTriangle_mem_hull a b d (1/2) t (by norm_num) ht.le (by linarith), ?_⟩
  · rw [hz]
    exact planarMeshTriangle_mem_hull a b c _ _ hx.le (mul_nonneg ht.le hμ.le) hs.le
  · change 0 < planarEdgeCross U (z-a)
    rw [hzCross]
    exact mul_pos ht hd

/-- Two distinct actual triangles sharing an edge cannot both have their
third vertex on the left of the same directed edge. -/
public theorem not_both_left_of_shared_planar_mesh_edge
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {a b c d : Plane}
    (hs : ({a,b,c} : Finset Plane) ∈ K.faces) (ht : ({a,b,d} : Finset Plane) ∈ K.faces)
    (hcd : c ≠ d) :
    ¬ (0 < planarEdgeCross (b-a) (c-a) ∧ 0 < planarEdgeCross (b-a) (d-a)) := by
  rintro ⟨hc, hd⟩
  have hInter : ({a,b,c} : Finset Plane) ∩ {a,b,d} = {a,b} := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ha | hb | hzc, ha' | hb' | hzd⟩ <;>
        first | exact Or.inl (by assumption) | exact Or.inr (by assumption) |
          exact (hcd (hzc.symm.trans hzd)).elim
    · rintro (ha | hb)
      · exact ⟨Or.inl ha, Or.inl ha⟩
      · exact ⟨Or.inr (Or.inl hb), Or.inr (Or.inl hb)⟩
  obtain ⟨z, hzS, hzT, hzPos⟩ := exists_overlap_of_two_left_triangles a b c d hc hd
  have hh := K.convexHull_inter_convexHull hs ht
  rw [← Finset.coe_inter, hInter] at hh
  have hzSeg : z ∈ segment ℝ a b := by
    rw [← convexHull_pair]
    have hm : z ∈ convexHull ℝ (({a,b} : Finset Plane) : Set Plane) := hh ▸
      ⟨by simpa only [Finset.coe_insert, Finset.coe_singleton] using hzS,
        by simpa only [Finset.coe_insert, Finset.coe_singleton] using hzT⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hm
  obtain ⟨t, _, rfl⟩ := (segment_eq_image_lineMap ℝ a b).subset hzSeg
  rw [planarCross_of_lineMap] at hzPos
  exact lt_irrefl 0 hzPos

private theorem planarMesh_pos_cyclic (v : Fin 3 → Plane)
    (h : 0 < planarEdgeCross (v 1-v 0) (v 2-v 0)) (i : Fin 3) :
    0 < planarEdgeCross (v (finRotate 3 i)-v i)
      (v (finRotate 3 (finRotate 3 i))-v i) := by
  have he : planarEdgeCross (v (finRotate 3 i)-v i) (v (finRotate 3 (finRotate 3 i))-v i) =
      planarEdgeCross (v 1-v 0) (v 2-v 0) := by
    fin_cases i
    · rfl
    · change planarEdgeCross (v 2-v 1) (v 0-v 1) = _
      simp only [planarEdgeCross, Prod.fst_sub, Prod.snd_sub]
      ring
    · change planarEdgeCross (v 0-v 2) (v 1-v 2) = _
      simp only [planarEdgeCross, Prod.fst_sub, Prod.snd_sub]
      ring
  rwa [he]

private theorem mesh_vertices_eq_cyclic
    {s : Finset Plane} [DecidableEq Plane] (v : Fin 3 ≃ s) (i : Fin 3) :
    s = {(v i).val, (v (finRotate 3 i)).val, (v (finRotate 3 (finRotate 3 i))).val} := by
  ext p
  constructor
  · intro hp
    let j := v.symm ⟨p,hp⟩
    have hj : (v j).val = p := congrArg Subtype.val (v.apply_symm_apply ⟨p,hp⟩)
    rw [← hj]
    have hIdx : ∀ (i j : Fin 3), j = i ∨ j = finRotate 3 i ∨ j = finRotate 3 (finRotate 3 i) := by decide
    rcases hIdx i j with h | h | h <;> rw [h] <;> simp
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    all_goals exact (v _).property

/-- Distinct positive faces that share an actual edge traverse it in
opposite geometric vertex order. -/
public theorem opposed_vertex_order_of_shared_planar_mesh_edge
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {s t : Finset Plane}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hne : s ≠ t)
    (v : Fin 3 ≃ s) (w : Fin 3 ≃ t)
    (hv : 0 < planarEdgeCross ((v 1).val - (v 0).val) ((v 2).val - (v 0).val))
    (hw : 0 < planarEdgeCross ((w 1).val - (w 0).val) ((w 2).val - (w 0).val))
    (i j : Fin 3)
    (hEdge : ({(v i).val,(v (finRotate 3 i)).val} : Finset Plane) =
      {(w j).val,(w (finRotate 3 j)).val}) :
    (v i).val = (w (finRotate 3 j)).val ∧ (v (finRotate 3 i)).val = (w j).val := by
  let a := (v i).val
  let b := (v (finRotate 3 i)).val
  let c := (v (finRotate 3 (finRotate 3 i))).val
  let p := (w j).val
  let q := (w (finRotate 3 j)).val
  let d := (w (finRotate 3 (finRotate 3 j))).val
  have hc : 0 < planarEdgeCross (b-a) (c-a) := planarMesh_pos_cyclic (fun k ↦ (v k).val) hv i
  have hd : 0 < planarEdgeCross (q-p) (d-p) := planarMesh_pos_cyclic (fun k ↦ (w k).val) hw j
  have hab : a ≠ b := by intro he; rw [he, sub_self] at hc; simp [planarEdgeCross] at hc
  have hSame : ¬ (a = p ∧ b = q) := by
    rintro ⟨hap,hbq⟩
    have hS : s = {a,b,c} := mesh_vertices_eq_cyclic v i
    have hT : t = {a,b,d} := by
      have hT' : t = {p,q,d} := mesh_vertices_eq_cyclic w j
      rwa [← hap, ← hbq] at hT'

    have hcd : c ≠ d := by
      intro he
      rw [← he] at hT
      exact hne (hS.trans hT.symm)
    exact not_both_left_of_shared_planar_mesh_edge K
      (hS ▸ hs) (hT ▸ ht) hcd ⟨hc, by simpa only [← hap, ← hbq] using hd⟩
  have ha : a = p ∨ a = q := by
    have : a ∈ ({p,q} : Finset Plane) := by rw [← hEdge]; simp [a]
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hb : b = p ∨ b = q := by
    have : b ∈ ({p,q} : Finset Plane) := by rw [← hEdge]; simp [b]
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · exact (hSame ⟨ha,hb⟩).elim
  · exact ⟨ha,hb⟩
  · exact (hab (ha.trans hb.symm)).elim

/-- The exact affine common-edge parameters of two positive mesh faces
agree after the reversal (t \mapsto 1-t). -/
public theorem planarMeshTriangle_reverse_on_shared_edge
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {s t : Finset Plane}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hne : s ≠ t)
    (v : Fin 3 ≃ s) (w : Fin 3 ≃ t)
    (hv : 0 < planarEdgeCross ((v 1).val - (v 0).val) ((v 2).val - (v 0).val))
    (hw : 0 < planarEdgeCross ((w 1).val - (w 0).val) ((w 2).val - (w 0).val))
    (i j : Fin 3)
    (hEdge : ({(v i).val,(v (finRotate 3 i)).val} : Finset Plane) =
      {(w j).val,(w (finRotate 3 j)).val}) (u : ℝ) :
    planarMeshTriangle (fun k ↦ (v k).val) (coordinateTriangleEdge i u) =
      planarMeshTriangle (fun k ↦ (w k).val) (coordinateTriangleEdge j (1-u)) := by
  obtain ⟨ha,hb⟩ := opposed_vertex_order_of_shared_planar_mesh_edge K hs ht hne v w hv hw i j hEdge
  rw [planarMeshTriangle_coordinateTriangleEdge, planarMeshTriangle_coordinateTriangleEdge, ha, hb]
  ext <;> simp [lineMap_apply] <;> ring

end LeanGeometry.Ilmanen1995

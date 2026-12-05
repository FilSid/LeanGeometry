module

public import LeanGeometry.Ilmanen1995.OrientedPlanarMesh
import Mathlib.Analysis.Convex.Join

/-! # The local half-plane model of a native mesh edge -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Geometry Set
open scoped Topology

local notation "Plane" => ℝ × ℝ

private theorem exists_mesh_triangle_coordinates (a b c : Plane) {z : Plane}
    (hz : z ∈ convexHull ℝ ({a,b,c} : Set Plane)) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧ z = planarMeshTriangle ![a,b,c] (x,y) := by
  rw [convexHull_insert (Set.insert_nonempty b {c}), convexHull_pair, mem_convexJoin] at hz
  obtain ⟨u, hu, v, hv, hz⟩ := hz
  have hua : u = a := hu
  subst u
  obtain ⟨p,q,hp,hq,hpq,rfl⟩ := hv
  obtain ⟨α,β,hα,hβ,hαβ,rfl⟩ := hz
  have hadd : β*p+β*q = β := by rw [← mul_add, hpq, mul_one]
  refine ⟨β*p,β*q,mul_nonneg hβ hp,mul_nonneg hβ hq, by linarith,?_⟩
  have hFirst : 1 - β*p - β*q = α := by linarith
  rw [planarMeshTriangle_apply]
  change α • a + β • (p • b + q • c) = (1 - β*p - β*q) • a + (β*p) • b + (β*q) • c
  rw [hFirst, smul_add, smul_smul, smul_smul, add_assoc]

private theorem planarMeshTriangle_cross_left (a b c : Plane) (x y : ℝ) :
    planarEdgeCross (b-a) (planarMeshTriangle ![a,b,c] (x,y)-a) =
      y * planarEdgeCross (b-a) (c-a) := by
  change planarEdgeCross (b-a) ((a + (x • (b-a) + y • (c-a)))-a) = _
  simp [planarEdgeCross]
  ring

private theorem affine_triangle_decomp (a b c z : Plane)
    (h : planarEdgeCross (b-a) (c-a) ≠ 0) :
    let β := planarEdgeCross (z-a) (c-a) / planarEdgeCross (b-a) (c-a)
    let γ := planarEdgeCross (b-a) (z-a) / planarEdgeCross (b-a) (c-a)
    z = planarMeshTriangle ![a,b,c] (β,γ) := by
  dsimp only
  apply Prod.ext
  · change z.1 = a.1 + (planarEdgeCross (z-a) (c-a) / planarEdgeCross (b-a) (c-a) * (b.1-a.1) +
        planarEdgeCross (b-a) (z-a) / planarEdgeCross (b-a) (c-a) * (c.1-a.1))
    field_simp [h]
    simp only [planarEdgeCross, Prod.fst_sub, Prod.snd_sub]
    ring
  · change z.2 = a.2 + (planarEdgeCross (z-a) (c-a) / planarEdgeCross (b-a) (c-a) * (b.2-a.2) +
        planarEdgeCross (b-a) (z-a) / planarEdgeCross (b-a) (c-a) * (c.2-a.2))
    field_simp [h]
    simp only [planarEdgeCross, Prod.fst_sub, Prod.snd_sub]
    ring

private theorem mesh_triangle_mem_of_coordinates (a b c : Plane) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y≤1) :
    planarMeshTriangle ![a,b,c] (x,y) ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
  rw [planarMeshTriangle_apply]
  change (1-x-y) • a + x • b + y • c ∈ convexHull ℝ ({a,b,c} : Set Plane)
  rw [convexHull_insert (Set.insert_nonempty b {c}), convexHull_pair, mem_convexJoin]
  by_cases hd : x+y = 0
  · have h₀ : x = 0 := by linarith
    have h₁ : y = 0 := by linarith
    refine ⟨a, mem_singleton a, b, left_mem_segment ℝ b c, 1, 0, zero_le_one, le_rfl, by norm_num, ?_⟩
    simp [h₀,h₁]
  · have hpos : 0 < x+y := lt_of_le_of_ne (by positivity) (Ne.symm hd)
    let z := (x/(x+y)) • b + (y/(x+y)) • c
    have hzs : z ∈ segment ℝ b c := by
      refine ⟨x/(x+y), y/(x+y), div_nonneg hx hpos.le, div_nonneg hy hpos.le, ?_, rfl⟩
      rw [← add_div, div_self hd]
    refine ⟨a, mem_singleton a, z, hzs, 1-x-y, x+y, by linarith, hpos.le, by ring, ?_⟩
    simp only [z, smul_add, smul_smul, ← mul_div_assoc, mul_div_cancel_left₀ _ hd]
    abel

/-- At every interior point of an actual affine edge, the incident
triangle coincides locally with the closed half-plane on its left. -/
public theorem eventually_mem_planar_triangle_iff_left_of_inner_edge (a b c : Plane)
    (hc : 0 < planarEdgeCross (b-a) (c-a)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ z in 𝓝 (lineMap a b t), z ∈ convexHull ℝ ({a,b,c} : Set Plane) ↔
      0 ≤ planarEdgeCross (b-a) (z-a) := by
  let β (z : Plane) := planarEdgeCross (z-a) (c-a) / planarEdgeCross (b-a) (c-a)
  let γ (z : Plane) := planarEdgeCross (b-a) (z-a) / planarEdgeCross (b-a) (c-a)
  have hβ : Continuous β := by unfold β planarEdgeCross; fun_prop
  have hγ : Continuous γ := by unfold γ planarEdgeCross; fun_prop
  have eβ : β (lineMap a b t) = t := by
    unfold β
    apply (div_eq_iff hc.ne').mpr
    simp [planarEdgeCross, lineMap_apply]
    ring
  have eγ : γ (lineMap a b t) = 0 := by
    unfold γ
    apply (div_eq_iff hc.ne').mpr
    simp [planarEdgeCross, lineMap_apply]
    ring
  have hzero : ∀ᶠ z in 𝓝 (lineMap a b t), (0 : ℝ) < β z :=
    continuousAt_const.eventually_lt hβ.continuousAt (by rw [eβ]; exact ht.1)
  have hone : ∀ᶠ z in 𝓝 (lineMap a b t), β z + γ z < 1 :=
    (hβ.add hγ).continuousAt.eventually_lt continuousAt_const (by change β (lineMap a b t) + γ (lineMap a b t) < 1; rw [eβ,eγ,add_zero]; exact ht.2)
  filter_upwards [hzero,hone] with z hz₀ hz₁
  constructor
  · intro h
    obtain ⟨x,y,_,hy,_,he⟩ := exists_mesh_triangle_coordinates a b c h
    rw [he, planarMeshTriangle_cross_left]
    exact mul_nonneg hy hc.le
  · intro hz
    rw [affine_triangle_decomp a b c z hc.ne']
    exact mesh_triangle_mem_of_coordinates _ _ _ _ _ hz₀.le (div_nonneg hz hc.le) hz₁.le


private theorem planarCross_reverse (a b z : Plane) :
    planarEdgeCross (a-b) (z-b) = -planarEdgeCross (b-a) (z-a) := by
  simp only [planarEdgeCross, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Two actual incident faces on opposite sides make each relative
interior point of their common edge an interior point of the mesh. -/
public theorem mem_interior_mesh_of_opposite_incident_triangles
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {a b c d : Plane}
    (hc : ({a,b,c} : Finset Plane) ∈ K.faces) (hd : ({a,b,d} : Finset Plane) ∈ K.faces)
    (hLeft : 0 < planarEdgeCross (b-a) (c-a)) (hRight : planarEdgeCross (b-a) (d-a) < 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    lineMap a b t ∈ interior K.space := by
  have hd' : 0 < planarEdgeCross (a-b) (d-b) := by
    rw [planarCross_reverse]
    exact neg_pos.mpr hRight
  have ht' : 1-t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
  have hRev : lineMap b a (1-t) = lineMap a b t := by
    ext <;> simp [lineMap_apply] <;> ring
  have hL := eventually_mem_planar_triangle_iff_left_of_inner_edge a b c hLeft ht
  have hR := eventually_mem_planar_triangle_iff_left_of_inner_edge b a d hd' ht'
  rw [hRev] at hR
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hL,hR] with z hzL hzR
  rcases le_total (planarEdgeCross (b-a) (z-a)) 0 with hz | hz
  · apply K.convexHull_subset_space hd
    have h := hzR.mpr (by rw [planarCross_reverse]; exact neg_nonneg.mpr hz)
    simpa only [Finset.coe_insert, Finset.coe_singleton, Set.insert_comm] using h
  · exact K.convexHull_subset_space hc (by simpa only [Finset.coe_insert, Finset.coe_singleton] using hzL.mpr hz)


/-- Three distinct actual mesh vertices of one face are noncollinear. -/
public theorem planarMeshCross_ne_zero_of_triangle_face
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {a b c : Plane}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hs : ({a,b,c} : Finset Plane) ∈ K.faces) :
    planarEdgeCross (b-a) (c-a) ≠ 0 := by
  let v : Fin 3 → Plane := ![a,b,c]
  have hv (i : Fin 3) : v i ∈ ({a,b,c} : Finset Plane) := by fin_cases i <;> simp [v]
  let e : Fin 3 ↪ ↥({a,b,c} : Finset Plane) := ⟨fun i ↦ ⟨v i,hv i⟩, by
    intro i j h
    have he : v i = v j := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> simp_all [v, Ne.symm hab, Ne.symm hca, Ne.symm hcb]⟩
  have hInd : AffineIndependent ℝ v := (K.indep hs).comp_embedding e
  let k : Fin 2 ↪ {j : Fin 3 // j ≠ 0} :=
    ⟨fun i ↦ ⟨i.succ, Fin.succ_ne_zero _⟩, fun i j h ↦ Fin.succ_injective _ (congrArg Subtype.val h)⟩
  have h := ((affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hInd).comp k k.injective
  have hEq : (fun i : Fin 2 ↦ v (k i) -ᵥ v 0) = ![b-a,c-a] := by
    funext i
    fin_cases i <;> rfl
  change LinearIndependent ℝ (fun i : Fin 2 ↦ v (k i) -ᵥ v 0) at h
  rw [hEq] at h
  have hSpan := h.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_prod])
  have hd := (Module.Basis.is_basis_iff_det (Module.Basis.finTwoProd ℝ)).mp ⟨h, hSpan⟩
  rw [basis_det_finTwoProd_eq_planarEdgeCross] at hd
  exact hd.ne_zero

private theorem all_faces_containing_edge_extend_triangle
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {a b : Plane} (hab : a ≠ b)
    (hPure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (hEdge : ({a,b} : Finset Plane) ∈ K.faces) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ({a,b,c} : Finset Plane) ∈ K.faces := by
  obtain ⟨s, hs, he, hsCard⟩ := hPure _ hEdge
  have hCard : (s \ ({a,b} : Finset Plane)).card = 1 := by
    rw [Finset.card_sdiff_of_subset he, hsCard, Finset.card_pair hab]
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hCard
  have hcm : c ∈ s \ ({a,b} : Finset Plane) := by rw [hc]; exact Finset.mem_singleton_self _
  have hne : c ≠ a ∧ c ≠ b := by simpa using (Finset.mem_sdiff.mp hcm).2
  refine ⟨c,hne.1,hne.2,?_⟩
  have hEq := (Finset.union_sdiff_of_subset he).symm
  rw [hc] at hEq
  rw [hEq] at hs
  simpa only [Finset.insert_union, Finset.singleton_union] using hs

/-- The relative interior of a frontier edge of an actual pure planar mesh
has exactly one incident triangular face, expressed by its third vertex. -/
public theorem existsUnique_mesh_triangle_at_frontier_edge
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {a b : Plane} (hab : a ≠ b)
    (hPure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (hEdge : ({a,b} : Finset Plane) ∈ K.faces) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hFront : lineMap a b t ∈ frontier K.space) :
    ∃! c, c ≠ a ∧ c ≠ b ∧ ({a,b,c} : Finset Plane) ∈ K.faces := by
  obtain ⟨c,hca,hcb,hc⟩ := all_faces_containing_edge_extend_triangle K hab hPure hEdge
  refine ⟨c,⟨hca,hcb,hc⟩, ?_⟩
  rintro d ⟨hda,hdb,hd⟩
  by_contra hdc
  have hcnz := planarMeshCross_ne_zero_of_triangle_face K hab hca hcb hc
  have hdnz := planarMeshCross_ne_zero_of_triangle_face K hab hda hdb hd
  rcases lt_or_gt_of_ne hcnz with hcn | hcp <;> rcases lt_or_gt_of_ne hdnz with hdn | hdp
  · have hC : ({b,a,c} : Finset Plane) ∈ K.faces := by rwa [Finset.insert_comm]
    have hD : ({b,a,d} : Finset Plane) ∈ K.faces := by rwa [Finset.insert_comm]
    apply not_both_left_of_shared_planar_mesh_edge K hC hD (Ne.symm hdc)
    rw [planarCross_reverse a b c, planarCross_reverse a b d]
    exact ⟨neg_pos.mpr hcn, neg_pos.mpr hdn⟩
  · exact hFront.2 (mem_interior_mesh_of_opposite_incident_triangles K hd hc hdp hcn ht)
  · exact hFront.2 (mem_interior_mesh_of_opposite_incident_triangles K hc hd hcp hdn ht)
  · exact not_both_left_of_shared_planar_mesh_edge K hc hd (Ne.symm hdc) ⟨hcp,hdp⟩

private theorem common_edge_subset_of_inner_point_in_face
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {a b : Plane} (hab : a ≠ b)
    (hEdge : ({a,b} : Finset Plane) ∈ K.faces) {s : Finset Plane} (hs : s ∈ K.faces)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : lineMap a b t ∈ convexHull ℝ (s : Set Plane)) : ({a,b} : Finset Plane) ⊆ s := by
  let e : Finset Plane := {a,b}
  have he : lineMap a b t ∈ convexHull ℝ (e : Set Plane) := by
    rw [show (e : Set Plane) = {a,b} from by simp [e], convexHull_pair]
    exact lineMap_mem_segment ℝ a b ⟨ht.1.le,ht.2.le⟩
  have hI : lineMap a b t ∈ convexHull ℝ ((e ∩ s : Finset Plane) : Set Plane) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hEdge hs]
    exact ⟨he,h⟩
  by_contra hnot
  have hlt : (e ∩ s).card < 2 := by
    rw [← Finset.card_pair hab]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
    exact fun heq ↦ hnot (heq ▸ Finset.inter_subset_right)
  rcases (show (e∩s).card = 0 ∨ (e∩s).card = 1 by omega) with hz | ho
  · rw [Finset.card_eq_zero.mp hz, Finset.coe_empty, convexHull_empty] at hI
    exact hI
  · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp ho
    rw [hv, Finset.coe_singleton, convexHull_singleton] at hI
    have hve : v ∈ e := Finset.inter_subset_left (show v ∈ e∩s by rw [hv]; exact Finset.mem_singleton_self _)
    have hvt : lineMap a b t = v := hI
    rcases (show v = a ∨ v = b from by simpa [e] using hve) with ha | hb
    · have hEq : lineMap a b t = lineMap a b (0 : ℝ) := by simpa [ha] using hvt
      exact ht.1.ne' ((lineMap_injective ℝ hab) hEq)
    · have hEq : lineMap a b t = lineMap a b (1 : ℝ) := by simpa [hb] using hvt
      exact ht.2.ne ((lineMap_injective ℝ hab) hEq)

private theorem eventually_mem_mesh_implies_mem_incident_face
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] [Finite K.faces]
    {a b : Plane} (hab : a ≠ b)
    (hPure : ∀ s ∈ K.faces, ∃ u ∈ K.faces, s ⊆ u ∧ u.card = 3)
    (hEdge : ({a,b} : Finset Plane) ∈ K.faces) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ z in 𝓝 (lineMap a b t), z ∈ K.space →
      ∃ c, c ≠ a ∧ c ≠ b ∧ ({a,b,c} : Finset Plane) ∈ K.faces ∧
        z ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
  classical
  let e : Finset Plane := {a,b}
  let J := {s : K.faces // ¬ e ⊆ s.val}
  let bad : Set Plane := ⋃ s : J, convexHull ℝ (s.val.val : Set Plane)
  have hBad : IsClosed bad :=
    (isCompact_iUnion (fun s : J ↦ s.val.val.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hNot : lineMap a b t ∉ bad := by
    intro hx
    obtain ⟨s,hs⟩ := mem_iUnion.mp hx
    exact s.property (common_edge_subset_of_inner_point_in_face K hab hEdge s.val.property ht hs)
  filter_upwards [hBad.isOpen_compl.mem_nhds hNot] with z hz hzK
  obtain ⟨s,hs,hzs⟩ := K.mem_space_iff.mp hzK
  obtain ⟨u,hu,hsu,huc⟩ := hPure s hs
  have hzu := convexHull_mono (Finset.coe_subset.mpr hsu) hzs
  have heu : e ⊆ u := by
    by_contra hn
    exact hz (mem_iUnion.mpr ⟨⟨⟨u,hu⟩, hn⟩, hzu⟩)
  have h₁ : (u \ e).card = 1 := by
    rw [Finset.card_sdiff_of_subset heu, huc, show e.card = 2 from Finset.card_pair hab]
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp h₁
  have hcOut : c ∉ e := (Finset.mem_sdiff.mp (show c ∈ u \ e by rw [hc]; exact Finset.mem_singleton_self _)).2
  have hca : c ≠ a ∧ c ≠ b := by simpa [e] using hcOut
  have hEq := (Finset.union_sdiff_of_subset heu).symm
  rw [hc] at hEq
  have hEq' : u = {a,b,c} := by
    simpa only [e, Finset.insert_union, Finset.singleton_union] using hEq
  have hmem : z ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
    rw [hEq'] at hzu
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hzu
  exact ⟨c,hca.1,hca.2,hEq' ▸ hu,hmem⟩

/-- For any finite pure mesh, each interior point of a mesh edge has one
incident triangle on each side of the edge. -/
public theorem exists_mesh_triangles_on_both_sides_of_interior_edge
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] [Finite K.faces]
    {a b : Plane} (hab : a ≠ b)
    (hPure : ∀ s ∈ K.faces, ∃ u ∈ K.faces, s ⊆ u ∧ u.card = 3)
    (hEdge : ({a,b} : Finset Plane) ∈ K.faces) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hInt : lineMap a b t ∈ interior K.space) :
    (∃! c, c ≠ a ∧ c ≠ b ∧ ({a,b,c} : Finset Plane) ∈ K.faces ∧
      0 < planarEdgeCross (b-a) (c-a)) ∧
    (∃! c, c ≠ a ∧ c ≠ b ∧ ({a,b,c} : Finset Plane) ∈ K.faces ∧
      planarEdgeCross (b-a) (c-a) < 0) := by
  let q := lineMap a b t
  let C (z : Plane) := planarEdgeCross (b-a) (z-a)
  have hq : C q = 0 := by
    change planarEdgeCross (b-a) (lineMap a b t-a) = 0
    simp [planarEdgeCross,lineMap_apply]
    ring
  let n := planarEdgeLeftNormal (b-a)
  have hn : 0 < planarEdgeCross (b-a) n := planarEdgeCross_leftNormal_pos (sub_ne_zero.mpr (Ne.symm hab))
  have hAlong (s : ℝ) : C (q + s • n) = s * planarEdgeCross (b-a) n := by
    change planarEdgeCross (b-a) (q+s•n-a) = _
    have he : planarEdgeCross (b-a) (q+s•n-a) = C q + s * planarEdgeCross (b-a) n := by
      change (b-a).1 * (q.2 + s*n.2-a.2) - (b-a).2 * (q.1 + s*n.1-a.1) =
        ((b-a).1 * (q.2-a.2) - (b-a).2 * (q.1-a.1)) +
          s * ((b-a).1 * n.2 - (b-a).2 * n.1)
      ring
    rw [he,hq,zero_add]
  have hChoose : ∀ᶠ z in 𝓝 q, ∃ c, c ≠ a ∧ c ≠ b ∧ ({a,b,c} : Finset Plane) ∈ K.faces ∧
      z ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
    filter_upwards [eventually_mem_mesh_implies_mem_incident_face K hab hPure hEdge ht,
      (mem_interior_iff_mem_nhds.mp hInt : K.space ∈ 𝓝 q)] with z hz hzs
    exact hz hzs
  have hchoose (v : Plane) : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ c, c ≠ a ∧ c ≠ b ∧
      ({a,b,c} : Finset Plane) ∈ K.faces ∧ q + s • v ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
    have hCont : ContinuousAt (fun s : ℝ ↦ q + s • v) 0 := by fun_prop
    exact hCont.eventually (by simpa only [zero_smul,add_zero] using hChoose)
  obtain ⟨p, ⟨c,hca,hcb,hc,hpc⟩, (hp : 0 < p)⟩ :=
    (((hchoose n).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[Ioi (0 : ℝ)] 0)).exists
  obtain ⟨s, ⟨d,hda,hdb,hd,hsd⟩, (hs : 0 < s)⟩ :=
    (((hchoose (-n)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[Ioi (0 : ℝ)] 0)).exists
  have hcpos : 0 < C c := by
    obtain ⟨x,y,_,hy,_,he⟩ := exists_mesh_triangle_coordinates a b c hpc
    have hcross : 0 < C (q + p • n) := by rw [hAlong]; exact mul_pos hp hn
    rw [he, show C (planarMeshTriangle ![a,b,c] (x,y)) =
      y * C c from planarMeshTriangle_cross_left a b c x y] at hcross
    by_contra! hn
    exact hcross.not_ge (mul_nonpos_of_nonneg_of_nonpos hy hn)
  have hdneg : C d < 0 := by
    obtain ⟨x,y,_,hy,_,he⟩ := exists_mesh_triangle_coordinates a b d hsd
    have hcross : C (q + s • (-n)) < 0 := by
      rw [smul_neg, ← neg_smul, hAlong]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) hn
    rw [he, show C (planarMeshTriangle ![a,b,d] (x,y)) =
      y * C d from planarMeshTriangle_cross_left a b d x y] at hcross
    by_contra! hn
    exact hcross.not_ge (mul_nonneg hy hn)
  refine ⟨⟨c,⟨hca,hcb,hc,hcpos⟩,?_⟩,⟨d,⟨hda,hdb,hd,hdneg⟩,?_⟩⟩
  · rintro u ⟨_,_,hu,huPos⟩
    by_contra huc
    exact not_both_left_of_shared_planar_mesh_edge K hc hu (Ne.symm huc) ⟨hcpos,huPos⟩
  · rintro u ⟨_,_,hu,huNeg⟩
    by_contra hud
    have hD : ({b,a,d} : Finset Plane) ∈ K.faces := by rwa [Finset.insert_comm]
    have hU : ({b,a,u} : Finset Plane) ∈ K.faces := by rwa [Finset.insert_comm]
    apply not_both_left_of_shared_planar_mesh_edge K hD hU (Ne.symm hud)
    rw [planarCross_reverse a b d,planarCross_reverse a b u]
    exact ⟨neg_pos.mpr hdneg,neg_pos.mpr huNeg⟩

end LeanGeometry.Ilmanen1995

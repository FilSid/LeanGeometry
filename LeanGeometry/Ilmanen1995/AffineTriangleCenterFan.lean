module

public import LeanGeometry.Ilmanen1995.OrientedPlanarMesh
public import LeanGeometry.Ilmanen1995.RefinedCyclicSuccessor
import all LeanGeometry.Ilmanen1995.PolygonAnnulusTopEdgeFan
import Mathlib.Tactic.FieldSimp

/-! # Independent refinements of the three original edges of a core triangle -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "I" => Icc (0 : ℝ) 1

private def fanWeight (i : Fin 3) (z : Plane) : ℝ := ![1-z.1-z.2,z.1,z.2] i

private theorem fanWeight_zero (z : Plane) : fanWeight 0 z = 1-z.1-z.2 := rfl
private theorem fanWeight_one (z : Plane) : fanWeight 1 z = z.1 := rfl
private theorem fanWeight_two (z : Plane) : fanWeight 2 z = z.2 := rfl

private theorem fanWeight_sum (z : Plane) : ∑ i, fanWeight i z = 1 := by
  rw [Fin.sum_univ_three,fanWeight_zero,fanWeight_one,fanWeight_two]
  ring

private theorem fanWeight_nonneg_iff (z : Plane) :
    (∀ i, 0 ≤ fanWeight i z) ↔ z ∈ Δ := by
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    rw [fanWeight_zero] at h₀
    rw [fanWeight_one] at h₁
    rw [fanWeight_two] at h₂
    exact ⟨⟨h₁,by linarith⟩,h₂,by linarith⟩
  · rintro ⟨⟨hx,_⟩,hy,hxy⟩ i
    fin_cases i
    · change 0 ≤ 1-z.1-z.2
      linarith
    · exact hx
    · exact hy

private theorem fanWeight_lineMap (i : Fin 3) (c z : Plane) (t : ℝ) :
    fanWeight i (lineMap c z t) = (1-t)*fanWeight i c + t*fanWeight i z := by
  fin_cases i
  · simp [fanWeight,lineMap_apply_module,smul_eq_mul]
    ring
  · simp [fanWeight,lineMap_apply_module,smul_eq_mul]
  · simp [fanWeight,lineMap_apply_module,smul_eq_mul]

private theorem fanWeight_pos (c : Plane) (hx : 0 < c.1) (hy : 0 < c.2)
    (hxy : c.1+c.2 < 1) (i : Fin 3) : 0 < fanWeight i c := by
  fin_cases i
  · change 0 < 1-c.1-c.2
    linarith
  · exact hx
  · exact hy

private def referenceRim : Set Plane := {z | z ∈ Δ ∧ ∃ i, fanWeight i z = 0}

private theorem referenceRim_eq : referenceRim = ⋃ i : Fin 3, coordinateTriangleEdge i '' I := by
  ext z
  constructor
  · rintro ⟨hz,⟨i,hi⟩⟩
    obtain ⟨hx,hy,hxy⟩ := hz
    apply mem_iUnion.mpr
    fin_cases i
    · change 1-z.1-z.2 = 0 at hi
      exact ⟨1,z.2,⟨hy, by linarith [hx.1]⟩,
        Prod.ext (by change 1-z.2=z.1; linarith) rfl⟩
    · change z.1 = 0 at hi
      exact ⟨2,1-z.2,⟨by linarith [hx.1],by linarith⟩,
        Prod.ext hi.symm (by change 1-(1-z.2)=z.2; ring)⟩
    · change z.2 = 0 at hi
      exact ⟨0,z.1,hx,Prod.ext rfl hi.symm⟩
  · intro h
    obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp h
    refine ⟨coordinateTriangleEdge_mem i ht,?_⟩
    fin_cases i
    · exact ⟨2,rfl⟩
    · exact ⟨0,by change 1-(1-t)-t=0; ring⟩
    · exact ⟨1,rfl⟩

private theorem edge_affine (i : Fin 3) (a b t : ℝ) :
    lineMap (coordinateTriangleEdge i a) (coordinateTriangleEdge i b) t =
      coordinateTriangleEdge i (lineMap a b t) := by
  fin_cases i <;> ext <;> simp [coordinateTriangleEdge,lineMap_apply_module,smul_eq_mul] <;> ring

private theorem edge_subsegment (i : Fin 3) {a b : ℝ} (hab : a ≤ b) :
    segment ℝ (coordinateTriangleEdge i a) (coordinateTriangleEdge i b) =
      coordinateTriangleEdge i '' Icc a b := by
  rw [← segment_eq_Icc hab,segment_eq_image_lineMap ℝ a b,
    segment_eq_image_lineMap ℝ (coordinateTriangleEdge i a) (coordinateTriangleEdge i b),
    image_image]
  congr 1
  funext t
  exact edge_affine i a b t

private theorem exists_center_ray_to_referenceRim {c z : Plane}
    (hc : ∀ i, 0 < fanWeight i c) (hz : z ∈ Δ) :
    ∃ w ∈ referenceRim, ∃ s ∈ I, lineMap c w s = z := by
  let ratio (i : Fin 3) := fanWeight i z / fanWeight i c
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ ratio Finset.univ_nonempty
  let m := ratio i
  have hm₀ : 0 ≤ m := div_nonneg ((fanWeight_nonneg_iff z).mpr hz i) (hc i).le
  have hm (j : Fin 3) : m * fanWeight j c ≤ fanWeight j z :=
    (le_div_iff₀ (hc j)).mp (hi j (Finset.mem_univ j))
  have hm₁ : m ≤ 1 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hm j)
    rw [← Finset.mul_sum,fanWeight_sum,fanWeight_sum,mul_one] at h
    exact h
  by_cases h : m = 1
  · have h' (j) : fanWeight j c ≤ fanWeight j z := by simpa only [h,one_mul] using hm j
    have hz' : z = c := by
      have h₀ := h' 0
      have h₁ := h' 1
      have h₂ := h' 2
      simp only [fanWeight_zero,fanWeight_one,fanWeight_two] at h₀ h₁ h₂
      exact Prod.ext (by linarith) (by linarith)
    refine ⟨(0,0),?_,0,by norm_num, (lineMap_apply_zero c _).trans hz'.symm⟩
    exact ⟨by norm_num [standardCoordinateTriangle],2,rfl⟩
  · let s := 1-m
    have hs : 0 < s := sub_pos.mpr (lt_of_le_of_ne hm₁ h)
    let w := lineMap c z (1/s)
    have hw (j : Fin 3) : fanWeight j w = (fanWeight j z-m*fanWeight j c)/s := by
      change fanWeight j (lineMap c z (1/s)) = _
      rw [fanWeight_lineMap]
      field_simp [hs.ne']
      dsimp [s]
      ring
    have hwi : fanWeight i w = 0 := by
      have hEq : m * fanWeight i c = fanWeight i z := div_mul_cancel₀ _ (hc i).ne'
      rw [hw, hEq,sub_self,zero_div]
    have hwΔ : w ∈ Δ := (fanWeight_nonneg_iff w).mp
      (fun j ↦ hw j ▸ div_nonneg (sub_nonneg.mpr (hm j)) hs.le)
    refine ⟨w,⟨hwΔ,i,hwi⟩,s,⟨hs.le,sub_le_self _ hm₀⟩,?_⟩
    change lineMap c (lineMap c z (1/s)) s = z
    ext <;> simp [lineMap_apply_module,smul_eq_mul] <;> field_simp [hs.ne'] <;> ring

private theorem center_ray_referenceRim_unique {c x y : Plane}
    (hc : ∀ i, 0 < fanWeight i c) (hx : x ∈ referenceRim) (hy : y ∈ referenceRim)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : lineMap c x s = lineMap c y t) :
    x = y := by
  have compare {x y : Plane} (hx : x ∈ referenceRim) (hy : y ∈ referenceRim)
      {s t : ℝ} (hs : 0 ≤ s) (h : lineMap c x s = lineMap c y t) : t ≤ s := by
    obtain ⟨i,hi⟩ := hy.2
    have he := congrArg (fanWeight i) h
    simp only [fanWeight_lineMap,hi,mul_zero,add_zero] at he
    have hp := mul_nonneg hs ((fanWeight_nonneg_iff _).mpr hx.1 i)
    exact le_of_not_gt (fun hlt ↦ by
      have h' := mul_pos (sub_pos.mpr hlt) (hc i)
      linarith)
  have he := (compare hy hx ht.le h.symm).antisymm (compare hx hy hs.le h)
  subst t
  rw [lineMap_apply_module,lineMap_apply_module] at h
  exact (smul_right_injective Plane hs.ne') (add_left_cancel h)

private theorem center_triangle_image (c a b : Plane) :
    planarMeshTriangle ![c,a,b] '' Δ =
      ⋃ w ∈ segment ℝ a b, segment ℝ c w := by
  have key (s t : ℝ) :
      planarMeshTriangle ![c,a,b] (s*(1-t),s*t) = lineMap c (lineMap a b t) s := by
    ext <;> simp [planarMeshTriangle_apply,lineMap_apply_module,smul_eq_mul] <;> ring
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,hxy,rfl⟩
    obtain ⟨⟨hx,_⟩,hy,hxy⟩ := hxy
    let s := x+y
    have hs₀ : 0 ≤ s := add_nonneg hx hy
    by_cases hs : s = 0
    · have he₁ : x = 0 := by dsimp [s] at hs; linarith
      have he₂ : y = 0 := by dsimp [s] at hs; linarith
      subst x
      subst y
      exact mem_iUnion₂.mpr ⟨a,left_mem_segment ℝ a b,
        (by simpa [planarMeshTriangle_apply] using left_mem_segment ℝ c a)⟩
    · let t := y/s
      have hs' : 0 < s := lt_of_le_of_ne hs₀ (Ne.symm hs)
      have ht : t ∈ I := ⟨div_nonneg hy hs₀,(div_le_one hs').mpr (by dsimp [s]; linarith)⟩
      have hst : s*t = y := by rw [mul_comm]; exact div_mul_cancel₀ _ hs
      have hsu : s*(1-t) = x := by rw [mul_sub,mul_one,hst]; dsimp [s]; ring
      refine mem_iUnion₂.mpr ⟨lineMap a b t,lineMap_mem_segment ℝ _ _ ht,
        ?_⟩
      have he : planarMeshTriangle ![c,a,b] (x,y) = lineMap c (lineMap a b t) s := by
        simpa only [hsu,hst] using key s t
      rw [he]
      exact lineMap_mem_segment ℝ c (lineMap a b t) ⟨hs₀,by dsimp [s]; linarith⟩
  · intro hz
    obtain ⟨w,hw,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨t,ht,rfl⟩ := (segment_eq_image_lineMap ℝ a b).subset hw
    obtain ⟨s,hs,rfl⟩ := (segment_eq_image_lineMap ℝ c (lineMap a b t)).subset hz
    refine ⟨(s*(1-t),s*t),⟨⟨?_,?_⟩,?_,?_⟩,key s t⟩
    · exact mul_nonneg hs.1 (sub_nonneg.mpr ht.2)
    · exact (mul_le_of_le_one_right hs.1 (by linarith [ht.1])).trans hs.2
    · exact mul_nonneg hs.1 ht.1
    · change s*t ≤ 1 - s*(1-t)
      linarith [mul_sub s 1 t,hs.2]

/-- Three independent ordered edge subdivisions of the reference triangle
give an exact positively oriented mesh from any strict interior center.
The outer sides use the original edge parameters under affine restriction.
All face intersections are literal radials above their common outer
points, and consecutive radial sides have opposite normalized paths. -/
public theorem referenceTriangle_centerFan
    (c : Plane) (hx : 0 < c.1) (hy : 0 < c.2) (hxy : c.1+c.2 < 1)
    (n : Fin 3 → ℕ) (hn : ∀ i, 0 < n i) (p : ∀ i, Fin (n i+1) → ℝ)
    (hp : ∀ i, StrictMono (p i)) (h₀ : ∀ i, p i 0 = 0) (h₁ : ∀ i, p i (Fin.last (n i)) = 1) :
    let Child := Σ i : Fin 3, Fin (n i)
    let u (j : Child) := coordinateTriangleEdge j.1 (p j.1 j.2.castSucc)
    let v (j : Child) := coordinateTriangleEdge j.1 (p j.1 j.2.succ)
    let next := refinedChordSuccessor (finRotate 3) n hn
    let A (j : Child) := planarMeshTriangle ![c,u j,v j]
    (⋃ j, A j '' Δ) = Δ ∧
    (∀ j z, 0 < (Module.Basis.finTwoProd ℝ).det
      ![fderiv ℝ (A j) z (1,0),fderiv ℝ (A j) z (0,1)]) ∧
    (∀ j t, A j (coordinateTriangleEdge 1 t) =
      coordinateTriangleEdge j.1 (lineMap (p j.1 j.2.castSucc) (p j.1 j.2.succ) t)) ∧
    (∀ j t, A j (coordinateTriangleEdge 2 t) = A (next j) (coordinateTriangleEdge 0 (1-t))) ∧
    ∀ j k, A j '' Δ ∩ A k '' Δ =
      insert c (⋃ w ∈ segment ℝ (u j) (v j) ∩ segment ℝ (u k) (v k), segment ℝ c w) := by
  intro Child u v next A
  have hc := fanWeight_pos c hx hy hxy
  have hseg (j : Child) : segment ℝ (u j) (v j) =
      coordinateTriangleEdge j.1 '' Icc (p j.1 j.2.castSucc) (p j.1 j.2.succ) :=
    edge_subsegment _ ((hp j.1).monotone (Fin.castSucc_le_succ j.2))
  have hpI (i) (j : Fin (n i+1)) : p i j ∈ I :=
    ⟨h₀ i ▸ (hp i).monotone (Fin.zero_le j),h₁ i ▸ (hp i).monotone (Fin.le_last j)⟩
  have hRim (j : Child) : segment ℝ (u j) (v j) ⊆ referenceRim := by
    rw [referenceRim_eq,hseg]
    have hsub : Icc (p j.1 j.2.castSucc) (p j.1 j.2.succ) ⊆ I :=
      fun _ ht ↦ ⟨(hpI j.1 j.2.castSucc).1.trans ht.1,ht.2.trans (hpI j.1 j.2.succ).2⟩
    exact (image_mono hsub).trans (subset_iUnion (fun i : Fin 3 ↦ coordinateTriangleEdge i '' I) j.1)
  have hFan (j : Child) := center_triangle_image c (u j) (v j)
  have hCenter (j : Child) : c ∈ A j '' Δ := by
    exact ⟨(0,0),by norm_num [standardCoordinateTriangle],by simp [A,planarMeshTriangle_apply]⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      obtain ⟨w,hw,hz⟩ := mem_iUnion₂.mp (hFan j ▸ hj)
      obtain ⟨s,hs,rfl⟩ := (segment_eq_image_lineMap ℝ c w).subset hz
      apply (fanWeight_nonneg_iff _).mp
      intro i
      rw [fanWeight_lineMap]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (hc i).le)
        (mul_nonneg hs.1 ((fanWeight_nonneg_iff w).mpr (hRim j hw).1 i))
    · intro hz
      obtain ⟨w,hw,s,hs,rfl⟩ := exists_center_ray_to_referenceRim hc hz
      obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp (referenceRim_eq ▸ hw)
      obtain ⟨j,hj⟩ := cover_cells (hn i) (hp i) (by rwa [h₀,h₁])
      refine mem_iUnion.mpr ⟨⟨i,j⟩,(hFan ⟨i,j⟩).symm ▸ mem_iUnion₂.mpr
        ⟨coordinateTriangleEdge i t,(hseg ⟨i,j⟩).symm ▸ ⟨t,hj,rfl⟩,lineMap_mem_segment ℝ _ _ hs⟩⟩
  · rintro ⟨i,j⟩ z
    let V : Fin 3 → Plane := ![c,u ⟨i,j⟩,v ⟨i,j⟩]
    change 0 < (Module.Basis.finTwoProd ℝ).det
      ![fderiv ℝ (planarMeshTriangle V) z (1,0),fderiv ℝ (planarMeshTriangle V) z (0,1)]
    rw [basis_det_fderiv_planarMeshTriangle]
    change 0 < planarEdgeCross (u ⟨i,j⟩-c) (v ⟨i,j⟩-c)
    let F : Fin 3 → ℝ := ![c.2,1-c.1-c.2,c.1]
    have hDet : planarEdgeCross (u ⟨i,j⟩-c) (v ⟨i,j⟩-c) =
        F i * (p i j.succ - p i j.castSucc) := by
      fin_cases i
      all_goals (simp [F,u,v,planarEdgeCross,coordinateTriangleEdge]; ring)
    rw [hDet]
    have hPos : 0 < F i := by
      fin_cases i
      · exact hy
      · change 0 < 1-c.1-c.2
        linarith
      · exact hx
    exact mul_pos hPos (sub_pos.mpr (hp i Fin.castSucc_lt_succ))
  · intro j t
    exact (planarMeshTriangle_coordinateTriangleEdge ![c,u j,v j] 1 t).trans
      (edge_affine j.1 _ _ t)
  · intro j t
    let w : Fin 3 → Plane := ![(0,0),(1,0),(0,1)]
    have hEdge (i t) : coordinateTriangleEdge i t = lineMap (w i) (w (finRotate 3 i)) t := by
      fin_cases i <;> ext <;> simp [w,coordinateTriangleEdge,lineMap_apply_module,smul_eq_mul]
    have hJoin : v j = u (next j) := by
      simpa only [u,v,next,hEdge] using refinedChordSuccessor_endpoints (finRotate 3) w n hn p h₀ h₁ j
    have h₂ : A j (coordinateTriangleEdge 2 t) = lineMap (v j) c t :=
      planarMeshTriangle_coordinateTriangleEdge ![c,u j,v j] 2 t
    have h₀' : A (next j) (coordinateTriangleEdge 0 (1-t)) =
        lineMap c (u (next j)) (1-t) :=
      planarMeshTriangle_coordinateTriangleEdge ![c,u (next j),v (next j)] 0 (1-t)
    rw [h₂,h₀',hJoin,lineMap_apply_one_sub]
  · intro j k
    ext z
    constructor
    · rintro ⟨hj,hk⟩
      by_cases hzc : z = c
      · exact Or.inl hzc
      · obtain ⟨w,hw,hz⟩ := mem_iUnion₂.mp (hFan j ▸ hj)
        obtain ⟨w',hw',hz'⟩ := mem_iUnion₂.mp (hFan k ▸ hk)
        obtain ⟨s,hs,hz⟩ := (segment_eq_image_lineMap ℝ c w).subset hz
        obtain ⟨t,ht,hz'⟩ := (segment_eq_image_lineMap ℝ c w').subset hz'
        have hs' : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm (fun he ↦ hzc (by simpa [he] using hz.symm)))
        have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm (fun he ↦ hzc (by simpa [he] using hz'.symm)))
        have he := center_ray_referenceRim_unique hc (hRim j hw) (hRim k hw') hs' ht' (hz.trans hz'.symm)
        exact Or.inr (mem_iUnion₂.mpr ⟨w,⟨hw,he.symm ▸ hw'⟩,hz ▸ lineMap_mem_segment ℝ _ _ hs⟩)
    · rintro (rfl | h)
      · exact ⟨hCenter j,hCenter k⟩
      · obtain ⟨w,⟨hj,hk⟩,hw⟩ := mem_iUnion₂.mp h
        exact ⟨(hFan j).symm ▸ mem_iUnion₂.mpr ⟨w,hj,hw⟩,
          (hFan k).symm ▸ mem_iUnion₂.mpr ⟨w,hk,hw⟩⟩

end LeanGeometry.Ilmanen1995

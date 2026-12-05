module

public import LeanGeometry.Ilmanen1995.OrientedPlanarMesh
import Mathlib.Order.Interval.Set.Union
import Mathlib.Tactic.Linarith

/-! # Refining the outside of a collar strip without breaking its core side -/

namespace LeanGeometry.Ilmanen1995

open Function Set AffineMap
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "I" => Icc (0 : ℝ) 1

/-- The lower triangle keeps the entire bottom and right side of the square. -/
@[expose] public def collarFanBase : Plane → Plane :=
  planarMeshTriangle ![(0,0),(1,0),(1,1)]

/-- An upper triangle of the fan from the bottom-left corner to two
successive points of the top side, in positive orientation. -/
@[expose] public def collarFanTop (a b : ℝ) : Plane → Plane :=
  planarMeshTriangle ![(0,0),(b,1),(a,1)]

private theorem base_read (z : Plane) : collarFanBase z = (z.1 + z.2,z.2) := by
  simp [collarFanBase,planarMeshTriangle_apply]

private theorem top_read (a b : ℝ) (z : Plane) :
    collarFanTop a b z = (b*z.1 + a*z.2,z.1 + z.2) := by
  simp [collarFanTop,planarMeshTriangle_apply,mul_comm]

private theorem base_image : collarFanBase '' Δ = {z | z.1 ∈ I ∧ 0 ≤ z.2 ∧ z.2 ≤ z.1} := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    obtain ⟨⟨hx₀,_⟩,hy₀,hy₁⟩ := h
    rw [base_read]
    exact ⟨⟨by dsimp at *; linarith,by dsimp at *; linarith⟩,hy₀,by dsimp at *; linarith⟩
  · rintro ⟨⟨hx₀,hx₁⟩,hy₀,hy₁⟩
    refine ⟨(z.1-z.2,z.2),⟨⟨?_,?_⟩,hy₀,?_⟩,?_⟩
    · dsimp; linarith
    · dsimp; linarith
    · dsimp; linarith
    · rw [base_read]
      exact Prod.ext (by dsimp; ring) rfl

private theorem top_image {a b : ℝ} (hab : a < b) :
    collarFanTop a b '' Δ = {z | z.2 ∈ I ∧ a*z.2 ≤ z.1 ∧ z.1 ≤ b*z.2} := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    obtain ⟨⟨hx₀,_⟩,hy₀,hy₁⟩ := h
    rw [top_read]
    have hx := mul_nonneg (sub_nonneg.mpr hab.le) hx₀
    have hy := mul_nonneg (sub_nonneg.mpr hab.le) hy₀
    exact ⟨⟨by dsimp at *; linarith,by dsimp at *; linarith⟩,
      by dsimp at *; linarith,by dsimp at *; linarith⟩
  · rintro ⟨⟨hy₀,hy₁⟩,hx₀,hx₁⟩
    let s := (z.1-a*z.2)/(b-a)
    have hba : 0 < b-a := sub_pos.mpr hab
    have hs₀ : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx₀) hba.le
    have hs₁ : s ≤ z.2 := (div_le_iff₀ hba).mpr (by linarith)
    refine ⟨(s,z.2-s),⟨⟨hs₀,hs₁.trans hy₁⟩,sub_nonneg.mpr hs₁,?_⟩,?_⟩
    · dsimp; linarith
    · rw [top_read]
      have hS : s * (b-a) = z.1-a*z.2 := div_mul_cancel₀ _ hba.ne'
      exact Prod.ext (by change b*s + a*(z.2-s) = z.1; linarith) (by dsimp; ring)

private theorem cover_cells {n : ℕ} (hn : 0 < n) {p : Fin (n+1) → ℝ}
    (hp : StrictMono p) {t : ℝ} (ht : t ∈ Icc (p 0) (p (Fin.last n))) :
    ∃ j : Fin n, t ∈ Icc (p j.castSucc) (p j.succ) := by
  by_cases he : t = p 0
  · let j : Fin n := ⟨0,hn⟩
    refine ⟨j,?_⟩
    rw [show t = p j.castSucc from he]
    exact left_mem_Icc.mpr (hp.monotone (Fin.castSucc_le_succ j))
  · let f (k : ℕ) := if h : k < n+1 then p ⟨k,h⟩ else p 0
    have h0 : f 0 = p 0 := by simp [f]
    have h1 : f n = p (Fin.last n) := by simp [f, Fin.last]
    have hT : t ∈ Ioc (f 0) (f n) := h0.symm ▸ h1.symm ▸ ⟨lt_of_le_of_ne ht.1 (Ne.symm he),ht.2⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp (Ioc_subset_biUnion_Ioc n f hT)
    obtain ⟨hk',hkT⟩ := mem_iUnion.mp hk
    let j : Fin n := ⟨k,Finset.mem_range.mp hk'⟩
    have hL : f k = p j.castSucc := dite_eq_left (Nat.lt_succ_of_lt j.isLt)
    have hR : f (k+1) = p j.succ := dite_eq_left (Nat.succ_lt_succ j.isLt)
    exact ⟨j,Ioc_subset_Icc_self (by simpa only [hL,hR] using hkT)⟩

/-- Arbitrary prescribed top nodes admit an exact positive affine
triangulation of the strip square. The bottom stays a single edge with
its original map, while every top child is the corresponding affine
path in reverse boundary orientation. Every overlap is given by a
radial common face. -/
public theorem collarFan_subdivides_outer_side
    {n : ℕ} (hn : 0 < n) (p : Fin (n+1) → ℝ) (hp : StrictMono p)
    (h₀ : p 0 = 0) (h₁ : p (Fin.last n) = 1) :
    let A := collarFanBase
    let B (j : Fin n) := collarFanTop (p j.castSucc) (p j.succ)
    (A '' Δ ∪ ⋃ j, B j '' Δ = I ×ˢ I) ∧
    (∀ z, 0 < (Module.Basis.finTwoProd ℝ).det
      ![fderiv ℝ A z (1,0),fderiv ℝ A z (0,1)]) ∧
    (∀ j z, 0 < (Module.Basis.finTwoProd ℝ).det
      ![fderiv ℝ (B j) z (1,0),fderiv ℝ (B j) z (0,1)]) ∧
    (∀ t, A (coordinateTriangleEdge 0 t) = (t,0) ∧
      A (coordinateTriangleEdge 1 t) = (1,t) ∧
      A (coordinateTriangleEdge 2 t) = (1-t,1-t)) ∧
    (∀ j t, B j (coordinateTriangleEdge 0 t) = (p j.succ * t,t) ∧
      B j (coordinateTriangleEdge 1 t) = (lineMap (p j.castSucc) (p j.succ) (1-t),1) ∧
      B j (coordinateTriangleEdge 2 t) = (p j.castSucc * (1-t),1-t)) ∧
    (∀ j, A '' Δ ∩ B j '' Δ = {z | z.2 ∈ I ∧ z.1 = z.2 ∧ p j.succ*z.2 = z.2}) ∧
    ∀ i j, i < j → B i '' Δ ∩ B j '' Δ =
      {z | z.2 ∈ I ∧ z.1 = p i.succ*z.2 ∧ z.1 = p j.castSucc*z.2} := by
  intro A B
  have hpI (i : Fin (n+1)) : p i ∈ I :=
    ⟨h₀ ▸ hp.monotone (Fin.zero_le i),h₁ ▸ hp.monotone (Fin.le_last i)⟩
  have hA : A '' Δ = {z | z.1 ∈ I ∧ 0 ≤ z.2 ∧ z.2 ≤ z.1} := base_image
  have hB (j : Fin n) : B j '' Δ = {z | z.2 ∈ I ∧ p j.castSucc*z.2 ≤ z.1 ∧ z.1 ≤ p j.succ*z.2} :=
    top_image (hp Fin.castSucc_lt_succ)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · ext z
    constructor
    · rintro (h | h)
      · obtain ⟨hx,hy₀,hy₁⟩ := hA ▸ h
        exact ⟨hx,hy₀,hy₁.trans hx.2⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp h
        obtain ⟨hy,hx₀,hx₁⟩ := hB j ▸ hj
        refine ⟨⟨(mul_nonneg (hpI j.castSucc).1 hy.1).trans hx₀,?_⟩,hy⟩
        exact hx₁.trans ((mul_le_of_le_one_left hy.1 (hpI j.succ).2).trans hy.2)
    · intro h
      obtain ⟨hx,hy⟩ := h
      by_cases hxy : z.2 ≤ z.1
      · exact Or.inl (hA.symm ▸ ⟨hx,hy.1,hxy⟩)
      · have hy' : 0 < z.2 := hx.1.trans_lt (lt_of_not_ge hxy)
        have hq : z.1/z.2 ∈ Icc (p 0) (p (Fin.last n)) := by
          rw [h₀,h₁]
          exact ⟨div_nonneg hx.1 hy'.le,(div_le_one hy').mpr (le_of_not_ge hxy)⟩
        obtain ⟨j,hj⟩ := cover_cells hn hp hq
        exact Or.inr (mem_iUnion.mpr ⟨j,hB j |>.symm ▸
          ⟨hy,(le_div_iff₀ hy').mp hj.1,(div_le_iff₀ hy').mp hj.2⟩⟩)
  · intro z
    let v : Fin 3 → Plane := ![(0,0),(1,0),(1,1)]
    change 0 < (Module.Basis.finTwoProd ℝ).det
      ![fderiv ℝ (planarMeshTriangle v) z (1,0),fderiv ℝ (planarMeshTriangle v) z (0,1)]
    rw [basis_det_fderiv_planarMeshTriangle]
    norm_num [v,planarEdgeCross]
  · intro j z
    let v : Fin 3 → Plane := ![(0,0),(p j.succ,1),(p j.castSucc,1)]
    change 0 < (Module.Basis.finTwoProd ℝ).det
      ![fderiv ℝ (planarMeshTriangle v) z (1,0),fderiv ℝ (planarMeshTriangle v) z (0,1)]
    rw [basis_det_fderiv_planarMeshTriangle]
    simpa [v,planarEdgeCross] using sub_pos.mpr (hp (Fin.castSucc_lt_succ (i := j)))
  · intro t
    change collarFanBase _ = _ ∧ collarFanBase _ = _ ∧ collarFanBase _ = _
    simp [base_read,coordinateTriangleEdge]
  · intro j t
    change collarFanTop _ _ _ = _ ∧ collarFanTop _ _ _ = _ ∧ collarFanTop _ _ _ = _
    simp [top_read,coordinateTriangleEdge,lineMap_apply_ring']
    ring
  · intro j
    rw [hA,hB]
    ext z
    constructor
    · rintro ⟨⟨_,_,hyx⟩,hy,_,hxy⟩
      have hb := mul_le_of_le_one_left hy.1 (hpI j.succ).2
      exact ⟨hy,le_antisymm (hxy.trans hb) hyx,le_antisymm hb (hyx.trans hxy)⟩
    · rintro ⟨hy,hx,hb⟩
      have ha := mul_le_mul_of_nonneg_right (hp (Fin.castSucc_lt_succ (i := j))).le hy.1
      exact ⟨⟨hx.symm ▸ hy,hy.1,hx.ge⟩,hy, (ha.trans_eq hb).trans_eq hx.symm,hx.trans_le hb.ge⟩
  · intro i j hij
    rw [hB,hB]
    have hle : p i.succ ≤ p j.castSucc :=
      hp.monotone (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt hij)
    ext z
    constructor
    · rintro ⟨⟨hy,_,hx₁⟩,_,hx₂,_⟩
      have h := mul_le_mul_of_nonneg_right hle hy.1
      exact ⟨hy,le_antisymm hx₁ (h.trans hx₂),le_antisymm (hx₁.trans h) hx₂⟩
    · rintro ⟨hy,hxi,hxj⟩
      have hi := mul_le_mul_of_nonneg_right (hp (Fin.castSucc_lt_succ (i := i))).le hy.1
      have hj := mul_le_mul_of_nonneg_right (hp (Fin.castSucc_lt_succ (i := j))).le hy.1
      exact ⟨⟨hy,hi.trans_eq hxi.symm,hxi.le⟩,hy,hxj.ge,hxj.trans_le hj⟩

end LeanGeometry.Ilmanen1995

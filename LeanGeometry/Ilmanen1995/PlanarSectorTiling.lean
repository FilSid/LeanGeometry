module

public import LeanGeometry.Ilmanen1995.TriangleTangentCones
public import LeanGeometry.Ilmanen1995.RadialWedgeOrientation
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Geometric ray pairing in the tangent fan -/

namespace LeanGeometry.Ilmanen1995

open Function Filter Set Topology
open scoped Topology

local notation "Plane" => ℝ × ℝ

/-- The closed counterclockwise sector of an oriented pair of rays. -/
@[expose] public def planarClosedRaySector (a b : Plane) : Set Plane :=
  {u | 0 ≤ planarEdgeCross a u ∧ 0 ≤ planarEdgeCross u b}

/-- The strict counterclockwise sector of an oriented pair of rays. -/
@[expose] public def planarOpenRaySector (a b : Plane) : Set Plane :=
  {u | 0 < planarEdgeCross a u ∧ 0 < planarEdgeCross u b}

private theorem continuous_planarCross_left (a : Plane) : Continuous (planarEdgeCross a) := by
  unfold planarEdgeCross
  fun_prop

private theorem continuous_planarCross_right (b : Plane) : Continuous (fun a ↦ planarEdgeCross a b) := by
  unfold planarEdgeCross
  fun_prop

private theorem isClosed_planarClosedRaySector (a b : Plane) : IsClosed (planarClosedRaySector a b) :=
  (isClosed_le continuous_const (continuous_planarCross_left a)).inter
    (isClosed_le continuous_const (continuous_planarCross_right b))

private theorem isOpen_planarOpenRaySector (a b : Plane) : IsOpen (planarOpenRaySector a b) :=
  (isOpen_lt continuous_const (continuous_planarCross_left a)).inter
    (isOpen_lt continuous_const (continuous_planarCross_right b))

private theorem rayPass_tendsto (p q : Plane) :
    Tendsto (fun t : ℝ ↦ p+t • q) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
  have hc : Continuous (fun t : ℝ ↦ p+t • q) := by fun_prop
  have h0 : ContinuousWithinAt (fun t : ℝ ↦ p+t • q) (Ioi 0) 0 :=
    hc.continuousAt.continuousWithinAt
  simpa only [ContinuousWithinAt,zero_smul,add_zero] using h0

private theorem eventual_near_ending_ray_mem_open {a b : Plane}
    (h : 0 < planarEdgeCross a b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), b+t • a ∈ planarOpenRaySector a b := by
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hCross₁ (t : ℝ) : planarEdgeCross a (b+t • a) = planarEdgeCross a b := by
    simp [planarEdgeCross]
    ring
  have hCross₂ (t : ℝ) : planarEdgeCross (b+t • a) b = t*planarEdgeCross a b := by
    simp [planarEdgeCross]
    ring
  filter_upwards [hPos] with t ht
  exact ⟨(hCross₁ t).symm ▸ h,(hCross₂ t).symm ▸ mul_pos ht h⟩

private theorem eventual_near_starting_ray_mem_open {a b : Plane}
    (h : 0 < planarEdgeCross a b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a+t • b ∈ planarOpenRaySector a b := by
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hCross₁ (t : ℝ) : planarEdgeCross a (a+t • b) = t*planarEdgeCross a b := by
    simp [planarEdgeCross]
    ring
  have hCross₂ (t : ℝ) : planarEdgeCross (a+t • b) b = planarEdgeCross a b := by
    simp [planarEdgeCross]
    ring
  filter_upwards [hPos] with t ht
  exact ⟨(hCross₁ t).symm ▸ mul_pos ht h,(hCross₂ t).symm ▸ h⟩

private theorem planarRay_eq_pos_smul_of_cross_eq_zero {a b p : Plane}
    (h : 0 < planarEdgeCross a b) (hp : p ≠ 0)
    (hLeft : 0 ≤ planarEdgeCross p b) (hCol : planarEdgeCross a p = 0) :
    ∃ r : ℝ, 0 < r ∧ p = r • a := by
  let d := planarEdgeCross a b
  let r := planarEdgeCross p b / d
  have he : p = r • a := by
    have hdet : d ≠ 0 := h.ne'
    apply Prod.ext
    · change p.1 = r*a.1
      dsimp only [r]
      field_simp [hdet]
      simp only [d,planarEdgeCross] at hCol ⊢
      linear_combination b.1*hCol
    · change p.2 = r*a.2
      dsimp only [r]
      field_simp [hdet]
      simp only [d,planarEdgeCross] at hCol ⊢
      linear_combination b.2*hCol
  have hr : 0 ≤ r := div_nonneg hLeft h.le
  have hr₀ : r ≠ 0 := by
    intro hz
    exact hp (by simpa only [hz,zero_smul] using he)
  exact ⟨r,lt_of_le_of_ne hr (Ne.symm hr₀),he⟩

private theorem start_ray_nonzero {a b : Plane} (h : 0 < planarEdgeCross a b) : a ≠ 0 := by
  rintro rfl
  simp [planarEdgeCross] at h

private theorem end_ray_nonzero {a b : Plane} (h : 0 < planarEdgeCross a b) : b ≠ 0 := by
  rintro rfl
  simp [planarEdgeCross] at h

/-- When a finite family of positively oriented sectors tiles a
plane or closed half-plane with distinct interiors, every forward
ray that admits an exterior-side continuation pairs with exactly one
starting ray of another sector. The statement uses actual positive
proportionality and therefore keeps the direction of the ray. -/
public theorem existsUnique_sector_successor_of_tiling
    {ι : Type*} [Finite ι] (a b : ι → Plane) (ell : Plane →L[ℝ] ℝ)
    (hPos : ∀ i, 0 < planarEdgeCross (a i) (b i))
    (hCover : (⋃ i, planarClosedRaySector (a i) (b i)) = {x | 0 ≤ ell x})
    (hDisjoint : Pairwise (fun i j ↦ Disjoint (planarOpenRaySector (a i) (b i))
      (planarOpenRaySector (a j) (b j)))) (i : ι)
    (hBeyond : ell = 0 ∨ 0 < ell (b i)) :
    ∃! j : ι, ∃ r : ℝ, 0 < r ∧ b i = r • a j := by
  classical
  have hP : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  let v (t : ℝ) := b i+t • (-a i)
  have hV := rayPass_tendsto (b i) (-a i)
  have hReach : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ ell (v t) := by
    rcases hBeyond with he | h
    · simp [he]
    · exact (hV.eventually ((isOpen_lt continuous_const ell.continuous).mem_nhds h)).mono
        (fun _ hlt ↦ hlt.le)
  have hOutside : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ¬ v t ∈ planarClosedRaySector (a i) (b i) := by
    filter_upwards [hP] with t ht
    intro hMem
    have he : planarEdgeCross (v t) (b i) = -t * planarEdgeCross (a i) (b i) := by
      simp [v,planarEdgeCross]
      ring
    have hC := hMem.2
    rw [he] at hC
    exact (not_le_of_gt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (hPos i))) hC
  have hHit : ∃ᶠ t in 𝓝[>] (0 : ℝ), ∃ j, v t ∈ planarClosedRaySector (a j) (b j) :=
    (hReach.mono fun _ ht ↦ mem_iUnion.mp (hCover.symm ▸ ht :
      v _ ∈ ⋃ j, planarClosedRaySector (a j) (b j))).frequently
  obtain ⟨j,hJ⟩ := frequently_exists.mp hHit
  have hJI : i ≠ j := by
    intro he
    subst j
    exact (hOutside.and_frequently hJ) (Eventually.of_forall (fun _ hz ↦ hz.1 hz.2))
  have hCone := (isClosed_planarClosedRaySector (a j) (b j)).mem_of_frequently_of_tendsto hJ hV
  have hN : b i ∉ planarOpenRaySector (a j) (b j) := by
    intro hQ
    have hJOpen := (rayPass_tendsto (b i) (a i)).eventually
      ((isOpen_planarOpenRaySector _ _).mem_nhds hQ)
    obtain ⟨_t,hi,hj⟩ := ((eventual_near_ending_ray_mem_open (hPos i)).and hJOpen).exists
    exact Set.disjoint_left.mp (hDisjoint hJI) hi hj
  have h₁ : planarEdgeCross (a j) (b i) = 0 := by
    by_contra hne
    have hEnd : planarEdgeCross (b i) (b j) = 0 := by
      by_contra hn
      exact hN ⟨lt_of_le_of_ne hCone.1 (Ne.symm hne),lt_of_le_of_ne hCone.2 (Ne.symm hn)⟩
    have hComp : ∃ r : ℝ, 0 < r ∧ b i = r • b j := by
      have hh : 0 < planarEdgeCross (b j) (-a j) := by
        simpa [planarEdgeCross,mul_comm,mul_neg,neg_mul] using hPos j
      have ha : 0 ≤ planarEdgeCross (b i) (-a j) := by
        have hh' : planarEdgeCross (b i) (-a j) = planarEdgeCross (a j) (b i) := by
          simp [planarEdgeCross]
          ring
        rw [hh']
        exact hCone.1
      have hcol : planarEdgeCross (b j) (b i) = 0 := by
        have hn' : planarEdgeCross (b j) (b i) = -planarEdgeCross (b i) (b j) := by
          unfold planarEdgeCross
          ring
        rw [hn',hEnd,neg_zero]
      exact planarRay_eq_pos_smul_of_cross_eq_zero hh (end_ray_nonzero (hPos i)) ha hcol
    obtain ⟨r,hr,he⟩ := hComp
    have hUse (t : ℝ) (ht : 0 < t) : v t ∉ planarClosedRaySector (a j) (b j) := by
      intro hVz
      have hx : planarEdgeCross (v t) (b j) =
          (-t*planarEdgeCross (a i) (b i))/r := by
        have hx' : planarEdgeCross (v t) (b i) = r*planarEdgeCross (v t) (b j) := by
          rw [he]
          simp [planarEdgeCross]
          ring
        have hv' : planarEdgeCross (v t) (b i) = -t*planarEdgeCross (a i) (b i) := by
          simp [v,planarEdgeCross]
          ring
        apply (eq_div_iff hr.ne').2
        rw [mul_comm,← hx',hv']
      have hz := hVz.2
      rw [hx] at hz
      exact not_le_of_gt (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (hPos i)) hr) hz
    exact (hP.and_frequently hJ) (Eventually.of_forall (fun t ht ↦ hUse t ht.1 ht.2))
  have hEx := planarRay_eq_pos_smul_of_cross_eq_zero (hPos j) (end_ray_nonzero (hPos i)) hCone.2 h₁
  refine ⟨j,hEx,?_⟩
  rintro k ⟨s,hs,hEq⟩
  by_contra hne
  obtain ⟨r,hr,hB⟩ := hEx
  have hA : a j = (s/r) • a k := by
    have hEq' : r • a j = s • a k := hB.symm.trans hEq
    calc
      a j = r⁻¹ • (r • a j) := by rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
      _ = (s/r) • a k := by rw [hEq',smul_smul,div_eq_mul_inv,mul_comm]
  have hSk : 0 < s/r := div_pos hs hr
  have hCross : 0 < planarEdgeCross (a k) (b j) := by
    have hOld := hPos j
    have hScale (z : Plane) : planarEdgeCross (a j) z = (s/r)*planarEdgeCross (a k) z := by
      rw [hA]
      simp [planarEdgeCross]
      ring
    rw [hScale] at hOld
    exact (mul_pos_iff_of_pos_left hSk).mp hOld
  have hNearK : ∀ᶠ t in 𝓝[>] (0 : ℝ), a j+t • b j ∈ planarOpenRaySector (a k) (b k) := by
    have hInter : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < planarEdgeCross (a j+t • b j) (b k) := by
      have hh : 0 < planarEdgeCross (a j) (b k) := by
        have hScale : planarEdgeCross (a j) (b k) = (s/r)*planarEdgeCross (a k) (b k) := by
          rw [hA]
          simp [planarEdgeCross]
          ring
        rw [hScale]
        exact mul_pos hSk (hPos k)
      exact (rayPass_tendsto (a j) (b j)).eventually
        ((isOpen_lt continuous_const (continuous_planarCross_right (b k))).mem_nhds hh)
    filter_upwards [hP,hInter] with t ht hT
    have hx : planarEdgeCross (a k) (a j+t • b j) = t*planarEdgeCross (a k) (b j) := by
      rw [hA]
      simp [planarEdgeCross]
      ring
    exact ⟨hx.symm ▸ mul_pos ht hCross,hT⟩
  obtain ⟨_t,htJ,htK⟩ := ((eventual_near_starting_ray_mem_open (hPos j)).and hNearK).exists
  exact Set.disjoint_left.mp (hDisjoint (fun he ↦ hne he.symm)) htJ htK

private theorem planarCross_linear_map (L : Plane →L[ℝ] Plane) (x y : Plane) :
    planarEdgeCross (L x) (L y) = L.toLinearMap.det * planarEdgeCross x y := by
  rw [← basis_det_finTwoProd_eq_planarEdgeCross,← basis_det_finTwoProd_eq_planarEdgeCross]
  have hV : (![L x,L y] : Fin 2 → Plane) = L.toLinearMap ∘ ![x,y] := by
    funext i
    fin_cases i <;> simp
  rw [hV,Module.Basis.det_comp]

private theorem referenceCorner_rays (i : Fin 3) :
    let a := referenceTriangleCorner (finRotate 3 i)-referenceTriangleCorner i
    let b := referenceTriangleCorner (finRotate 3 (finRotate 3 i))-referenceTriangleCorner i
    planarEdgeCross a b = 1 ∧ referenceTriangleCornerCone i = planarClosedRaySector a b ∧
      referenceTriangleCornerSector i = planarOpenRaySector a b := by
  intro a b
  have h0 : finRotate 3 (0 : Fin 3) = 1 := rfl
  have h1 : finRotate 3 (1 : Fin 3) = 2 := rfl
  have h2 : finRotate 3 (2 : Fin 3) = 0 := rfl
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> norm_num [a,b,h0,h1,h2,referenceTriangleCorner,planarEdgeCross]
  · ext x
    fin_cases i <;>
      simp [a,b,h0,h1,h2,referenceTriangleCorner,referenceTriangleCornerCone,
        planarClosedRaySector,planarEdgeCross] <;>
      first
      | (intro hx; constructor <;> intro hh <;> linarith)
      | (constructor <;> rintro ⟨hA,hB⟩ <;> constructor <;> linarith)
  · ext x
    fin_cases i <;>
      simp [a,b,h0,h1,h2,referenceTriangleCorner,referenceTriangleCornerSector,
        planarOpenRaySector,planarEdgeCross] <;>
      first
      | (intro hx; constructor <;> intro hh <;> linarith)
      | (constructor <;> rintro ⟨hA,hB⟩ <;> constructor <;> linarith)

/-- Under a positively oriented derivative, the exact tangent cones
of the physical triangle are bounded by its two oriented edge rays. -/
public theorem derivativeTriangleCorner_sectors_eq_rays (i : Fin 3)
    (L : Plane ≃L[ℝ] Plane) (hL : 0 < L.toLinearEquiv.toLinearMap.det) :
    let a := L (referenceTriangleCorner (finRotate 3 i)-referenceTriangleCorner i)
    let b := L (referenceTriangleCorner (finRotate 3 (finRotate 3 i))-referenceTriangleCorner i)
    0 < planarEdgeCross a b ∧
      L.symm ⁻¹' referenceTriangleCornerCone i = planarClosedRaySector a b ∧
      L.symm ⁻¹' referenceTriangleCornerSector i = planarOpenRaySector a b := by
  intro a b
  let x := referenceTriangleCorner (finRotate 3 i)-referenceTriangleCorner i
  let y := referenceTriangleCorner (finRotate 3 (finRotate 3 i))-referenceTriangleCorner i
  obtain ⟨hDet,hC,hS⟩ := referenceCorner_rays i
  change 0 < ((L : Plane →L[ℝ] Plane).toLinearMap.det) at hL
  have hX (u : Plane) : planarEdgeCross a u =
      (L : Plane →L[ℝ] Plane).toLinearMap.det * planarEdgeCross x (L.symm u) := by
    have h := planarCross_linear_map (L : Plane →L[ℝ] Plane) x (L.symm u)
    simpa only [ContinuousLinearEquiv.coe_coe,L.apply_symm_apply] using h
  have hY (u : Plane) : planarEdgeCross u b =
      (L : Plane →L[ℝ] Plane).toLinearMap.det * planarEdgeCross (L.symm u) y := by
    have h := planarCross_linear_map (L : Plane →L[ℝ] Plane) (L.symm u) y
    simpa only [ContinuousLinearEquiv.coe_coe,L.apply_symm_apply] using h
  refine ⟨?_,?_,?_⟩
  · change 0 < planarEdgeCross ((L : Plane →L[ℝ] Plane) x) ((L : Plane →L[ℝ] Plane) y)
    rw [planarCross_linear_map]
    exact mul_pos hL (hDet.symm ▸ zero_lt_one)
  · rw [hC]
    ext u
    change (0 ≤ planarEdgeCross x (L.symm u) ∧ 0 ≤ planarEdgeCross (L.symm u) y) ↔
      (0 ≤ planarEdgeCross a u ∧ 0 ≤ planarEdgeCross u b)
    rw [hX,hY,mul_nonneg_iff_of_pos_left hL,mul_nonneg_iff_of_pos_left hL]
  · rw [hS]
    ext u
    change (0 < planarEdgeCross x (L.symm u) ∧ 0 < planarEdgeCross (L.symm u) y) ↔
      (0 < planarEdgeCross a u ∧ 0 < planarEdgeCross u b)
    rw [hX,hY,mul_pos_iff_of_pos_left hL,mul_pos_iff_of_pos_left hL]

end LeanGeometry.Ilmanen1995

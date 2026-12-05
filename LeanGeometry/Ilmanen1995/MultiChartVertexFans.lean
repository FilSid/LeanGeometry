module

public import LeanGeometry.Ilmanen1995.TriangleTangentCones
public import LeanGeometry.Ilmanen1995.InducedSectorAngles
public import LeanGeometry.Ilmanen1995.ImmersedTriangleCorners
public import LeanGeometry.Ilmanen1995.GaussBonnetAssembly
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Convex.Topology
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Vertex fans in one local chart of a material surface -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "R" => referenceTriangleCorner

private theorem corner_mem (i : Fin 3) : R i ∈ Δ := by
  fin_cases i <;> norm_num [referenceTriangleCorner,standardCoordinateTriangle]

private theorem corner_injective : Injective R := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [referenceTriangleCorner]

private theorem triangle_convex : Convex ℝ Δ := by
  intro x hx y hy a b ha hb hab
  have A := hx.1.1
  have B := hx.2.1
  have C := hx.2.2
  have D := hy.1.1
  have E := hy.2.1
  have F := hy.2.2
  simp only [standardCoordinateTriangle,mem_ofPred_eq,mem_Icc,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at ⊢
  have h₁ : 0 ≤ a*x.1+b*y.1 := add_nonneg (mul_nonneg ha A) (mul_nonneg hb D)
  have h₂ : 0 ≤ a*x.2+b*y.2 := add_nonneg (mul_nonneg ha B) (mul_nonneg hb E)
  have hS : a*x.1+b*y.1+(a*x.2+b*y.2) ≤ 1 := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr C),mul_nonneg hb (sub_nonneg.mpr F)]
  exact ⟨⟨h₁,by linarith⟩,h₂,by linarith⟩

private theorem homothety_mem_triangle (k : Fin 3) {r : ℝ} (hr : r ∈ Icc 0 1) :
    MapsTo (homothety (R k) r) Δ Δ := fun _ hx ↦
  triangle_convex.lineMap_mem (corner_mem k) hx hr

private theorem homothety_mem_triangle_interior (k : Fin 3) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    MapsTo (homothety (R k) r) (interior Δ) (interior Δ) := by
  intro x hx
  rw [homothety_apply]
  change r • (x - R k) + R k ∈ interior Δ
  rw [add_comm]
  exact triangle_convex.add_smul_sub_mem_interior (corner_mem k) hx hr

/-- Every neighborhood of a reference corner contains a positively
scaled image of the entire reference triangle centered at that corner. -/
public theorem exists_corner_homothety_mapsTo_nhds (k : Fin 3) {W : Set Plane} (hW : W ∈ 𝓝 (R k)) :
    ∃ r ∈ Ioc (0 : ℝ) 1, MapsTo (homothety (R k) r) Δ W := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨A,hA,hBound⟩ := isCompact_standardCoordinateTriangle.isBounded.subset_ball_lt 0 (R k)
  let r := min (1 : ℝ) (ε/(2*A))
  have hr : r ∈ Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (div_pos hε (by positivity)),min_le_left _ _⟩
  refine ⟨r,hr,fun x hx ↦ hBall ?_⟩
  rw [Metric.mem_ball,dist_homothety_center,Real.norm_eq_abs,abs_of_pos hr.1,dist_comm]
  have hx' := Metric.mem_ball.mp (hBound hx)
  have hR : r ≤ ε/(2*A) := min_le_right _ _
  have hRA : r * (2*A) ≤ ε := (le_div_iff₀ (by positivity : 0 < 2*A)).mp hR
  nlinarith [mul_lt_mul_of_pos_left hx' hr.1]

private theorem homothety_continuous (c : Plane) (r : ℝ) : Continuous (homothety c r : Plane → Plane) :=
  (continuous_const.smul (continuous_id.sub continuous_const)).add continuous_const

/-- A positive corner homothety retains a relative neighborhood of the
center vertex inside the reference triangle. -/
public theorem corner_homothety_image_mem_nhdsWithin (k : Fin 3) {r : ℝ} (hr : 0 < r) :
    (homothety (R k) r '' Δ) ∈ 𝓝[Δ] (R k) := by
  let G := homothety (R k) r⁻¹
  have hG : Continuous (G : Plane → Plane) := homothety_continuous _ _
  have h0 : G (R k) = R k := homothety_apply_same _ _
  apply eventually_nhdsWithin_iff.mpr
  have hAux : ∀ᶠ x in 𝓝 (R k), x ∈ Δ → G x ∈ Δ := by
    fin_cases k
    · have hN : ∀ᶠ x in 𝓝 (R 0), (G x).1+(G x).2 < 1 :=
        (isOpen_lt (hG.fst.add hG.snd) continuous_const).mem_nhds (by
          change (G (R 0)).1+(G (R 0)).2 < 1
          change G (R 0) = R 0 at h0
          rw [h0]
          norm_num [referenceTriangleCorner])
      filter_upwards [hN] with x hx hxΔ
      have hx₁ := hxΔ.1.1
      have hx₂ := hxΔ.2.1
      have hxy : G x = (r⁻¹*x.1,r⁻¹*x.2) := by
        ext <;> simp [G,homothety_apply,referenceTriangleCorner]
      rw [hxy] at hx ⊢
      have h₁ := mul_nonneg (inv_nonneg.mpr hr.le) hx₁
      have h₂ := mul_nonneg (inv_nonneg.mpr hr.le) hx₂
      exact ⟨⟨h₁,by linarith⟩,h₂,by linarith⟩
    · have hN : ∀ᶠ x in 𝓝 (R 1), 0 < (G x).1 :=
        (isOpen_lt continuous_const hG.fst).mem_nhds (by
          change 0 < (G (R 1)).1
          change G (R 1) = R 1 at h0
          rw [h0]
          norm_num [referenceTriangleCorner])
      filter_upwards [hN] with x hx hxΔ
      have hx₂ := hxΔ.2.1
      have hs := hxΔ.2.2
      have hxy : G x = (r⁻¹*(x.1-1)+1,r⁻¹*x.2) := by
        ext <;> simp [G,homothety_apply,referenceTriangleCorner]
      rw [hxy] at hx ⊢
      have h₂ := mul_nonneg (inv_nonneg.mpr hr.le) hx₂
      have hS := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le)
        (show x.1-1+x.2 ≤ 0 by linarith)
      exact ⟨⟨hx.le,by nlinarith⟩,h₂,by nlinarith⟩
    · have hN : ∀ᶠ x in 𝓝 (R 2), 0 < (G x).2 :=
        (isOpen_lt continuous_const hG.snd).mem_nhds (by
          change 0 < (G (R 2)).2
          change G (R 2) = R 2 at h0
          rw [h0]
          norm_num [referenceTriangleCorner])
      filter_upwards [hN] with x hx hxΔ
      have hx₁ := hxΔ.1.1
      have hs := hxΔ.2.2
      have hxy : G x = (r⁻¹*x.1,r⁻¹*(x.2-1)+1) := by
        ext <;> simp [G,homothety_apply,referenceTriangleCorner]
      rw [hxy] at hx ⊢
      have h₁ := mul_nonneg (inv_nonneg.mpr hr.le) hx₁
      have hS := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le)
        (show x.1+(x.2-1) ≤ 0 by linarith)
      exact ⟨⟨h₁,by nlinarith⟩,hx.le,by nlinarith⟩
  filter_upwards [hAux] with x hx hxΔ
  refine ⟨G x,hx hxΔ,?_⟩
  change homothety (R k) r (homothety (R k) r⁻¹ x) = x
  rw [← homothety_mul_apply,mul_inv_cancel₀ hr.ne',homothety_one]
  rfl

private theorem eventually_face_mem_corner_piece
    {M : Type*} [TopologicalSpace M] [T2Space M] {F : Plane → M}
    (hC : ContinuousOn F Δ) (hI : InjOn F Δ) (p : M) (k : Fin 3) (hk : F (R k) = p) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 p, x ∈ F '' Δ → x ∈ (F ∘ homothety (R k) r) '' Δ := by
  obtain ⟨V,hV,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (corner_homothety_image_mem_nhdsWithin k hr)
  obtain ⟨W,hWV,hWO,hWk⟩ := mem_nhds_iff.mp hV
  have hClosed : IsClosed (F '' (Δ \ W)) :=
    ((isCompact_standardCoordinateTriangle.diff hWO).image_of_continuousOn
      (hC.mono sdiff_subset)).isClosed
  have hP : p ∉ F '' (Δ \ W) := by
    rintro ⟨z,hz,he⟩
    exact hz.2 (hI hz.1 (corner_mem k) (he.trans hk.symm) ▸ hWk)
  filter_upwards [hClosed.isOpen_compl.mem_nhds hP] with x hx
  rintro ⟨z,hz,rfl⟩
  have hzW : z ∈ W := by
    by_contra h
    exact hx ⟨z,⟨hz,h⟩,rfl⟩
  obtain ⟨u,hu,he⟩ := hSub ⟨hWV hzW,hz⟩
  exact ⟨u,hu,congrArg F he⟩

/-- Only a small triangle around each incident corner is seen in the
common material chart. Their planar images have the same local cover
as the actual physical faces. No face is required to lie entirely in
this chart. -/
public theorem exists_materialChart_corner_localization
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [Finite ι]
    (F : ι → Plane → M) (p : M) (e : OpenPartialHomeomorph M Plane) (hp : p ∈ e.source)
    (hC : ∀ i, ContinuousOn (F i) Δ) (hI : ∀ i, InjOn (F i) Δ)
    (hCorner : ∀ i, p ∈ F i '' Δ → ∃ k, F i (R k) = p)
    (hDisj : Pairwise (fun i j ↦ Disjoint (F i '' interior Δ) (F j '' interior Δ))) :
    let A := {i : ι // p ∈ F i '' Δ}
    ∃ (k : A → Fin 3) (r : A → ℝ),
      let G (a : A) := e ∘ F a.val ∘ homothety (R (k a)) (r a)
      (∀ a, F a.val (R (k a)) = p ∧ r a ∈ Ioc (0 : ℝ) 1 ∧
        MapsTo (F a.val ∘ homothety (R (k a)) (r a)) Δ e.source) ∧
      (∀ a, ContinuousOn (G a) Δ) ∧ (∀ a, InjOn (G a) Δ) ∧
      Pairwise (fun a b ↦ Disjoint (G a '' interior Δ) (G b '' interior Δ)) ∧
      ∀ᶠ w in 𝓝 (e p), (w ∈ ⋃ a, G a '' Δ) ↔ e.symm w ∈ ⋃ i, F i '' Δ := by
  classical
  intro A
  choose k hk using fun a : A ↦ hCorner a.val a.property
  have hLocal (a : A) : ∃ r ∈ Ioc (0 : ℝ) 1,
      MapsTo (F a.val ∘ homothety (R (k a)) r) Δ e.source := by
    have hN : e.source ∈ 𝓝 (F a.val (R (k a))) :=
      (hk a).symm ▸ e.open_source.mem_nhds hp
    obtain ⟨W,hW,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      ((hC a.val (R (k a)) (corner_mem _)) hN)
    obtain ⟨r,hr,hR⟩ := exists_corner_homothety_mapsTo_nhds (k a) hW
    exact ⟨r,hr,fun x hx ↦ hSub ⟨hR hx,homothety_mem_triangle _ ⟨hr.1.le,hr.2⟩ hx⟩⟩
  choose r hr hR using hLocal
  let H (a : A) := homothety (R (k a)) (r a)
  let G (a : A) := e ∘ F a.val ∘ H a
  have hHΔ (a : A) : MapsTo (H a) Δ Δ :=
    homothety_mem_triangle _ ⟨(hr a).1.le,(hr a).2⟩
  have hInv (a : A) {w : Plane} (hw : w ∈ G a '' Δ) : e.symm w ∈ F a.val '' Δ := by
    obtain ⟨z,hz,rfl⟩ := hw
    exact ⟨H a z,hHΔ a hz,e.left_inv (hR a hz) |>.symm⟩
  refine ⟨k,r,fun a ↦ ⟨hk a,hr a,hR a⟩,?_,?_,?_,?_⟩
  · intro a
    exact e.continuousOn.comp ((hC a.val).comp
      (homothety_continuous _ _).continuousOn (hHΔ a)) (hR a)
  · intro a
    exact e.injOn.comp ((hI a.val).comp
      (homothety_injective _ (hr a).1.ne').injOn (hHΔ a)) (hR a)
  · intro a b hab
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨x,hx,rfl⟩ ⟨y,hy,hEq⟩
    have he : F b.val (H b y) = F a.val (H a x) :=
      e.injOn (hR b (interior_subset hy)) (hR a (interior_subset hx)) hEq
    exact Set.disjoint_left.mp (hDisj (fun h ↦ hab (Subtype.ext h)))
      ⟨H a x,homothety_mem_triangle_interior _ (hr a) hx,rfl⟩
      ⟨H b y,homothety_mem_triangle_interior _ (hr b) hy,he⟩
  · have hOut (i : ι) : ∀ᶠ x in 𝓝 p, x ∈ F i '' Δ → p ∈ F i '' Δ := by
      by_cases hi : p ∈ F i '' Δ
      · exact Eventually.of_forall fun _ _ ↦ hi
      · have hClosed := (isCompact_standardCoordinateTriangle.image_of_continuousOn (hC i)).isClosed
        have hAvoid : ∀ᶠ x in 𝓝 p, x ∉ F i '' Δ := hClosed.isOpen_compl.mem_nhds hi
        exact hAvoid.mono fun _ hx h ↦ (hx h).elim
    have hNear (a : A) : ∀ᶠ x in 𝓝 p, x ∈ F a.val '' Δ → x ∈ (F a.val ∘ H a) '' Δ :=
      eventually_face_mem_corner_piece (hC a.val) (hI a.val) p (k a) (hk a) (hr a).1
    have hY : e p ∈ e.target := e.map_source hp
    have hSymm : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
      simpa only [e.left_inv hp] using
        (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hY)).tendsto
    filter_upwards [hSymm.eventually (eventually_all.mpr hOut),
      hSymm.eventually (eventually_all.mpr hNear),e.open_target.mem_nhds hY] with w h1 h2 hw
    constructor
    · intro hwG
      obtain ⟨a,ha⟩ := mem_iUnion.mp hwG
      exact mem_iUnion.mpr ⟨a.val,hInv a ha⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      let a : A := ⟨j,h1 j hj⟩
      obtain ⟨z,hz,he⟩ := h2 a hj
      exact mem_iUnion.mpr ⟨a,z,hz,(congrArg e he).trans (e.right_inv hw)⟩

private theorem cone_smul_iff (k : Fin 3) {x : Plane} {r : ℝ} (hr : 0 < r) :
    r • x ∈ referenceTriangleCornerCone k ↔ x ∈ referenceTriangleCornerCone k := by
  have h (x : ℝ) : r*x ≤ 0 ↔ x ≤ 0 := by
    simpa only [not_lt] using not_congr (show 0 < r*x ↔ 0 < x from mul_pos_iff_of_pos_left hr)
  fin_cases k <;> simp [referenceTriangleCornerCone,← mul_add,mul_nonneg_iff_of_pos_left hr,h]

private theorem sector_smul_iff (k : Fin 3) {x : Plane} {r : ℝ} (hr : 0 < r) :
    r • x ∈ referenceTriangleCornerSector k ↔ x ∈ referenceTriangleCornerSector k := by
  have h (x : ℝ) : r*x < 0 ↔ x < 0 := by
    simpa only [not_le] using not_congr (show 0 ≤ r*x ↔ 0 ≤ x from mul_nonneg_iff_of_pos_left hr)
  fin_cases k <;> simp [referenceTriangleCornerSector,← mul_add,mul_pos_iff_of_pos_left hr,h]

private theorem homothety_hasFDerivAt (c : Plane) (r : ℝ) (x : Plane) :
    HasFDerivAt (homothety c r : Plane → Plane) (r • ContinuousLinearMap.id ℝ Plane) x :=
  (((hasFDerivAt_id x).sub_const c).const_smul r).add_const c

/-- At a common material vertex chart the original derivatives of the
incident face germs fill the plane or the inward half-plane. The physical
cover is checked only near the common vertex, and the face maps need
regular coordinate derivatives only at the incident corners. -/
public theorem exists_materialChart_tangentFan_of_local_cover
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [Finite ι]
    (F : ι → Plane → M) (p : M) (e : OpenPartialHomeomorph M Plane) (hp : p ∈ e.source)
    (hC : ∀ i, ContinuousOn (F i) Δ) (hI : ∀ i, InjOn (F i) Δ)
    (hCorner : ∀ i, p ∈ F i '' Δ → ∃ k, F i (R k) = p)
    (hDisj : Pairwise (fun i j ↦ Disjoint (F i '' interior Δ) (F j '' interior Δ)))
    (hRegular : ∀ i k, F i (R k) = p →
      ContDiffAt ℝ 1 (e ∘ F i) (R k) ∧ Injective (fderiv ℝ (e ∘ F i) (R k)))
    (ell : Plane →L[ℝ] ℝ)
    (hLocal :
      (∀ᶠ w in 𝓝 (e p), (e.symm w ∈ ⋃ i, F i '' Δ) ↔ 0 ≤ ell (w-e p)) ∨
      ∃ g : Plane → ℝ, HasFDerivAt g ell (e p) ∧ g (e p) = 0 ∧ ell ≠ 0 ∧
        ∀ᶠ w in 𝓝 (e p), (e.symm w ∈ ⋃ i, F i '' Δ) ↔ 0 ≤ g w) :
    let A := {i : ι // p ∈ F i '' Δ}
    ∃ (k : A → Fin 3) (L : A → Plane ≃L[ℝ] Plane),
      (∀ a : A, F a.val (R (k a)) = p ∧
        (L a : Plane →L[ℝ] Plane) = fderiv ℝ (e ∘ F a.val) (R (k a))) ∧
      (⋃ a : A, (L a).symm ⁻¹' referenceTriangleCornerCone (k a)) = {u | 0 ≤ ell u} ∧
      Pairwise (fun a b : A ↦ Disjoint ((L a).symm ⁻¹' referenceTriangleCornerSector (k a))
        ((L b).symm ⁻¹' referenceTriangleCornerSector (k b))) := by
  classical
  intro A
  obtain ⟨k,r,hK,hC',hI',hDisj',hNear⟩ := exists_materialChart_corner_localization
    F p e hp hC hI hCorner hDisj
  let H (a : A) := homothety (R (k a)) (r a)
  let G (a : A) := e ∘ F a.val ∘ H a
  have hK0 (a : A) : G a (R (k a)) = e p := by
    change e (F a.val (H a (R (k a)))) = e p
    rw [show H a (R (k a)) = R (k a) from homothety_apply_same _ _,(hK a).1]
  have hUnique (a : A) (j : Fin 3) (hj : G a (R j) = e p) : j = k a :=
    corner_injective (hI' a (corner_mem j) (corner_mem (k a)) (hj.trans (hK0 a).symm))
  let D (a : A) := fderiv ℝ (e ∘ F a.val) (R (k a))
  have hD (a : A) : HasFDerivAt (G a)
      ((D a).comp (r a • ContinuousLinearMap.id ℝ Plane)) (R (k a)) := by
    have hDF := (hRegular a.val (k a) (hK a).1).1.differentiableAt one_ne_zero
    have hH := homothety_hasFDerivAt (R (k a)) (r a) (R (k a))
    have hH0 : H a (R (k a)) = R (k a) := homothety_apply_same _ _
    have hDF' : HasFDerivAt (e ∘ F a.val) (D a) (H a (R (k a))) := by
      rw [hH0]
      exact hDF.hasFDerivAt
    exact hDF'.comp _ hH
  have hDer (a : A) (u : Plane) : fderiv ℝ (G a) (R (k a)) u = r a • D a u := by
    rw [(hD a).fderiv,ContinuousLinearMap.comp_apply,smul_apply,
      ContinuousLinearMap.id_apply,map_smul]
  have hReg' (a : A) (j : Fin 3) (hj : G a (R j) = e p) :
      ContDiffAt ℝ 1 (G a) (R j) ∧ Injective (fderiv ℝ (G a) (R j)) := by
    rw [hUnique a j hj]
    have hH : ContDiff ℝ 1 (H a : Plane → Plane) := by
      change ContDiff ℝ 1 (fun x : Plane ↦ r a • (x-R (k a)) + R (k a))
      have hSub : ContDiff ℝ 1 (fun x : Plane ↦ x-R (k a)) := contDiff_id.sub contDiff_const
      exact (hSub.const_smul (r a)).add contDiff_const
    have hCF : ContDiffAt ℝ 1 (e ∘ F a.val) (H a (R (k a))) := by
      rw [show H a (R (k a)) = R (k a) from homothety_apply_same _ _]
      exact (hRegular a.val (k a) (hK a).1).1
    refine ⟨hCF.comp _ hH.contDiffAt,?_⟩
    intro x y he
    rw [hDer,hDer] at he
    exact (hRegular a.val (k a) (hK a).1).2
      ((smul_right_injective Plane (hK a).2.1.1.ne') he)
  let B := {a : A // e p ∈ G a '' Δ}
  have hBig : ∃ (j : B → Fin 3) (L' : B → Plane ≃L[ℝ] Plane),
      (∀ b : B, G b.val (R (j b)) = e p ∧
        (L' b : Plane →L[ℝ] Plane) = fderiv ℝ (G b.val) (R (j b))) ∧
      (⋃ b : B, (L' b).symm ⁻¹' referenceTriangleCornerCone (j b)) = {u | 0 ≤ ell u} ∧
      Pairwise (fun a b : B ↦ Disjoint ((L' a).symm ⁻¹' referenceTriangleCornerSector (j a))
        ((L' b).symm ⁻¹' referenceTriangleCornerSector (j b))) := by
    rcases hLocal with hL | ⟨g,hg,hg0,hNZ,hL⟩
    · exact exists_tangentFan_of_finite_triangle_cover G (e p) ell hC' hI'
        (fun a _ ↦ ⟨k a,hK0 a⟩) hReg' hDisj'
        ((hNear.and hL).mono fun _ ⟨h₁,h₂⟩ ↦ h₁.trans h₂)
    · exact exists_tangentFan_of_smooth_boundary_cover G (e p) g ell hg hg0 hNZ hC' hI'
        (fun a _ ↦ ⟨k a,hK0 a⟩) hReg' hDisj'
        ((hNear.and hL).mono fun _ ⟨h₁,h₂⟩ ↦ h₁.trans h₂)
  obtain ⟨j,L',hL',hCover,hDisjoint⟩ := hBig
  have hk' (b : B) : j b = k b.val := hUnique b.val (j b) (hL' b).1
  let bOf (a : A) : B := ⟨a,R (k a),corner_mem _,hK0 a⟩
  let L (a : A) : Plane ≃L[ℝ] Plane :=
    ContinuousLinearEquiv.ofBijective (D a)
      (LinearMap.ker_eq_bot.mpr (hRegular a.val (k a) (hK a).1).2)
      (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective
        (f := (D a).toLinearMap)).mp (hRegular a.val (k a) (hK a).1).2))
  have hL'val (b : B) (u : Plane) : L' b u = r b.val • L b.val u := by
    change (L' b : Plane →L[ℝ] Plane) u = r b.val • D b.val u
    rw [(hL' b).2,hk']
    exact hDer b.val u
  have hinv (b : B) (u : Plane) : (L' b).symm u = (r b.val)⁻¹ • (L b.val).symm u := by
    apply (L' b).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,hL'val,map_smul,← mul_smul,
      mul_inv_cancel₀ (hK b.val).2.1.1.ne',one_smul,ContinuousLinearEquiv.apply_symm_apply]
  have hConeEq (b : B) :
      (L' b).symm ⁻¹' referenceTriangleCornerCone (j b) =
      (L b.val).symm ⁻¹' referenceTriangleCornerCone (k b.val) := by
    ext u
    simp only [mem_preimage,hinv,hk']
    exact cone_smul_iff _ (inv_pos.mpr (hK b.val).2.1.1)
  have hSectorEq (b : B) :
      (L' b).symm ⁻¹' referenceTriangleCornerSector (j b) =
      (L b.val).symm ⁻¹' referenceTriangleCornerSector (k b.val) := by
    ext u
    simp only [mem_preimage,hinv,hk']
    exact sector_smul_iff _ (inv_pos.mpr (hK b.val).2.1.1)
  refine ⟨k,L,fun a ↦ ⟨(hK a).1,rfl⟩,?_,?_⟩
  · rw [← hCover]
    ext u
    simp only [mem_iUnion,hConeEq]
    exact ⟨fun ⟨a,ha⟩ ↦ ⟨bOf a,ha⟩,fun ⟨b,hb⟩ ↦ ⟨b.val,hb⟩⟩
  · intro a b hab
    have hne : bOf a ≠ bOf b := fun h ↦ hab (congrArg Subtype.val h)
    simpa only [hSectorEq] using hDisjoint hne

/-- The sum of actual induced material edge angles at a vertex is the
plane or half-plane angle of its local cover. The face derivatives are
read in one common vertex chart only at the incident corners, even if
their original face charts are different. -/
public theorem vertexAngleSum_of_materialChart_local_cover
    {M E T VI VB : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype T]
    (X : M → E) (F : T → Plane → M) (vertex : T × Fin 3 → VI ⊕ VB) (v : VI ⊕ VB)
    (p : M) (e : OpenPartialHomeomorph M Plane) (hp : p ∈ e.source)
    (hC : ∀ i, ContinuousOn (F i) Δ) (hI : ∀ i, InjOn (F i) Δ)
    (hCorner : ∀ i, p ∈ F i '' Δ → ∃ k, F i (R k) = p)
    (hDisj : Pairwise (fun i j ↦ Disjoint (F i '' interior Δ) (F j '' interior Δ)))
    (hRegular : ∀ i k, F i (R k) = p →
      ContDiffAt ℝ 1 (e ∘ F i) (R k) ∧ Injective (fderiv ℝ (e ∘ F i) (R k)))
    (hPositive : ∀ i k, F i (R k) = p → 0 < (fderiv ℝ (e ∘ F i) (R k)).toLinearMap.det)
    (hContinuousAt : ∀ i k, F i (R k) = p → ContinuousAt (F i) (R k))
    (hLabels : ∀ i j, F i (R (j+1)) = p ↔ vertex (i,j) = v)
    (hX : ContDiffAt ℝ 1 (X ∘ e.symm) (e p)) (hImm : Injective (fderiv ℝ (X ∘ e.symm) (e p)))
    (ell : Plane →L[ℝ] ℝ)
    (hLocal :
      (∀ᶠ w in 𝓝 (e p), (e.symm w ∈ ⋃ i, F i '' Δ) ↔ 0 ≤ ell (w-e p)) ∨
      ∃ g : Plane → ℝ, HasFDerivAt g ell (e p) ∧ g (e p) = 0 ∧ ell ≠ 0 ∧
        ∀ᶠ w in 𝓝 (e p), (e.symm w ∈ ⋃ i, F i '' Δ) ↔ 0 ≤ g w) :
    let angles (c : T × Fin 3) := InnerProductGeometry.angle
      (-(deriv (X ∘ F c.1 ∘ coordinateTriangleEdge c.2) 1))
      (deriv (X ∘ F c.1 ∘ coordinateTriangleEdge (c.2+1)) 0)
    letI : Decidable (ell = 0) := Classical.propDecidable _
    vertexAngleSum vertex angles v = if ell = 0 then 2 * Real.pi else Real.pi := by
  classical
  intro angles
  obtain ⟨k,L,hL,hCover,hSectors⟩ := exists_materialChart_tangentFan_of_local_cover
    F p e hp hC hI hCorner hDisj hRegular ell hLocal
  let A := {i : T // p ∈ F i '' Δ}
  let B := {c : T × Fin 3 // vertex c = v}
  let f (a : A) : B := ⟨(a.val,k a-1),(hLabels _ _).mp
    (by rw [sub_add_cancel]; exact (hL a).1)⟩
  have hf : Bijective f := by
    refine ⟨fun a b h ↦ Subtype.ext (congrArg (fun b : B ↦ b.val.1) h),?_⟩
    rintro ⟨⟨i,j⟩,hi⟩
    have hj := (hLabels i j).mpr hi
    let a : A := ⟨i,R (j+1),corner_mem _,hj⟩
    have hk : k a = j+1 := corner_injective
      (hI i (corner_mem _) (corner_mem _) ((hL a).1.trans hj.symm))
    exact ⟨a,Subtype.ext (by change (i,k a-1) = (i,j); rw [hk,add_sub_cancel_right])⟩
  let idx := Equiv.ofBijective f hf
  let _ : Fintype A := Fintype.ofFinite A
  let Y := X ∘ e.symm
  let aRay (a : A) := L a (R (finRotate 3 (k a)) - R (k a))
  let bRay (a : A) := L a (R (finRotate 3 (finRotate 3 (k a))) - R (k a))
  have hRead (a : A) : angles (idx a).val =
      InnerProductGeometry.angle (fderiv ℝ Y (e p) (aRay a)) (fderiv ℝ Y (e p) (bRay a)) := by
    let j := k a - 1
    have hK : j + 1 = k a := sub_add_cancel _ _
    let Q := e ∘ F a.val
    have hCornerQ : Q (R (k a)) = e p := congrArg e (hL a).1
    have hLoc (i : Fin 3) (t : ℝ) (hAt : coordinateTriangleEdge i t = R (k a)) :
        deriv (X ∘ F a.val ∘ coordinateTriangleEdge i) t =
        deriv (Y ∘ Q ∘ coordinateTriangleEdge i) t := by
      have hFc : ContinuousAt (F a.val) (coordinateTriangleEdge i t) := by
        rw [hAt]
        exact hContinuousAt a.val (k a) (hL a).1
      have hN : e.source ∈ 𝓝 (F a.val (coordinateTriangleEdge i t)) := by
        rw [hAt,(hL a).1]
        exact e.open_source.mem_nhds hp
      have hW : ∀ᶠ u in 𝓝 t, F a.val (coordinateTriangleEdge i u) ∈ e.source :=
        (hFc.comp (contDiff_coordinateTriangleEdge i).continuous.continuousAt) hN
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [hW] with u hu
      change X (F a.val (coordinateTriangleEdge i u)) =
        X (e.symm (e (F a.val (coordinateTriangleEdge i u))))
      rw [e.left_inv hu]
    have hEnd : coordinateTriangleEdge j 1 = R (k a) :=
      (referenceTriangleCorner_eq_edge_rays j).1.trans (congrArg R hK)
    have hStart : coordinateTriangleEdge (j+1) 0 = R (k a) :=
      (coordinateTriangleEdge_next_start j).trans hEnd
    have hQ : DifferentiableAt ℝ Q (R (j+1)) := by
      rw [hK]
      exact (hRegular a.val (k a) (hL a).1).1.differentiableAt one_ne_zero
    have hY : DifferentiableAt ℝ Y (Q (R (j+1))) := by
      rw [hK,hCornerQ]
      exact hX.differentiableAt one_ne_zero
    change InnerProductGeometry.angle (-(deriv (X ∘ F a.val ∘ coordinateTriangleEdge j) 1))
      (deriv (X ∘ F a.val ∘ coordinateTriangleEdge (j+1)) 0) = _
    rw [hLoc j 1 hEnd,hLoc (j+1) 0 hStart]
    have h := immersedTriangleCorner_angle_eq_derivative_rays j hQ hY
    simpa only [hK,hCornerQ,Y,Q,aRay,bRay,← (hL a).2,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] using h
  have hPos (a : A) : 0 < (L a).toLinearEquiv.toLinearMap.det := by
    change 0 < ((L a : Plane →L[ℝ] Plane).toLinearMap.det)
    rw [(hL a).2]
    exact hPositive a.val (k a) (hL a).1
  unfold vertexAngleSum
  rw [← idx.sum_comp (fun b ↦ angles b.val)]
  simp_rw [hRead]
  exact sum_induced_corner_angles_of_derivative_tiling Y (e p) hImm k L ell hPos hCover hSectors

end LeanGeometry.Ilmanen1995

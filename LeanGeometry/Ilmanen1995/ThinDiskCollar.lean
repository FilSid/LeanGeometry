module

public import LeanGeometry.Ilmanen1995.CollaredMaterialDiskGluing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-! # Model collars in arbitrarily thin coordinate annuli

Ilmanen (1995), §4, Theorem 1(iii), pp. 24–25. A coordinate disk can be
enlarged by any positive amount inside its chart. Pull the inner closed
disk back to Euclidean space and dilate by a small positive factor there.
The resulting model coordinates put the prescribed annulus entirely in
the enlargement. The exterior overlap has model radii strictly above two.
-/

namespace LeanGeometry.Ilmanen1995.CollaredRegion

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)
private noncomputable abbrev complexDisk : Opens ℂ := ⟨ball 0 (9 / 4), isOpen_ball⟩

private noncomputable def openBallParam {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (c : F) {R : ℝ} (hR : 0 < R) :
    Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) F (⟨ball c R, isOpen_ball⟩ : Opens F) ∞ where
  toFun x := ⟨OpenPartialHomeomorph.univBall c R x, by
    change OpenPartialHomeomorph.univBall c R x ∈ ball c R
    rw [← OpenPartialHomeomorph.univBall_target c hR]
    exact (OpenPartialHomeomorph.univBall c R).map_source (by simp)⟩
  invFun y := (OpenPartialHomeomorph.univBall c R).symm y.val
  left_inv _ := (OpenPartialHomeomorph.univBall c R).left_inv (by simp)
  right_inv y := Subtype.ext ((OpenPartialHomeomorph.univBall c R).right_inv
    (OpenPartialHomeomorph.ball_subset_univBall_target c R y.property))
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    OpenPartialHomeomorph.contDiff_univBall.contMDiff
  contMDiff_invFun := OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp_contMDiff
    contMDiff_subtype_val (fun y ↦ y.property)

private noncomputable def modelCoordinates : Diffeomorph IC IP complexDisk modelDisk ∞ :=
  Complex.equivRealProdCLM.toDiffeomorph.subtype (U := complexDisk) (V := modelDisk) fun w ↦ by
    change w ∈ ball (0 : ℂ) (9 / 4) ↔
      ‖Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM w)‖ < 9 / 4
    rw [Complex.equivRealProdCLM.symm_apply_apply, mem_ball_zero_iff]

/-- A smooth identification with the recognition disk, compressing the
closed inner ball into model radius one. Thus the full inverse collar
has radii strictly between `r` and `R` in the original coordinates. -/
public theorem exists_thinDiskCollar (c : E2) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    let T : Opens E2 := ⟨ball c R, isOpen_ball⟩
    ∃ k : Diffeomorph I2 IP T modelDisk ∞,
      (∀ x : T, ‖x.val - c‖ ≤ r → ‖Complex.equivRealProdCLM.symm (k x).val‖ ≤ 1) ∧
      ∀ w : modelDisk, 1 < ‖Complex.equivRealProdCLM.symm w.val‖ →
        ‖(k.symm w).val - c‖ ∈ Ioo r R := by
  intro T
  let b := OpenPartialHomeomorph.univBall c R
  let f := openBallParam c (hr.trans hrR)
  let L := Complex.orthonormalBasisOneI.repr.symm
  let g := OpenPartialHomeomorph.univBall (0 : ℂ) (9 / 4)
  have hK : IsCompact (b.symm '' closedBall c r) :=
    (isCompact_closedBall c r).image_of_continuousOn
      ((OpenPartialHomeomorph.continuousOn_univBall_symm c R).mono (closedBall_subset_ball hrR))
  obtain ⟨B, hB, hbound⟩ := hK.isBounded.subset_ball_lt 0 0
  have hg : ContinuousAt g 0 := (OpenPartialHomeomorph.continuous_univBall _ _).continuousAt
  obtain ⟨ε, hε, hsmall⟩ := Metric.continuousAt_iff.mp hg 1 zero_lt_one
  have hpos := div_pos hε hB
  let d := (LinearEquiv.smulOfNeZero ℝ ℂ (ε / B) hpos.ne').toContinuousLinearEquiv
  let k : Diffeomorph I2 IP T modelDisk ∞ :=
    (((f.symm.trans L.toContinuousLinearEquiv.toDiffeomorph).trans d.toDiffeomorph).trans
      (openBallParam (0 : ℂ) (by norm_num : (0 : ℝ) < 9 / 4))).trans modelCoordinates
  have hk (x : T) (hx : ‖x.val - c‖ ≤ r) : ‖Complex.equivRealProdCLM.symm (k x).val‖ ≤ 1 := by
    have hx' : ‖b.symm x.val‖ < B := mem_ball_zero_iff.mp (hbound
      (mem_image_of_mem _ (mem_closedBall.mpr (by rwa [dist_eq_norm]))))
    have hcoord (w : complexDisk) : (modelCoordinates w).val = Complex.equivRealProdCLM w.val := by
      unfold modelCoordinates
      rw [Diffeomorph.subtype_apply_coe]
      rfl
    change ‖Complex.equivRealProdCLM.symm (modelCoordinates
      (openBallParam (0 : ℂ) (by norm_num : (0 : ℝ) < 9 / 4)
        (d (L (b.symm x.val))))).val‖ ≤ 1
    rw [hcoord]
    change ‖Complex.equivRealProdCLM.symm
      (Complex.equivRealProdCLM (g ((ε / B) • L (b.symm x.val))))‖ ≤ 1
    rw [Complex.equivRealProdCLM.symm_apply_apply]
    have hs : dist ((ε / B) • L (b.symm x.val)) 0 < ε := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hpos.le, L.norm_map]
      exact (mul_lt_mul_of_pos_left hx' hpos).trans_eq (div_mul_cancel₀ _ hB.ne')
    simpa only [g, OpenPartialHomeomorph.univBall_apply_zero, dist_zero_right] using
      (hsmall hs).le
  refine ⟨k, hk, fun w hw ↦ ⟨lt_of_not_ge fun h ↦ hw.not_ge ?_, ?_⟩⟩
  · simpa only [k.apply_symm_apply] using hk (k.symm w) h
  · rw [← dist_eq_norm]
    exact (k.symm w).property

variable {N E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

private theorem exists_complexChart {T : Opens N} (k : Diffeomorph J IP T modelDisk ∞) :
    ∃ e : OpenPartialHomeomorph N ℂ, e.source = T ∧ e.target = ball 0 (9 / 4) ∧
      (∀ x : T, e x.val = Complex.equivRealProdCLM.symm (k x).val) ∧
      IsLocalDiffeomorphOn IC J ∞ e.symm e.target := by
  let d := k.trans modelCoordinates.symm
  have hV : Nonempty complexDisk := ⟨⟨0, mem_ball_self (by norm_num : (0 : ℝ) < 9 / 4)⟩⟩
  have hT : Nonempty T := hV.map d.symm
  let G : PartialDiffeomorph J IC T complexDisk ∞ :=
    { toPartialEquiv := d.toEquiv.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := d.contMDiff.contMDiffOn
      contMDiffOn_invFun := d.symm.contMDiff.contMDiffOn }
  let F := G.liftOpens hT hV
  refine ⟨F.toOpenPartialHomeomorph, ?_, ?_, ?_, ?_⟩
  · rw [PartialDiffeomorph.toOpenPartialHomeomorph_source, PartialDiffeomorph.liftOpens_source]
    change Subtype.val '' (univ : Set T) = _
    rw [image_univ, Subtype.range_val]
  · rw [PartialDiffeomorph.toOpenPartialHomeomorph_target, PartialDiffeomorph.liftOpens_target]
    change Subtype.val '' (univ : Set complexDisk) = _
    rw [image_univ, Subtype.range_val]
    rfl
  · intro x
    rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, PartialDiffeomorph.liftOpens_apply_coe]
    change (modelCoordinates.symm (k x)).val = _
    unfold modelCoordinates
    rw [Diffeomorph.subtype_symm_apply_coe]
    rfl
  · intro w
    exact F.symm.isLocalDiffeomorphAt IC J ∞ w.property

/-- A model disk chart on the inverse image of a coordinate ball. Its
ambient inverse on the prescribed annulus is the inverse of `k` in complex
coordinates, so the two maps can be used for filling and gluing together. -/
public theorem exists_thinDiskCollar_of_chart (O : OpenPartialHomeomorph N E2)
    (hO : ContMDiffOn J I2 ∞ O O.source) (hO' : ContMDiffOn I2 J ∞ O.symm O.target)
    (c : E2) {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : closedBall c R ⊆ O.target) :
    ∃ (T : Opens N) (k : Diffeomorph J IP T modelDisk ∞) (e : OpenPartialHomeomorph N ℂ),
      (T : Set N) = O.symm '' ball c R ∧ e.source = T ∧ e.target = ball 0 (9 / 4) ∧
      (∀ x : T, e x.val = Complex.equivRealProdCLM.symm (k x).val) ∧
      (∀ w : modelDisk, e.symm (Complex.equivRealProdCLM.symm w.val) = (k.symm w).val) ∧
      MapsTo e (O.symm '' closedBall c r) (closedBall 0 1) ∧
      IsLocalDiffeomorphOn IC J ∞ e.symm collarAnnulus ∧ InjOn e.symm collarAnnulus ∧
      MapsTo e.symm collarAnnulus ((T : Set N) \ O.symm '' closedBall c r) := by
  let U : Opens E2 := ⟨ball c R, isOpen_ball⟩
  have hu : ball c R ⊆ O.target := ball_subset_closedBall.trans hR
  let T : Opens N := ⟨O.symm '' ball c R, O.symm.isOpen_image_of_subset_source isOpen_ball hu⟩
  have ht : (T : Set N) ⊆ O.source := (image_mono hu).trans O.symm.mapsTo.image_subset
  have hmap : MapsTo O T U := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [O.right_inv (hu hz)]
  let d : Diffeomorph J I2 T U ∞ :=
    { toFun := fun x ↦ ⟨O x.val, hmap x.property⟩
      invFun := fun v ↦ ⟨O.symm v.val, mem_image_of_mem O.symm v.property⟩
      left_inv := fun x ↦ Subtype.ext (O.left_inv (ht x.property))
      right_inv := fun v ↦ Subtype.ext (O.right_inv (hu v.property))
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
        (hO.comp_contMDiff contMDiff_subtype_val fun x ↦ ht x.property)
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
        (hO'.comp_contMDiff contMDiff_subtype_val fun v ↦ hu v.property) }
  obtain ⟨k₀, hk₀, _⟩ := exists_thinDiskCollar c hr hrR
  let k := d.trans k₀
  obtain ⟨e, hs, htgt, he, hloc⟩ := exists_complexChart k
  have hdom : collarAnnulus ⊆ e.target := by
    rw [htgt]
    exact fun _ hw ↦ mem_ball_zero_iff.mpr hw.2
  have hsmall : MapsTo e (O.symm '' closedBall c r) (closedBall 0 1) := by
    rintro _ ⟨z, hz, rfl⟩
    let x : T := ⟨O.symm z, mem_image_of_mem O.symm (closedBall_subset_ball hrR hz)⟩
    rw [mem_closedBall_zero_iff, he x]
    apply hk₀ (d x)
    change ‖O (O.symm z) - c‖ ≤ r
    rw [O.right_inv (hu (closedBall_subset_ball hrR hz)), ← dist_eq_norm]
    exact hz
  refine ⟨T, k, e, rfl, hs, htgt, he, ?_, hsmall, fun w ↦ hloc ⟨w, hdom w.property⟩,
    e.symm.injOn.mono hdom, fun w hw ↦ ⟨hs ▸ e.map_target (hdom hw), ?_⟩⟩
  · intro w
    have hn := he (k.symm w)
    rw [k.apply_symm_apply] at hn
    rw [← hn, e.left_inv (by rw [hs]; exact (k.symm w).property)]
  · intro hin
    have hle := mem_closedBall_zero_iff.mp (hsmall hin)
    rw [e.right_inv (hdom hw)] at hle
    exact hw.1.not_ge hle

/-- Removing the closed model cores from a family of disjoint disks gives
exactly the open outer subannulus in every collar. In particular the target
overlap condition and the coordinate identity for prescribed disk gluing
hold with this common choice of `W`. -/
public theorem thinDiskCollar_overlap {ι : Type*}
    (T : ι → Opens N) (k : ∀ i, Diffeomorph J IP (T i) modelDisk ∞)
    (e : ι → OpenPartialHomeomorph N ℂ)
    (hs : ∀ i, (e i).source = T i) (ht : ∀ i, (e i).target = ball 0 (9 / 4))
    (he : ∀ i (x : T i), e i x.val = Complex.equivRealProdCLM.symm (k i x).val)
    (hT : Pairwise (Disjoint on fun i ↦ (T i : Set N))) :
    let D := fun i ↦ (e i).symm '' closedBall 0 2
    let W := {w : ℂ | 2 < ‖w‖ ∧ ‖w‖ < 9 / 4}
    W.Nonempty ∧ W ⊆ {w : ℂ | 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4} ∧
      (∀ i, IsCompact (D i) ∧ D i ⊆ T i) ∧
      (∀ i (x : T i), x.val ∈ D i ↔ ‖Complex.equivRealProdCLM.symm (k i x).val‖ ≤ 2) ∧
      (∀ i w, w ∈ collarAnnulus → ((e i).symm w ∉ ⋃ j, D j ↔ w ∈ W)) ∧
      (∀ i (x : T i), x.val ∉ ⋃ j, D j → Complex.equivRealProdCLM.symm (k i x).val ∈ W) ∧
      ∀ i w, w ∈ collarAnnulus → ∃ hx : (e i).symm w ∈ T i,
        (k i ⟨(e i).symm w, hx⟩).val = Complex.equivRealProdCLM w := by
  intro D W
  have hdom (i : ι) : closedBall 0 2 ⊆ (e i).target := by
    rw [ht]
    exact closedBall_subset_ball (by norm_num)
  have hw (i : ι) {w : ℂ} (h : w ∈ collarAnnulus) : w ∈ (e i).target := by
    rw [ht]
    exact mem_ball_zero_iff.mpr h.2
  have hD (i : ι) : D i ⊆ T i := by
    rw [← hs]
    exact (image_mono (hdom i)).trans (e i).symm.mapsTo.image_subset
  have hcore (i : ι) (x : T i) : x.val ∈ D i ↔ ‖Complex.equivRealProdCLM.symm (k i x).val‖ ≤ 2 := by
    rw [← he, ← mem_closedBall_zero_iff]
    constructor
    · rintro ⟨z, hz, hzx⟩
      rwa [← hzx, (e i).right_inv (hdom i hz)]
    exact fun hx ↦ ⟨_, hx, (e i).left_inv (by rw [hs]; exact x.property)⟩
  have hmem (i : ι) (x : T i) (hx : x.val ∉ ⋃ j, D j) : e i x.val ∈ W := by
    have hx' : x.val ∈ (e i).source := by rw [hs]; exact x.property
    refine ⟨lt_of_not_ge fun h ↦ hx (mem_iUnion.mpr ⟨i, _, mem_closedBall_zero_iff.mpr h,
      (e i).left_inv hx'⟩), mem_ball_zero_iff.mp ?_⟩
    rw [← ht i]
    exact (e i).map_source hx'
  refine ⟨?_, fun _ hz ↦ ⟨hz.1.le, hz.2⟩, fun i ↦ ⟨?_, hD i⟩, hcore, ?_,
    fun i x hx ↦ he i x ▸ hmem i x hx, ?_⟩
  · refine ⟨((17 / 8 : ℝ) : ℂ), ?_⟩
    change 2 < ‖((17 / 8 : ℝ) : ℂ)‖ ∧ ‖((17 / 8 : ℝ) : ℂ)‖ < 9 / 4
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  · exact (isCompact_closedBall _ _).image_of_continuousOn
      ((e i).symm.continuousOn.mono (hdom i))
  · intro i w h
    have hx : (e i).symm w ∈ T i := (hs i).subset ((e i).map_target (hw i h))
    constructor
    · intro hn
      simpa only [(e i).right_inv (hw i h)] using hmem i ⟨_, hx⟩ hn
    intro hW hin
    obtain ⟨j, hj⟩ := mem_iUnion.mp hin
    by_cases hij : i = j
    · subst j
      obtain ⟨z, hz, heq⟩ := hj
      have hzw := (e i).symm.injOn (hdom i hz) (hw i h) heq
      exact hW.1.not_ge (hzw ▸ mem_closedBall_zero_iff.mp hz)
    exact disjoint_left.mp (hT hij) hx (hD j hj)
  · intro i w h
    have hx : (e i).symm w ∈ T i := (hs i).subset ((e i).map_target (hw i h))
    refine ⟨hx, Complex.equivRealProdCLM.symm.injective ?_⟩
    rw [Complex.equivRealProdCLM.symm_apply_apply, ← he]
    exact (e i).right_inv (hw i h)

end LeanGeometry.Ilmanen1995.CollaredRegion

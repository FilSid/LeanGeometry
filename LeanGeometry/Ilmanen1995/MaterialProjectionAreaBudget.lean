module

public import LeanGeometry.Ilmanen1995.MaterialProjectionCounting
public import LeanGeometry.Ilmanen1995.CompactProjectionSheets
public import LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # A Gram area bound on actual material projection fibers -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal MeasureTheory Topology

local notation "Plane" => ℝ × ℝ

/-- The full extended fiber cardinal of a covering projection is locally
constant, including the possibly empty or infinite fibers. -/
public theorem isLocallyConstant_extended_card_fiber_of_isCoveringMapOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    {U : Set Y} (h : IsCoveringMapOn p U) :
    IsLocallyConstant (fun y : U ↦ ENat.card ↥(p ⁻¹' {(y : Y)})) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨hDisc,V,hxV,hV,hgV,H,hH⟩ := h x x.property
  refine ⟨Subtype.val ⁻¹' V,hV.preimage continuous_subtype_val,hxV,fun y hy ↦ ?_⟩
  let hyCov : IsEvenlyCovered p (y : Y) ↥(p ⁻¹' {(x : Y)}) :=
    ⟨hDisc,V,hy,hV,hgV,H,hH⟩
  exact (ENat.card_congr hyCov.fiberHomeomorph.toEquiv).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthogonal projection cannot increase the intrinsic area
Jacobian on any finite-dimensional tangent subspace. -/
public theorem tangentProjectionJacobian_le_one (P T : Submodule ℝ E) :
    tangentProjectionJacobian P T ≤ 1 := by
  let : MeasurableSpace T := borel T
  let : BorelSpace T := ⟨rfl⟩
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let L : T →L[ℝ] P := P.orthogonalProjectionOnto.comp T.subtypeL
  let B := Metric.ball (0 : T) 1
  let d : ℝ := Module.finrank ℝ T
  let μ : Measure T := μH[d]
  have hLip : LipschitzWith 1 L :=
    fun x y ↦ P.lipschitzWith_orthogonalProjectionOnto (x : E) (y : E)
  have hPos : 0 < μ B := Metric.isOpen_ball.measure_pos μ ⟨0,Metric.mem_ball_self zero_lt_one⟩
  have hFin : μ B ≠ ⊤ := measure_ball_ne_top
  have hBound : ENNReal.ofReal L.toLinearMap.normDet * μ B ≤ 1 * μ B := by
    rw [← L.toLinearMap.hausdorffMeasure_image B]
    simpa [μ,d] using
      hLip.hausdorffMeasure_image_le (show 0 ≤ d by positivity) B
  have h := (ENNReal.mul_le_mul_iff_left hPos.ne' hFin).mp hBound
  rw [← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h

/-- Counting all material preimages in a measurable chart piece under
orthogonal projection gives at most its actual Gram area. -/
public theorem lintegral_orthogonalProjection_fiber_card_le_coareaArea
    (F : Plane → E) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ)
    {U A : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hA : MeasurableSet A) (hAU : A ⊆ U) :
    let p (x : Plane) := e (P.orthogonalProjectionOnto (F x))
    AEMeasurable (fun y ↦ (ENat.card ↥{x ∈ A | p x = y} : ℝ≥0∞)) volume ∧
      (∫⁻ y : ℂ, (ENat.card ↥{x ∈ A | p x = y} : ℝ≥0∞)) ≤
        (volume.withDensity (coareaAreaDensity F U)) A := by
  intro p
  obtain ⟨hM,hEq⟩ := lintegral_orthogonalProjection_coareaArea_eq_extended_fiber_card F P e hU hF hA hAU
  refine ⟨hM,?_⟩
  have h := hEq (1 : ℂ → ℝ≥0∞) measurable_const
  simp only [Pi.one_apply,mul_one] at h
  rw [← h, ← setLIntegral_one]
  exact lintegral_mono fun z ↦ (ENNReal.ofReal_le_ofReal
    (tangentProjectionJacobian_le_one P (fderiv ℝ F z).toLinearMap.range)).trans_eq ENNReal.ofReal_one

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 1800000 in
/-- Two-sided control of the total projected count when the
intrinsic Jacobian has a lower bound in every source chart. -/
public theorem lintegral_projected_fiber_card_bounds
    (S : ProperImmersedSurfaceSlice M E) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ)
    {K : Set M} (hK : MeasurableSet K) (c : ℝ)
    (hc : ∀ i z, z ∈ (S.charts i).target → S.inverse i z ∈ K →
      c ≤ tangentProjectionJacobian P (fderiv ℝ (S.position ∘ S.inverse i) z).toLinearMap.range) :
    let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
    let N (y : ℂ) := (ENat.card ↥{x ∈ K | p x = y} : ℝ≥0∞)
    AEMeasurable N volume ∧ ENNReal.ofReal c * S.area K ≤ (∫⁻ y, N y) ∧
      (∫⁻ y, N y) ≤ S.area K := by
  classical
  intro p N
  let U (i : ℕ) := (S.charts i).source
  let V (i : ℕ) := (S.charts i).target
  let A (i : ℕ) := K ∩ disjointed U i
  let B (i : ℕ) := (S.inverse i) ⁻¹' (A i) ∩ V i
  let γ (i : ℕ) (y : ℂ) := ENat.card ↥{z ∈ B i | p (S.inverse i z) = y}
  let m (i : ℕ) (y : ℂ) := (γ i y : ℝ≥0∞)
  have hU (i : ℕ) : MeasurableSet (U i) := (S.charts i).open_source.measurableSet
  have hV (i : ℕ) : IsOpen (V i) := (S.charts i).open_target
  have hA (i : ℕ) : MeasurableSet (A i) := hK.inter (MeasurableSet.disjointed hU i)
  have hSub (i : ℕ) : A i ⊆ U i := inter_subset_right.trans (disjointed_subset U i)
  have hAll : (⋃ i, A i) = K := by
    have hCover : (⋃ i, U i) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (S.cover x)
    simp only [A,← inter_iUnion,iUnion_disjointed,hCover,inter_univ]
  have hDisj : Pairwise (Disjoint on A) :=
    pairwise_disjoint_mono (disjoint_disjointed U) (fun _ ↦ inter_subset_right)
  have hB (i : ℕ) : MeasurableSet (B i) := ((S.inverseMeasurable i) (hA i)).inter (hV i).measurableSet
  have hLocal (i : ℕ) : AEMeasurable (m i) volume ∧
      ENNReal.ofReal c * S.area (A i) ≤ (∫⁻ y, m i y) ∧ (∫⁻ y, m i y) ≤ S.area (A i) := by
    let F := S.position ∘ S.inverse i
    let ν := (volume : Measure Plane).withDensity (coareaAreaDensity F (V i))
    obtain ⟨hM,hBound⟩ := lintegral_orthogonalProjection_fiber_card_le_coareaArea F P e
      (hV i) ((S.smooth i).of_le (by norm_num)) (hB i) inter_subset_right
    have hArea := congrArg (fun μ : Measure M ↦ μ (A i)) (S.area_chart i)
    rw [Measure.restrict_apply (hA i), inter_eq_left.mpr (hSub i),
      Measure.map_apply (S.inverseMeasurable i) (hA i)] at hArea
    have hAreaB : ν (B i) = S.area (A i) := by
      have hν : ν.restrict (V i) = ν := by
        unfold ν coareaAreaDensity
        rw [withDensity_indicator (hV i).measurableSet, restrict_withDensity (hV i).measurableSet,
          Measure.restrict_restrict_of_subset Subset.rfl]
      exact (Measure.restrict_apply' (μ := ν) (hV i).measurableSet).symm.trans
        ((congrArg (fun ρ : Measure Plane ↦ ρ (S.inverse i ⁻¹' A i)) hν).trans hArea.symm)
    refine ⟨hM,?_,hBound.trans_eq hAreaB⟩
    have he := (lintegral_orthogonalProjection_coareaArea_eq_extended_fiber_card F P e
      (hV i) ((S.smooth i).of_le (by norm_num)) (hB i) inter_subset_right).2
        (1 : ℂ → ℝ≥0∞) measurable_const
    simp only [Pi.one_apply,mul_one] at he
    rw [← hAreaB, ← setLIntegral_const, ← show
      (∫⁻ z in B i, ENNReal.ofReal (tangentProjectionJacobian P
        (fderiv ℝ F z).toLinearMap.range) ∂ν) = (∫⁻ y, m i y) from he]
    exact setLIntegral_mono' (hB i) fun z hz ↦ ENNReal.ofReal_le_ofReal (hc i z hz.2 hz.1.1)
  have hCard (i : ℕ) (y : ℂ) : γ i y = ENat.card ↥{x ∈ A i | p x = y} := by
    let a := S.charts i
    have hInv (x : M) (hx : x ∈ A i) : S.inverse i (a x) = x :=
      (S.inverse_eq i (a.map_source (hSub i hx))).trans (a.left_inv (hSub i hx))
    let c : ↥{z ∈ B i | p (S.inverse i z) = y} ≃ ↥{x ∈ A i | p x = y} :=
      { toFun := fun z ↦ ⟨S.inverse i z,z.property.1.1,z.property.2⟩
        invFun := fun x ↦ ⟨a x,⟨by rw [mem_preimage, hInv x x.property.1]; exact x.property.1,
            a.map_source (hSub i x.property.1)⟩,by rw [hInv x x.property.1]; exact x.property.2⟩
        left_inv := fun z ↦ Subtype.ext (by
          change a (S.inverse i z) = (z : Plane)
          rw [S.inverse_eq i z.property.1.2,a.right_inv z.property.1.2])
        right_inv := fun x ↦ Subtype.ext (hInv x x.property.1) }
    exact ENat.card_congr c
  have hSum (y : ℂ) : (ENat.card ↥{x ∈ K | p x = y} : ℝ≥0∞) = ∑' i, m i y := by
    let D (i : ℕ) := {x ∈ A i | p x = y}
    have hD : (⋃ i, D i) = {x ∈ K | p x = y} := by
      change (⋃ i, A i ∩ p ⁻¹' {y}) = K ∩ p ⁻¹' {y}
      rw [← iUnion_inter,hAll]
    have hDD : Pairwise (Disjoint on D) :=
      pairwise_disjoint_mono hDisj (fun _ _ hx ↦ hx.1)
    simp only [m,hCard, ← ENNReal.tsum_one,← hD]
    exact tsum_iUnion (t := D) (f := fun _ : M ↦ (1 : ℝ≥0∞))
      (fun i _ j _ hij ↦ hDD hij)
  have hM (i : ℕ) : AEMeasurable (m i) volume := (hLocal i).1
  refine ⟨(AEMeasurable.tsum hM).congr (.of_forall fun y ↦ (hSum y).symm),?_⟩
  have hsum : (∫⁻ y, N y) = ∑' i, ∫⁻ y, m i y := by
    unfold N
    simp_rw [hSum]
    rw [lintegral_tsum hM]
  have ht : S.area K = ∑' i, S.area (A i) := by rw [← measure_iUnion hDisj hA,hAll]
  rw [hsum,ht,← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum fun i ↦ (hLocal i).2.1,tsum_le_tsum fun i ↦ (hLocal i).2.2⟩

/-- Integrating the full material fiber count of orthogonal projection
over the plane costs at most the Gram area of the actual measurable
material set. A disjoint refinement of the atlas counts each material
point once, even when spatial sheets overlap. -/
public theorem lintegral_projected_fiber_card_le_area
    (S : ProperImmersedSurfaceSlice M E) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ)
    {K : Set M} (hK : MeasurableSet K) :
    let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
    AEMeasurable (fun y ↦ (ENat.card ↥{x ∈ K | p x = y} : ℝ≥0∞)) volume ∧
      (∫⁻ y : ℂ, (ENat.card ↥{x ∈ K | p x = y} : ℝ≥0∞)) ≤ S.area K := by
  obtain ⟨hm,_,hb⟩ := S.lintegral_projected_fiber_card_bounds P e hK 0
    (fun _ _ _ _ ↦ LinearMap.normDet_nonneg _)
  exact ⟨hm,hb⟩

/-- Each sheet of an actual orthogonal projection covering of a
preconnected measurable base costs at least that base's Euclidean
area. The source area is the Gram measure of the precise material
preimage in the specified piece. -/
public theorem covering_fiber_card_mul_volume_le_area
    (S : ProperImmersedSurfaceSlice M E) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ)
    {K : Set M} (hK : MeasurableSet K) {U : Set ℂ} (hU : MeasurableSet U)
    (hConn : IsPreconnected U)
    (hCover : IsCoveringMapOn (K.domRestrict (fun x ↦ e (P.orthogonalProjectionOnto (S.position x)))) U)
    {y₀ : ℂ} (hy₀ : y₀ ∈ U) :
    let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
    (ENat.card ↥((K.domRestrict p) ⁻¹' {y₀}) : ℝ≥0∞) * volume U ≤ S.area (K ∩ p ⁻¹' U) := by
  intro p
  let pK := K.domRestrict p
  let A := K ∩ p ⁻¹' U
  let n := ENat.card ↥(pK ⁻¹' {y₀})
  let m (y : ℂ) := (ENat.card ↥{x ∈ A | p x = y} : ℝ≥0∞)
  have hp : Continuous p :=
    e.continuous.comp (P.orthogonalProjectionOnto.continuous.comp S.proper.continuous)
  have hA : MeasurableSet A := hK.inter (hp.measurable hU)
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hConn
  have hCount (y : ℂ) (hy : y ∈ U) : m y = n := by
    let b : ↥{x ∈ A | p x = y} ≃ ↥(pK ⁻¹' {y}) :=
      { toFun := fun x ↦ ⟨⟨x.val,x.property.1.1⟩,x.property.2⟩
        invFun := fun x ↦ ⟨x.val.val,⟨x.val.property,
          show p x.val.val ∈ U from (show p x.val.val = y from x.property).symm ▸ hy⟩,x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact congrArg ENat.toENNReal ((ENat.card_congr b).trans
      ((isLocallyConstant_extended_card_fiber_of_isCoveringMapOn hCover).apply_eq_of_preconnectedSpace
        ⟨y,hy⟩ ⟨y₀,hy₀⟩))
  calc
    (n : ℝ≥0∞) * volume U = ∫⁻ _ in U, (n : ℝ≥0∞) := (setLIntegral_const _ _).symm
    _ = ∫⁻ y in U, m y := setLIntegral_congr_fun hU (fun y hy ↦ (hCount y hy).symm)
    _ ≤ ∫⁻ y, m y := setLIntegral_le_lintegral U m
    _ ≤ S.area A := (S.lintegral_projected_fiber_card_le_area P e hA).2

/-- On a round target disk, the Euclidean area in the covering bound is
exactly (pi r^2). -/
public theorem covering_fiber_card_mul_disk_area_le_area
    (S : ProperImmersedSurfaceSlice M E) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ)
    {K : Set M} (hK : MeasurableSet K) (y : ℂ) {r : ℝ} (hr : 0 < r)
    (hCover : IsCoveringMapOn (K.domRestrict (fun x ↦ e (P.orthogonalProjectionOnto (S.position x))))
      (Metric.ball y r)) :
    let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
    (ENat.card ↥((K.domRestrict p) ⁻¹' {y}) : ℝ≥0∞) * ENNReal.ofReal (Real.pi*r^2) ≤
      S.area (K ∩ p ⁻¹' Metric.ball y r) := by
  have h := S.covering_fiber_card_mul_volume_le_area P e hK measurableSet_ball
    (convex_ball y r).isPreconnected hCover (Metric.mem_ball_self hr)
  have hVol : volume (Metric.ball y r) = ENNReal.ofReal (Real.pi*r^2) := by
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow hr.le,
      ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]
  rwa [hVol] at h

/-- Finite Gram area over a positive-radius disk bounds the natural
sheet count, uniformly over the entire disk. In particular each
material fiber is finite. -/
public theorem covering_disk_fiber_finite_and_natCard_le_area_div
    (S : ProperImmersedSurfaceSlice M E) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ)
    {K : Set M} (hK : MeasurableSet K) (y : ℂ) {r : ℝ} (hr : 0 < r)
    (hCover : IsCoveringMapOn (K.domRestrict (fun x ↦ e (P.orthogonalProjectionOnto (S.position x))))
      (Metric.ball y r))
    (hAreaFinite : S.area (K ∩
      (fun x ↦ e (P.orthogonalProjectionOnto (S.position x))) ⁻¹' Metric.ball y r) ≠ ⊤) :
    let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
    ∀ z ∈ Metric.ball y r, Finite ↥((K.domRestrict p) ⁻¹' {z}) ∧
      (Nat.card ↥((K.domRestrict p) ⁻¹' {z}) : ℝ) ≤
        S.area.real (K ∩ p ⁻¹' Metric.ball y r) / (Real.pi*r^2) := by
  intro p z hz
  let A := K ∩ p ⁻¹' Metric.ball y r
  let F := ↥((K.domRestrict p) ⁻¹' {z})
  let : PreconnectedSpace (Metric.ball y r) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball y r).isPreconnected
  have hCard : ENat.card F = ENat.card ↥((K.domRestrict p) ⁻¹' {y}) :=
    (isLocallyConstant_extended_card_fiber_of_isCoveringMapOn hCover).apply_eq_of_preconnectedSpace
      ⟨z,hz⟩ ⟨y,Metric.mem_ball_self hr⟩
  have hR : 0 < Real.pi*r^2 := mul_pos Real.pi_pos (sq_pos_of_pos hr)
  have h := S.covering_fiber_card_mul_disk_area_le_area P e hK y hr hCover
  change (ENat.card ↥((K.domRestrict p) ⁻¹' {y}) : ℝ≥0∞) * ENNReal.ofReal (Real.pi*r^2) ≤ S.area A at h
  rw [← hCard] at h
  have hFinite : Finite F := by
    apply ENat.card_lt_top.mp
    apply ENat.toENNReal_lt_top.mp
    apply lt_top_iff_ne_top.mpr
    intro hTop
    rw [hTop,ENNReal.top_mul (ENNReal.ofReal_pos.mpr hR).ne'] at h
    exact hAreaFinite (top_le_iff.mp h)
  let : Finite F := hFinite
  let : Fintype F := Fintype.ofFinite F
  refine ⟨hFinite,(le_div_iff₀ hR).mpr ?_⟩
  change (Nat.card F : ℝ) * (Real.pi*r^2) ≤ (S.area A).toReal
  have hReal := ENNReal.toReal_mono hAreaFinite h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe, ENNReal.toReal_natCast, Nat.card_eq_fintype_card] using hReal

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995

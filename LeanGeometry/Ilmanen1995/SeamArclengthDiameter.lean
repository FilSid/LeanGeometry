module

public import LeanGeometry.Ilmanen1995.CurvatureControlledLevelLength
public import LeanGeometry.Ilmanen1995.MaterialProjectionCounting
import LeanGeometry.Ilmanen1995.SliceLength
import Mathlib.Topology.Order.IntermediateValue

/-! # Diameter of a connected seam from its induced arclength -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

/-- The one-dimensional area inequality for the image of an arbitrary
measurable piece of a possibly noninjective real chart. -/
public theorem volume_real_image_le_lintegral_abs_deriv
    (f : ℝ → ℝ) {U S : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hS : MeasurableSet S) (hSU : S ⊆ U) :
    volume (f '' S) ≤ ∫⁻ x in S, ENNReal.ofReal |deriv f x| := by
  let m (y : ℝ) : ℝ≥0∞ := (ENat.card ↥{x ∈ S | f x = y} : ℝ≥0∞)
  obtain ⟨hMeas, hArea⟩ := lintegral_abs_det_eq_lintegral_extended_fiber_card volume f hU hf hS hSU
  have hfiber (y : ℝ) : Nonempty ↥{x ∈ S | f x = y} ↔ y ∈ f '' S := by
    constructor
    · rintro ⟨⟨x,hx,rfl⟩⟩
      exact mem_image_of_mem _ hx
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx,rfl⟩⟩
  have hImage : f '' S = m ⁻¹' ({0}ᶜ : Set ℝ≥0∞) := by
    ext y
    change y ∈ f '' S ↔ m y ≠ 0
    rw [← hfiber, show m y = (ENat.card ↥{x ∈ S | f x = y} : ℝ≥0∞) from rfl,
      ne_eq, ENat.toENNReal_eq_zero, ← ENat.card_ne_zero_iff_nonempty]
  have hNullMeas : NullMeasurableSet (f '' S) volume := by
    rw [hImage]
    exact hMeas.nullMeasurableSet_preimage (measurableSet_singleton (0 : ℝ≥0∞)).compl
  calc
    _ = ∫⁻ y, (f '' S).indicator 1 y := (lintegral_indicator_one₀ hNullMeas).symm
    _ ≤ ∫⁻ y, m y := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ f '' S
      · rw [indicator_of_mem hy, Pi.one_apply]
        have hc : (1 : ℕ∞) ≤ ENat.card ↥{x ∈ S | f x = y} :=
          (ENat.one_le_card_iff_nonempty _).2 ((hfiber y).2 hy)
        simpa only [m, ENat.toENNReal_one] using ENat.toENNReal_mono hc
      · rw [indicator_of_notMem hy]
        exact zero_le
    _ = ∫⁻ x in S, ENNReal.ofReal |(fderiv ℝ f x).det| := by
      simpa only [Pi.one_apply, mul_one] using (hArea 1 measurable_const).symm
    _ = _ := by
      apply setLIntegral_congr_fun hS
      intro x hx
      change ENNReal.ofReal |(fderiv ℝ f x).toLinearMap.det| = _
      rw [LinearMap.det_ring]
      rfl

section Local

variable {M E : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [TopologicalSpace M] in
/-- On a covered material region, the Lebesgue outer measure of its
image under a scalar linear contraction is bounded by real chart speed
integrated against the actual material arclength measure. A measurable
disjoint refinement ensures that overlapping coordinate charts are not
counted twice. -/
public theorem volume_projected_image_le_of_local_arclength
    (F : M → E) (q : E →L[ℝ] ℝ) (hq : ‖q‖ ≤ 1) (μ : Measure M)
    (U : ℕ → Set M) (hU : ∀ i, MeasurableSet (U i))
    (W : ℕ → Set ℝ) (hW : ∀ i, IsOpen (W i))
    (p : ℕ → ℝ → M) (hp : ∀ i, Measurable (p i))
    (hF : ∀ i, ContDiffOn ℝ 1 (F ∘ p i) (W i))
    (hμ : ∀ i, μ.restrict (U i) = ((volume.restrict (W i)).withDensity
      (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ p i) s‖)).map (p i))
    {K : Set M} (hK : MeasurableSet K) (hCover : K ⊆ ⋃ i, U i)
    (hImg : ∀ i, K ∩ U i ⊆ p i '' W i) :
    volume ((q ∘ F) '' K) ≤ μ K := by
  let P := disjointed U
  let A (i : ℕ) := K ∩ P i
  let B (i : ℕ) := (p i) ⁻¹' (A i) ∩ W i
  let g (i : ℕ) : ℝ → ℝ := q ∘ F ∘ p i
  have hA (i : ℕ) : MeasurableSet (A i) := hK.inter (MeasurableSet.disjointed hU i)
  have hSub (i : ℕ) : A i ⊆ U i := inter_subset_right.trans (disjointed_subset U i)
  have hAll : (⋃ i, A i) = K := by
    dsimp only [A,P]
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.mpr hCover]
  have hDisj : Pairwise (Disjoint on A) :=
    pairwise_disjoint_mono (disjoint_disjointed U) (fun _ ↦ inter_subset_right)
  have hPiece (i : ℕ) : volume ((q ∘ F) '' A i) ≤ μ (A i) := by
    have hB : MeasurableSet (B i) := ((hp i) (hA i)).inter (hW i).measurableSet
    have hg : ContDiffOn ℝ 1 (g i) (W i) :=
      q.contDiff.contDiffOn.comp (hF i) (fun _ _ ↦ mem_univ _)
    have hi : (q ∘ F) '' A i ⊆ g i '' B i := by
      rintro y ⟨x,hx,rfl⟩
      obtain ⟨t,ht,rfl⟩ := hImg i ⟨hx.1,hSub i hx⟩
      exact ⟨t,⟨hx,ht⟩,rfl⟩
    have hMass := congrArg (fun ν : Measure M ↦ ν (A i)) (hμ i)
    rw [Measure.restrict_apply (hA i), inter_eq_left.mpr (hSub i),
      Measure.map_apply (hp i) (hA i), withDensity_apply _ ((hp i) (hA i)),
      Measure.restrict_restrict ((hp i) (hA i))] at hMass
    calc
      _ ≤ volume (g i '' B i) := measure_mono hi
      _ ≤ ∫⁻ t in B i, ENNReal.ofReal |deriv (g i) t| :=
        volume_real_image_le_lintegral_abs_deriv (g i) (hW i) hg hB inter_subset_right
      _ ≤ ∫⁻ t in B i, ENNReal.ofReal ‖deriv (F ∘ p i) t‖ := by
        apply setLIntegral_mono' hB
        intro t ht
        have hd := ((hF i).differentiableOn one_ne_zero).differentiableAt ((hW i).mem_nhds ht.2)
        have hEq : deriv (g i) t = q (deriv (F ∘ p i) t) :=
          (q.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
        rw [hEq]
        exact ENNReal.ofReal_le_ofReal ((q.le_opNorm _).trans
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq (norm_nonneg _)))
      _ = _ := hMass.symm
  calc
    _ = volume (⋃ i, (q ∘ F) '' A i) := by rw [← image_iUnion, hAll]
    _ ≤ ∑' i, volume ((q ∘ F) '' A i) := measure_iUnion_le _
    _ ≤ ∑' i, μ (A i) := tsum_le_tsum hPiece
    _ = _ := by rw [← measure_iUnion hDisj hA,hAll]

/-- The ambient diameter of a connected material set is at most its
induced arclength, computed from any countable speed-chart cover. -/
public theorem ofReal_diam_image_le_of_local_arclength
    (F : M → E) (hCont : Continuous F) (μ : Measure M)
    (U : ℕ → Set M) (hU : ∀ i, MeasurableSet (U i))
    (W : ℕ → Set ℝ) (hW : ∀ i, IsOpen (W i))
    (p : ℕ → ℝ → M) (hp : ∀ i, Measurable (p i))
    (hF : ∀ i, ContDiffOn ℝ 1 (F ∘ p i) (W i))
    (hμ : ∀ i, μ.restrict (U i) = ((volume.restrict (W i)).withDensity
      (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ p i) s‖)).map (p i))
    {K : Set M} (hK : MeasurableSet K) (hConn : IsPreconnected K)
    (hCover : K ⊆ ⋃ i, U i) (hImg : ∀ i, K ∩ U i ⊆ p i '' W i) :
    ENNReal.ofReal (Metric.diam (F '' K)) ≤ μ K := by
  have hPair (a b : M) (ha : a ∈ K) (hb : b ∈ K) :
      ENNReal.ofReal (dist (F a) (F b)) ≤ μ K := by
    by_cases hEq : F a = F b
    · simp [hEq]
    let d := F b-F a
    have hdn : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hEq))
    let v := ‖d‖⁻¹ • d
    let q : E →L[ℝ] ℝ := innerSL ℝ v
    have hq : ‖q‖ ≤ 1 := by
      rw [show q = innerSL ℝ v from rfl, innerSL_apply_norm]
      simp only [v,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hdn.le),
        inv_mul_cancel₀ hdn.ne',le_refl]
    have hDist : q (F b)-q (F a) = dist (F a) (F b) := by
      rw [← map_sub, dist_comm, dist_eq_norm]
      change ⟪v,d⟫_ℝ = ‖d‖
      rw [show v = ‖d‖⁻¹ • d from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two,
        ← mul_assoc,inv_mul_cancel₀ hdn.ne',one_mul]
    have hqConn : IsPreconnected ((q ∘ F) '' K) := hConn.image _
      (q.continuous.comp hCont).continuousOn
    have hInt : Icc (q (F a)) (q (F b)) ⊆ (q ∘ F) '' K :=
      hqConn.Icc_subset (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    calc
      _ = volume (Icc (q (F a)) (q (F b))) := by rw [Real.volume_Icc,hDist]
      _ ≤ _ := (measure_mono hInt).trans
        (volume_projected_image_le_of_local_arclength F q hq μ U hU W hW p hp hF hμ hK hCover hImg)
  by_cases hTop : μ K = ⊤
  · simp [hTop]
  have hBound : Metric.diam (F '' K) ≤ (μ K).toReal := by
    apply Metric.diam_le_of_forall_dist_le ENNReal.toReal_nonneg
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    simpa only [ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono hTop (hPair a b ha hb)
  exact (ENNReal.ofReal_le_ofReal hBound).trans_eq (ENNReal.ofReal_toReal hTop)

end Local

section RegularLevel

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every compact connected part of a regular material scalar level has
ambient diameter at most its actual coarea arclength. The statement
uses the local product charts carried by the level. -/
public theorem RegularMaterialScalarLevel.ofReal_diam_image_le_arclength
    {S : ProperImmersedSurfaceSlice M E} {f : M → ℝ} (L : RegularMaterialScalarLevel S f)
    {K : Set M} (hK : IsCompact K) (hConn : IsPreconnected K)
    (hLevel : K ⊆ f ⁻¹' {L.value}) :
    ENNReal.ofReal (Metric.diam (S.position '' K)) ≤ L.arclength K := by
  let r := L.value
  let U (i : ℕ) := (L.charts i).source
  let W (i : ℕ) := {t : ℝ | (r,t) ∈ (L.charts i).target}
  let p (i : ℕ) (t : ℝ) := L.inverse i (r,t)
  have hIn : Continuous (fun t : ℝ ↦ (r,t)) := continuous_const.prodMk continuous_id
  have hW (i : ℕ) : IsOpen (W i) := (L.charts i).open_target.preimage hIn
  have hF (i : ℕ) : ContDiffOn ℝ 1 (S.position ∘ p i) (W i) :=
    (L.position_smooth i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun t ht ↦ ht)
  have hμ (i : ℕ) : L.arclength.restrict (U i) = ((volume.restrict (W i)).withDensity
      (fun s ↦ ENNReal.ofReal ‖deriv (S.position ∘ p i) s‖)).map (p i) := by
    rw [show L.arclength.restrict (U i) = _ from L.arclength_chart i]
    congr 1
    change volume.withDensity ((W i).indicator (fun t ↦
      ENNReal.ofReal ‖fderiv ℝ (S.position ∘ L.inverse i) (r,t) (0,1)‖)) = _
    rw [withDensity_indicator (hW i).measurableSet]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (hW i).measurableSet] with t ht
    have hDiff := ((L.position_smooth i).differentiableOn one_ne_zero).differentiableAt
      ((L.charts i).open_target.mem_nhds ht)
    rw [show deriv (S.position ∘ p i) t =
      fderiv ℝ (S.position ∘ L.inverse i) (r,t) (0,1) from deriv_prod_fixed_fst _ hDiff]
  refine ofReal_diam_image_le_of_local_arclength S.position S.proper.continuous L.arclength
    U (fun i ↦ (L.charts i).open_source.measurableSet) W hW p
    (fun i ↦ (L.product_charts i).1.comp hIn.measurable) hF hμ hK.measurableSet hConn
    (hLevel.trans L.full_regular_level) ?_
  intro i x hx
  let z := L.charts i x
  have hz : z ∈ (L.charts i).target := (L.charts i).map_source hx.2
  have hFirst : z.1 = r := ((L.product_charts i).2.2 hx.2).trans (hLevel hx.1)
  have hPair : (r, z.2) = z := Prod.ext hFirst.symm rfl
  refine ⟨z.2,show (r,z.2) ∈ (L.charts i).target from hPair.symm ▸ hz,?_⟩
  dsimp only [p]
  rw [hPair, (L.product_charts i).2.1 hz, (L.charts i).left_inv hx.2]

end RegularLevel
end LeanGeometry.Ilmanen1995

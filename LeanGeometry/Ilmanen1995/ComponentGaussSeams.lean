module

public import LeanGeometry.Ilmanen1995.AtlasGenusKappaDiskGraphs
import all LeanGeometry.Ilmanen1995.CurvatureControlledLevelLength
import LeanGeometry.Ilmanen1995.NormalizedGaussianOscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small clipped Gauss seams on one material component

The transition region can have vanishing area in a fixed window even if the
curvature energy has an atom. Use coarea with an indicator of the high-tilt
part of the chosen material component. Clipping by a transverse sphere and
retaining the connected pieces in that component preserves the length bound.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integral_sqrt_le_of_subset_ball
    (S : ProperImmersedSurfaceSlice M E) {y : E} {r : ℝ}
    {B : Set M} (hi : B ⊆ S.position ⁻¹' Metric.ball y r) :
    (∫ m in B, Real.sqrt (S.secondFundamentalSq m) ∂S.area) ≤
      Real.sqrt (S.area.real B * S.curvatureEnergyMeasure.real (Metric.ball y r)) := by
  let ν := S.area.restrict B
  let := S.area_compact_finite
  have hfinite : S.area B < ⊤ :=
    (measure_mono (hi.trans (preimage_mono Metric.ball_subset_closedBall))).trans_lt
      ((S.proper.isCompact_preimage (isCompact_closedBall y r)).measure_lt_top)
  let : IsFiniteMeasure ν := ⟨by simpa [ν, Measure.restrict_apply_univ] using hfinite⟩
  let Z (m : M) := Real.sqrt (S.secondFundamentalSq m)
  have hZ : Continuous Z := Real.continuous_sqrt.comp S.continuous_secondFundamentalSq
  have hNorm (m : M) : ‖Z m‖ = Z m := Real.norm_of_nonneg (Real.sqrt_nonneg _)
  have hSq (m : M) : Z m ^ 2 = S.secondFundamentalSq m :=
    Real.sq_sqrt (S.secondFundamentalSq_nonneg m)
  have hJ := S.integrableOn_secondFundamentalSq_of_subset_isCompact
    (B := Metric.ball y r) Metric.ball_subset_closedBall (isCompact_closedBall y r)
  have hI : Integrable (fun m ↦ ‖Z m‖ ^ 2) ν := by
    simp only [hNorm, hSq]
    exact hJ.mono_set hi
  have h := integral_norm_le_sqrt_mass_sq hZ.aestronglyMeasurable hI
  simp only [hSq, hNorm, ν, measureReal_def, Measure.restrict_apply_univ] at h
  rw [S.curvatureEnergyMeasure_real_ball]
  exact h.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hJ (ae_of_all _ S.secondFundamentalSq_nonneg) (ae_of_all _ fun _ hx ↦ hi hx))
    measureReal_nonneg))

variable [SecondCountableTopology M] [Nonempty M]

private theorem exists_regular_level_on_subset
    (S : ProperImmersedSurfaceSlice M E) (f : M → ℝ) (hf : Measurable f)
    (hfC : ∀ i, ContDiffOn ℝ 2 (f ∘ S.inverse i) (S.charts i).target)
    {K : ℝ} (hK : 0 ≤ K)
    (hGrad : ∀ i z, z ∈ (S.charts i).target →
      ‖Huisken1990.chartGradient (S.position ∘ S.inverse i) frame (f ∘ S.inverse i) z‖ ≤
        K * Real.sqrt (S.secondFundamentalSq (S.inverse i z)))
    {y : E} {r a b : ℝ} (hab : a < b)
    {B : Set M} (hB : MeasurableSet B) (hi : B ⊆ S.position ⁻¹' Metric.ball y r) :
    ∃ L : RegularMaterialScalarLevel S f, L.value ∈ Ioo a b ∧
      L.arclength B ≤ ENNReal.ofReal
        (2 * K * Real.sqrt (S.area.real B *
          S.curvatureEnergyMeasure.real (Metric.ball y r)) / (b - a)) := by
  let C := {x : M | ∃ i, x ∈ (S.charts i).source ∧
    fderiv ℝ (f ∘ S.inverse i) (S.charts i x) ≠ 0}
  obtain ⟨G, e, q, levelMeasure, _, hG, hCover, hCharts, hSmooth, hTransitions, hRank,
    hArc, hSupport, hAe, hCoarea⟩ :=
    S.exists_scalar_coarea f hf hfC
  have hGrad' (x : M) : ‖G x‖ ≤ K * Real.sqrt (S.secondFundamentalSq x) := by
    obtain ⟨i, hi⟩ := S.cover x
    have hz := (S.charts i).map_source hi
    have hx : S.inverse i (S.charts i x) = x :=
      (S.inverse_eq i hz).trans ((S.charts i).left_inv hi)
    have hm := hGrad i (S.charts i x) hz
    rwa [← hG i (S.charts i x) hz, hx] at hm
  let w : M → ℝ≥0∞ := B.indicator fun _ ↦ 1
  obtain ⟨hMeas, hInt⟩ := hCoarea w (measurable_const.indicator hB)
  change (∫⁻ x, w x * ENNReal.ofReal ‖G x‖ ∂S.area) =
    ∫⁻ u : ℝ, ∫⁻ x, w x ∂levelMeasure u at hInt
  have hL (u : ℝ) : (∫⁻ x, w x ∂levelMeasure u) = levelMeasure u B := by
    rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, one_mul]
  simp_rw [hL] at hMeas hInt
  let Z (x : M) := Real.sqrt (S.secondFundamentalSq x)
  have hZ : Continuous Z := Real.continuous_sqrt.comp S.continuous_secondFundamentalSq
  let := S.area_compact_finite
  have hZI : IntegrableOn Z B S.area :=
    (hZ.continuousOn.integrableOn_compact'
      (S.proper.isCompact_preimage (isCompact_closedBall y r))
      (S.proper.continuous.measurable measurableSet_closedBall)).mono_set
        (hi.trans (preimage_mono Metric.ball_subset_closedBall))
  let Q := Real.sqrt (S.area.real B * S.curvatureEnergyMeasure.real (Metric.ball y r))
  have hBound : (∫⁻ u, levelMeasure u B) ≤ ENNReal.ofReal (K * Q) := by
    rw [← hInt]
    calc
      _ ≤ ∫⁻ x, w x * ENNReal.ofReal (K * Z x) ∂S.area :=
        lintegral_mono fun x ↦ mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hGrad' x)) bot_le
      _ = ∫⁻ x in B, ENNReal.ofReal (K * Z x) ∂S.area := by
        have hInd : (fun x ↦ w x * ENNReal.ofReal (K * Z x)) =
            B.indicator (fun x ↦ ENNReal.ofReal (K * Z x)) := by
          funext x
          by_cases hx : x ∈ B <;> simp [w, hx]
        rw [hInd, lintegral_indicator hB]
      _ = ENNReal.ofReal (K * ∫ x in B, Z x ∂S.area) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hZI.const_mul K)
          (.of_forall fun x ↦ mul_nonneg hK (Real.sqrt_nonneg _)), integral_const_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (integral_sqrt_le_of_subset_ball S hi) hK)
  have hP : ∀ᵐ u ∂volume.restrict (Ioo a b), f ⁻¹' {u} ⊆ C :=
    ae_restrict_of_ae hAe
  obtain ⟨u, hu, hReg, hlu⟩ :=
    exists_regular_value_of_length_bound hab (mul_nonneg hK (Real.sqrt_nonneg _)) hMeas hBound hP
  have hLevel : (levelMeasure u).restrict (f ⁻¹' {u}) = levelMeasure u := by
    have hone : C ∩ f ⁻¹' {u} = f ⁻¹' {u} := inter_eq_right.mpr hReg
    exact hone ▸ hSupport u
  refine ⟨⟨u, e, q, levelMeasure u, hCover, hCharts, hSmooth, hTransitions, hRank, fun i ↦ hArc i u, ?_, hLevel⟩, hu, ?_⟩
  · rwa [hCover]
  · simpa only [mul_assoc] using hlu

private theorem exists_gauss_level_on_high_tilt
    (S : ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    {e : Fin 2 → E} (he : Orthonormal ℝ e) {a b : ℝ} (hab : a < b) {comp : Set M} (hc : MeasurableSet comp)
    (y : E) (r : ℝ) :
    ∃ L : RegularMaterialScalarLevel S (S.gaussTilt e (1 / 256)),
      L.value ∈ Ioo a b ∧
      L.arclength (comp ∩ S.position ⁻¹' Metric.ball y r) ≤ ENNReal.ofReal
        (32 / (b - a) * Real.sqrt
          (S.area.real (comp ∩ S.position ⁻¹' Metric.ball y r ∩
            {z | a ≤ S.gaussTilt e (1 / 256) z}) *
            S.curvatureEnergyMeasure.real (Metric.ball y r))) := by
  let f := S.gaussTilt e (1 / 256)
  let A := comp ∩ S.position ⁻¹' Metric.ball y r
  let B := A ∩ {z | a ≤ f z}
  have hf : Continuous f := (contDiff_gaussTiltScore e (by norm_num : (0 : ℝ) < 1 / 256)).continuous.comp
    (continuous_subtype_val.comp S.continuous_tangentPlane)
  have hB : MeasurableSet B := (hc.inter
    (S.proper.continuous.measurable measurableSet_ball)).inter (isClosed_le continuous_const hf).measurableSet
  have hi : B ⊆ S.position ⁻¹' Metric.ball y r := inter_subset_left.trans inter_subset_right
  have hex := exists_regular_level_on_subset S f hf.measurable
    (fun j ↦ S.contDiffOn_gaussTilt_comp_inverse e (by norm_num) j (hC3 j))
    (K := 16) (by norm_num) ?_ hab hB hi
  case refine_1 =>
    intro j z hz
    have hx : S.inverse j z ∈ (S.charts j).source :=
      (S.inverse_eq j hz).symm ▸ (S.charts j).map_target hz
    have hRep : S.charts j (S.inverse j z) = z := by
      rw [S.inverse_eq j hz, (S.charts j).right_inv hz]
    have hBasis : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
      funext l
      fin_cases l <;> simp
    simpa only [hBasis, hRep] using S.norm_chartGradient_gaussTilt_le e he.norm_eq_one
      (by norm_num : (0 : ℝ) < 1 / 256) hx (hC3 j)
  obtain ⟨L, hL, hlen⟩ := hex
  refine ⟨L, hL, ?_⟩
  have hA : L.arclength A ≤ L.arclength B := by
    calc
      L.arclength A = L.arclength (A ∩ f ⁻¹' {L.value}) := by
        rw [← Measure.restrict_apply' (hf.measurable (measurableSet_singleton L.value)), L.on_level]
      _ ≤ L.arclength B := by
        refine measure_mono fun z hz ↦ ⟨hz.1, ?_⟩
        exact hL.1.le.trans_eq (show f z = L.value from hz.2).symm
  refine hA.trans (hlen.trans (ENNReal.ofReal_le_ofReal ?_))
  change 2 * 16 * Real.sqrt (S.area.real B * S.curvatureEnergyMeasure.real (Metric.ball y r)) /
    (b - a) ≤ 32 / (b - a) * Real.sqrt (S.area.real B * S.curvatureEnergyMeasure.real (Metric.ball y r))
  exact le_of_eq (by ring)

variable [T2Space M]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] [Nonempty M] in
private theorem exists_clipped_components_in
    {S : ProperImmersedSurfaceSlice M E} {f : M → ℝ} (L : RegularMaterialScalarLevel S f)
    (hf : Continuous f) (comp : Set M) (hc : IsClosed comp) {U : Set E}
    (ho : IsOpen (comp ∩ S.position ⁻¹' U)) {y : E} {s : ℝ}
    (hi : Metric.closedBall y s ⊆ U) (ht : L.TransverseToSphere y s) :
    let D := comp ∩ S.position ⁻¹' Metric.closedBall y s ∩ f ⁻¹' {L.value}
    ∃ (n : ℕ) (K : Fin n → Set M),
      (∀ j, IsCompact (K j) ∧ IsConnected (K j)) ∧
      Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧ (⋃ j, K j) = D ∧
      (∑ j, ENNReal.ofReal (Metric.diam (S.position '' K j))) ≤ L.arclength D := by
  classical
  intro D
  obtain ⟨m, A, hA, hd, hu, _, _⟩ := L.exists_clipped_components_with_diameter_budget hf y s ht
  let I := {i : Fin m // (A i ∩ comp).Nonempty}
  let e := (Fintype.equivFin I).symm
  let K := fun j ↦ A (e j)
  have hK (j) : IsCompact (K j) ∧ IsConnected (K j) := hA _
  have hmem (j) {z : M} (hz : z ∈ K j) : S.position z ∈ Metric.closedBall y s ∧ f z = L.value := by
    have h : z ∈ ⋃ i, A i := mem_iUnion.mpr ⟨_, hz⟩
    rw [hu] at h
    exact h
  have hsub (j) : K j ⊆ comp := by
    obtain ⟨w, hw, hcw⟩ := (e j).property
    intro z hz
    by_contra hzc
    have hsep : K j ⊆ (comp ∩ S.position ⁻¹' U) ∪ compᶜ :=
      fun q hq ↦ or_iff_not_imp_right.mpr (fun hs ↦ ⟨not_not.mp hs, hi (hmem j hq).1⟩)
    obtain ⟨x, _, ⟨hxc, _⟩, hnx⟩ := (hK j).2.2 _ _ ho hc.isOpen_compl hsep
      ⟨w, hw, hcw, hi (hmem j hw).1⟩ ⟨z, hz, hzc⟩
    exact hnx hxc
  have hdis : Pairwise (fun i j ↦ Disjoint (K i) (K j)) :=
    fun _ _ h ↦ hd ((Subtype.val_injective.comp e.injective).ne h)
  have hcov : (⋃ j, K j) = D := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact ⟨⟨hsub j hj, (hmem j hj).1⟩, (hmem j hj).2⟩
    rintro ⟨⟨hxc, hxb⟩, hxf⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, A i by rw [hu]; exact ⟨hxb, hxf⟩)
    obtain ⟨j, hj⟩ := e.surjective ⟨i, x, hi, hxc⟩
    exact mem_iUnion.mpr ⟨j, by unfold K; rw [hj]; exact hi⟩
  refine ⟨_, K, hK, hdis, hcov, ?_⟩
  rw [← hcov, measure_iUnion hdis (fun j ↦ (hK j).1.measurableSet), tsum_fintype]
  exact Finset.sum_le_sum fun j _ ↦ L.ofReal_diam_image_le_arclength (hK j).1 (hK j).2.2
    (fun _ hz ↦ (hmem j hz).2)

/-- Along the original sequence, a fixed orthonormal frame with vanishing
high-tilt area and bounded curvature energy in a fixed window yields
arbitrarily small seams there. Both the arclength and the sum of diameters
are measured on the chosen relatively open and closed material part. -/
public theorem eventually_exists_singleFrame_clipped_gauss_cut_in_of_lt
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ k i, ContDiffOn ℝ 3 ((S k).position ∘ (S k).inverse i) ((S k).charts i).target)
    {e : Fin 2 → E} (he : Orthonormal ℝ e) {a b : ℝ} (hab : a < b)
    {comp : ℕ → Set M} {U : Set E} {y : E} {r : ℝ} (hr : 0 < r)
    (hU : Metric.closedBall y (2 * r) ⊆ U)
    (hc : ∀ᶠ k in atTop, IsClosed (comp k) ∧ IsOpen (comp k ∩ (S k).position ⁻¹' U))
    (harea : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      (S k).area (comp k ∩ (S k).position ⁻¹' Metric.ball y (2 * r) ∩
        {z | a ≤ (S k).gaussTilt e (1 / 256) z}) ≤ ENNReal.ofReal η)
    {C : ℝ} (hcurv : ∀ᶠ k in atTop, (S k).curvatureEnergyMeasure.real (Metric.ball y (2 * r)) ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ u ∈ Ioo (1 : ℝ) 2,
      ∃ L : RegularMaterialScalarLevel (S k) ((S k).gaussTilt e (1 / 256)),
        L.value ∈ Ioo a b ∧ L.TransverseToSphere y (r * u) ∧
        L.arclength (comp k ∩ (S k).position ⁻¹' Metric.ball y (r * u)) ≤ ENNReal.ofReal ε ∧
        ∃ (n : ℕ) (K : Fin n → Set M),
          (∀ j, IsCompact (K j) ∧ IsConnected (K j)) ∧
          Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧
          (⋃ j, K j) = comp k ∩ (S k).position ⁻¹' Metric.closedBall y (r * u) ∩
            (S k).gaussTilt e (1 / 256) ⁻¹' {L.value} ∧
          (∑ j, ENNReal.ofReal (Metric.diam ((S k).position '' K j))) ≤ ENNReal.ofReal ε := by
  let c := 32 / (b - a)
  have hc' : 0 < c := div_pos (by norm_num) (sub_pos.mpr hab)
  let η := (ε / c) ^ 2 / max C 1
  have hC : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hc, harea η hη, hcurv] with k hk ha hcur
  obtain ⟨L, hL, hlen⟩ := exists_gauss_level_on_high_tilt (S k) (hC3 k) he hab hk.1.measurableSet y (2 * r)
  have hl : L.arclength (comp k ∩ (S k).position ⁻¹' Metric.ball y (2 * r)) ≤ ENNReal.ofReal ε := by
    refine hlen.trans (ENNReal.ofReal_le_ofReal ?_)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
    rw [ENNReal.toReal_ofReal hη.le] at hreal
    have hp := mul_le_mul hreal (hcur.trans (le_max_left C 1)) measureReal_nonneg hη.le
    rw [show η * max C 1 = (ε / c) ^ 2 from div_mul_cancel₀ _ hC.ne'] at hp
    have hs := (Real.sqrt_le_sqrt hp).trans_eq (Real.sqrt_sq (by positivity))
    exact (mul_le_mul_of_nonneg_left hs hc'.le).trans_eq (mul_div_cancel₀ _ hc'.ne')
  have : NeBot (ae (volume.restrict (Ioo (1 : ℝ) 2))) := by
    rw [ae_neBot, ne_eq, Measure.restrict_eq_zero, Real.volume_Ioo]
    norm_num
  have ht : ∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) 2)), L.TransverseToSphere y (r * u) :=
    (ae_transverseToSphere_normalized (fun _ : Unit ↦ L) y hr).mono fun _ h ↦ h ()
  obtain ⟨u, hu, htr⟩ := ((ae_restrict_mem measurableSet_Ioo).and ht).exists
  have hi : Metric.closedBall y (r * u) ⊆ Metric.ball y (2 * r) :=
    Metric.closedBall_subset_ball (by nlinarith [mul_lt_mul_of_pos_left hu.2 hr])
  have hs : comp k ∩ (S k).position ⁻¹' Metric.closedBall y (r * u) ⊆
      comp k ∩ (S k).position ⁻¹' Metric.ball y (2 * r) :=
    fun _ hx ↦ ⟨hx.1, hi hx.2⟩
  have hf : Continuous ((S k).gaussTilt e (1 / 256)) :=
    (contDiff_gaussTiltScore e (by norm_num : (0 : ℝ) < 1 / 256)).continuous.comp
      (continuous_subtype_val.comp (S k).continuous_tangentPlane)
  obtain ⟨n, K, hK, hd, hu', hsum⟩ := exists_clipped_components_in L hf (comp k)
    hk.1 hk.2 (hi.trans (Metric.ball_subset_closedBall.trans hU)) htr
  exact ⟨u, hu, L, hL, htr, (measure_mono
    (show comp k ∩ (S k).position ⁻¹' Metric.ball y (r * u) ⊆ _ from
      fun _ hx ↦ hs ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩)).trans hl,
    n, K, hK, hd, hu', hsum.trans ((measure_mono (inter_subset_left.trans hs)).trans hl)⟩

/-- The fixed interval used for the original single-frame cut. -/
public theorem eventually_exists_singleFrame_clipped_gauss_cut_in
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ k i, ContDiffOn ℝ 3 ((S k).position ∘ (S k).inverse i) ((S k).charts i).target)
    {e : Fin 2 → E} (he : Orthonormal ℝ e)
    {comp : ℕ → Set M} {U : Set E} {y : E} {r : ℝ} (hr : 0 < r)
    (hU : Metric.closedBall y (2 * r) ⊆ U)
    (hc : ∀ᶠ k in atTop, IsClosed (comp k) ∧ IsOpen (comp k ∩ (S k).position ⁻¹' U))
    (harea : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      (S k).area (comp k ∩ (S k).position ⁻¹' Metric.ball y (2 * r) ∩
        {z | (1 / 128 : ℝ) ≤ (S k).gaussTilt e (1 / 256) z}) ≤ ENNReal.ofReal η)
    {C : ℝ} (hcurv : ∀ᶠ k in atTop, (S k).curvatureEnergyMeasure.real (Metric.ball y (2 * r)) ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ u ∈ Ioo (1 : ℝ) 2,
      ∃ L : RegularMaterialScalarLevel (S k) ((S k).gaussTilt e (1 / 256)),
        L.value ∈ Ioo (1 / 128 : ℝ) (1 / 64) ∧ L.TransverseToSphere y (r * u) ∧
        L.arclength (comp k ∩ (S k).position ⁻¹' Metric.ball y (r * u)) ≤ ENNReal.ofReal ε ∧
        ∃ (n : ℕ) (K : Fin n → Set M),
          (∀ j, IsCompact (K j) ∧ IsConnected (K j)) ∧
          Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧
          (⋃ j, K j) = comp k ∩ (S k).position ⁻¹' Metric.closedBall y (r * u) ∩
            (S k).gaussTilt e (1 / 256) ⁻¹' {L.value} ∧
          (∑ j, ENNReal.ofReal (Metric.diam ((S k).position '' K j))) ≤ ENNReal.ofReal ε :=
  eventually_exists_singleFrame_clipped_gauss_cut_in_of_lt S hC3 he
    (by norm_num : (1 / 128 : ℝ) < 1 / 64) hr hU hc harea hcurv hε

/-- A regular cut clipped on one material part, with a common disk cover of
the orthogonal projection and a corrected projection `q`. The disk indices
refer to the two copies of the same family of compact connected pieces. -/
public structure ProjectedGaussSeam (S : ProperImmersedSurfaceSlice M E) (e : Fin 2 → E)
    (comp : Set M) (y : E) (r B : ℝ) (q : E → Submodule.span ℝ (range e))
    (a : ℝ := 1 / 128) (b : ℝ := 1 / 64) where
  u : ℝ
  L : RegularMaterialScalarLevel S (S.gaussTilt e (1 / 256))
  n : ℕ
  K : Fin n → Set M
  t : Finset (Fin n ⊕ Fin n)
  p : Fin n ⊕ Fin n → Submodule.span ℝ (range e)
  d : Fin n ⊕ Fin n → ℝ
  hu : u ∈ Ioo (1 : ℝ) 2
  hL : L.value ∈ Ioo a b
  htr : L.TransverseToSphere y (r * u)
  harc : L.arclength (comp ∩ S.position ⁻¹' Metric.ball y (r * u)) ≤ ENNReal.ofReal B
  hK : ∀ j, IsCompact (K j) ∧ IsConnected (K j)
  hdis : Pairwise (fun i j ↦ Disjoint (K i) (K j))
  hunion : (⋃ j, K j) = comp ∩ S.position ⁻¹' Metric.closedBall y (r * u) ∩
    S.gaussTilt e (1 / 256) ⁻¹' {L.value}
  hdiam : (∑ j, ENNReal.ofReal (Metric.diam (S.position '' K j))) ≤ ENNReal.ofReal B
  hd : ∀ v ∈ t, 0 ≤ d v
  hpw : ∀ v ∈ t, ∀ w ∈ t, v ≠ w →
    Disjoint (Metric.closedBall (p v) (d v)) (Metric.closedBall (p w) (d w))
  hcov : ((⋃ j, ((Submodule.span ℝ (range e)).orthogonalProjectionOnto ∘ S.position) '' K j) ∪
      (⋃ j, (q ∘ S.position) '' K j)) ⊆ ⋃ v ∈ t, Metric.closedBall (p v) (d v)
  hsum : (∑ v ∈ t, d v) ≤ 3 * B

private theorem eventually_exists_projectedGaussSeam
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ k i, ContDiffOn ℝ 3 ((S k).position ∘ (S k).inverse i) ((S k).charts i).target)
    {e : Fin 2 → E} (he : Orthonormal ℝ e) {a b : ℝ} (hab : a < b)
    {comp : ℕ → Set M} {U : Set E} {y : E} {r : ℝ} (hr : 0 < r)
    (hU : Metric.closedBall y (2 * r) ⊆ U)
    (hc : ∀ᶠ k in atTop, IsClosed (comp k) ∧ IsOpen (comp k ∩ (S k).position ⁻¹' U))
    (harea : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      (S k).area (comp k ∩ (S k).position ⁻¹' Metric.ball y (2 * r) ∩
        {z | a ≤ (S k).gaussTilt e (1 / 256) z}) ≤ ENNReal.ofReal η)
    {C : ℝ} (hcurv : ∀ᶠ k in atTop, (S k).curvatureEnergyMeasure.real (Metric.ball y (2 * r)) ≤ C)
    (q : E → Submodule.span ℝ (range e))
    (hq : ∀ a ∈ Metric.ball y (2 * r), ∀ b ∈ Metric.ball y (2 * r),
      dist (q a) (q b) ≤ (33 / 32 : ℝ) * dist a b)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ D : ProjectedGaussSeam (S k) e (comp k) y r B q a b,
      D.L.arclength (comp k ∩ (S k).position ⁻¹' Metric.ball y (r * D.u)) ≤ ENNReal.ofReal ε ∧
      (∑ j, ENNReal.ofReal (Metric.diam ((S k).position '' D.K j))) ≤ ENNReal.ofReal ε ∧
      (∑ v ∈ D.t, D.d v) ≤ ε := by
  let δ := min B (ε / 3)
  have hd : 0 < δ := lt_min hB (by positivity)
  have hdB : δ ≤ B := min_le_left _ _
  have hdε : δ ≤ ε / 3 := min_le_right _ _
  filter_upwards [eventually_exists_singleFrame_clipped_gauss_cut_in_of_lt S hC3 he hab hr hU hc harea hcurv hd]
    with k hk
  obtain ⟨u, hu, L, hL, ht, ha, n, K, hK, hdis, hunion, hdiam⟩ := hk
  let π := (Submodule.span ℝ (range e)).orthogonalProjectionOnto
  have hmem (j : Fin n) {z} (hz : z ∈ K j) : (S k).position z ∈ Metric.ball y (2 * r) := by
    have h : z ∈ ⋃ i, K i := mem_iUnion.mpr ⟨j, hz⟩
    rw [hunion] at h
    exact Metric.closedBall_subset_ball (by nlinarith [mul_lt_mul_of_pos_left hu.2 hr]) h.1.2
  obtain ⟨t, p, d, hnn, hpw, hcov, hsum⟩ := exists_singleFrame_merged_ball_cover K
    (S k).position (π ∘ (S k).position) (q ∘ (S k).position)
    (fun j ↦ (hK j).1) (fun _ ↦ (S k).proper.continuous.continuousOn)
    (by norm_num : (0 : ℝ) ≤ 33 / 32) hd.le
    (fun _ a _ b _ ↦ by
      simp only [Function.comp_apply, dist_eq_norm, ← map_sub]
      exact (Submodule.span ℝ (range e)).norm_orthogonalProjectionOnto_apply_le _)
    (fun j _ ha _ hb ↦ hq _ (hmem j ha) _ (hmem j hb)) hdiam
  have hε' := ENNReal.ofReal_le_ofReal (show δ ≤ ε by linarith)
  exact ⟨⟨u, L, n, K, t, p, d, hu, hL, ht, ha.trans (ENNReal.ofReal_le_ofReal hdB), hK, hdis,
    hunion, hdiam.trans (ENNReal.ofReal_le_ofReal hdB), hnn, hpw, hcov, hsum.trans (by linarith)⟩,
    ha.trans hε', hdiam.trans hε', hsum.trans (by linarith)⟩

/-- Fix finitely many windows and a common positive scale before choosing the
seam budget. Each patch has its own orthonormal frame and corrected projection.
On one tail the sum over *all* patches is small for each of the three costs.
The local bounds are also retained for constructing the projected disk lifts. -/
public theorem eventually_exists_projectedGaussSeams_of_lt
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ k i, ContDiffOn ℝ 3 ((S k).position ∘ (S k).inverse i) ((S k).charts i).target)
    {Λ : Measure E} (hΛ : VagueMeasureTendsto (fun k ↦ (S k).curvatureEnergyMeasure) atTop Λ)
    {ι : Type*} [Fintype ι] {e : ι → Fin 2 → E} (he : ∀ i, Orthonormal ℝ (e i))
    {a b : ℝ} (hab : a < b)
    {comp : ι → ℕ → Set M} {U : ι → Set E} {y : ι → E} {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hU : ∀ i, Metric.closedBall (y i) (2 * r) ⊆ U i)
    (hc : ∀ i, ∀ᶠ k in atTop, IsClosed (comp i k) ∧ IsOpen (comp i k ∩ (S k).position ⁻¹' U i))
    (harea : ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      (S k).area (comp i k ∩ (S k).position ⁻¹' Metric.ball (y i) (2 * r) ∩
        {z | a ≤ (S k).gaussTilt (e i) (1 / 256) z}) ≤ ENNReal.ofReal η)
    (q : ∀ i, E → Submodule.span ℝ (range (e i)))
    (hq : ∀ i, ∀ a ∈ Metric.ball (y i) (2 * r), ∀ b ∈ Metric.ball (y i) (2 * r),
      dist (q i a) (q i b) ≤ (33 / 32 : ℝ) * dist a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ D : ∀ i, ProjectedGaussSeam (S k) (e i) (comp i k) (y i) r (κ * r) (q i) a b,
      (∑ i, (D i).L.arclength (comp i k ∩ (S k).position ⁻¹' Metric.ball (y i) (r * (D i).u))) ≤
        ENNReal.ofReal ε ∧
      (∑ i, ∑ j, ENNReal.ofReal (Metric.diam ((S k).position '' (D i).K j))) ≤ ENNReal.ofReal ε ∧
      (∑ i, ∑ v ∈ (D i).t, (D i).d v) ≤ ε := by
  let δ := ε / ((Fintype.card ι : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hs : (∑ _i : ι, δ) ≤ ε := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card ι : ℝ) * δ ≤ ((Fintype.card ι : ℝ) + 1) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hs' : (∑ _i : ι, ENNReal.ofReal δ) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hd.le)]
    exact ENNReal.ofReal_le_ofReal hs
  let (k : ℕ) : IsFiniteMeasureOnCompacts (S k).curvatureEnergyMeasure :=
    (S k).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  have hcurv (i : ι) : ∃ C : ℝ, ∀ᶠ k in atTop,
      (S k).curvatureEnergyMeasure.real (Metric.ball (y i) (2 * r)) ≤ C := by
    obtain ⟨C, hC⟩ := hΛ.exists_uniform_compact_mass (isCompact_closedBall (y i) (2 * r)) (y i)
    exact ⟨(C : ℝ≥0∞).toReal, Eventually.of_forall fun k ↦ ENNReal.toReal_mono
      ENNReal.coe_ne_top ((measure_mono Metric.ball_subset_closedBall).trans (hC k))⟩
  choose C hC using hcurv
  filter_upwards [Filter.eventually_all.mpr fun i ↦ eventually_exists_projectedGaussSeam
    S hC3 (he i) hab hr (hU i) (hc i) (harea i) (hC i) (q i) (hq i) (mul_pos hκ hr) hd] with k hk
  choose D hD using hk
  exact ⟨D, (Finset.sum_le_sum fun i _ ↦ (hD i).1).trans hs',
    (Finset.sum_le_sum fun i _ ↦ (hD i).2.1).trans hs',
    (Finset.sum_le_sum fun i _ ↦ (hD i).2.2).trans hs⟩

/-- The simultaneous projected cut with the original fixed interval. -/
public theorem eventually_exists_projectedGaussSeams
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ k i, ContDiffOn ℝ 3 ((S k).position ∘ (S k).inverse i) ((S k).charts i).target)
    {Λ : Measure E} (hΛ : VagueMeasureTendsto (fun k ↦ (S k).curvatureEnergyMeasure) atTop Λ)
    {ι : Type*} [Fintype ι] {e : ι → Fin 2 → E} (he : ∀ i, Orthonormal ℝ (e i))
    {comp : ι → ℕ → Set M} {U : ι → Set E} {y : ι → E} {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hU : ∀ i, Metric.closedBall (y i) (2 * r) ⊆ U i)
    (hc : ∀ i, ∀ᶠ k in atTop, IsClosed (comp i k) ∧ IsOpen (comp i k ∩ (S k).position ⁻¹' U i))
    (harea : ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      (S k).area (comp i k ∩ (S k).position ⁻¹' Metric.ball (y i) (2 * r) ∩
        {z | (1 / 128 : ℝ) ≤ (S k).gaussTilt (e i) (1 / 256) z}) ≤ ENNReal.ofReal η)
    (q : ∀ i, E → Submodule.span ℝ (range (e i)))
    (hq : ∀ i, ∀ a ∈ Metric.ball (y i) (2 * r), ∀ b ∈ Metric.ball (y i) (2 * r),
      dist (q i a) (q i b) ≤ (33 / 32 : ℝ) * dist a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ D : ∀ i, ProjectedGaussSeam (S k) (e i) (comp i k) (y i) r (κ * r) (q i),
      (∑ i, (D i).L.arclength (comp i k ∩ (S k).position ⁻¹' Metric.ball (y i) (r * (D i).u))) ≤
        ENNReal.ofReal ε ∧
      (∑ i, ∑ j, ENNReal.ofReal (Metric.diam ((S k).position '' (D i).K j))) ≤ ENNReal.ofReal ε ∧
      (∑ i, ∑ v ∈ (D i).t, (D i).d v) ≤ ε :=
  eventually_exists_projectedGaussSeams_of_lt S hC3 hΛ he
    (by norm_num : (1 / 128 : ℝ) < 1 / 64) hr hκ hU hc harea q hq hε

end LeanGeometry.Ilmanen1995

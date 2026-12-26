module

import LeanGeometry.GMT.Varifold.StationaryPlane
import LeanGeometry.MeanCurvatureFlow.Brakke
import LeanGeometry.Bridges.Brakke.PaperLib
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Util.AssertNoSorry

/-! Distinguish integer multiplicity on typical slices from actual endpoint values. -/

open LeanGeometry.MeanCurvatureFlow
open LeanGeometry.Compat LeanGeometry.GMT LeanGeometry.GMT.Varifold MeasureTheory Set
open LeanGeometry.MeanCurvatureFlow.Brakke
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

-- The unknown carrier and tangent field need not be the canonical ones.
private theorem integer_of_plane_weight (P : OpenGA.Grassmannian E m)
    {U : Set E} {V : Measure (E × OpenGA.Grassmannian E m)} {c : ℝ≥0∞}
    (hi : IsIntegralOn U V) (hw : weight V = c • weight (planeVarifold P)) :
    ∃ n : ℕ, c = n := by
  let S : Set E := P.plane
  let ν := (μHE[m] : Measure E).restrict S
  have hS : MeasurableSet S := P.plane.isClosed_of_finiteDimensional.measurableSet
  have hv : weight (planeVarifold P) = ν := weight_planeVarifold P
  have : IsFiniteMeasureOnCompacts ν :=
    ⟨fun K hK ↦ hv ▸ (isStationaryOn_planeVarifold P).1.2.2 K hK (subset_univ _)⟩
  have : NeZero ν := ⟨fun h ↦ planeVarifold_ne_zero P
    ((Measure.map_eq_zero_iff measurable_fst.aemeasurable).mp (hv.trans h))⟩
  obtain ⟨M, θ, Q, hr, hθ⟩ := hi
  let g := M.indicator fun x ↦ (θ x : ℝ≥0∞)
  have hg : Measurable g := hr.measurableDensity.coe_nnreal_ennreal.indicator hr.measurableSet
  have he : ν.withDensity (fun _ ↦ c) = ν.withDensity g := by
    have h := congrArg (fun μ : Measure E ↦ μ.restrict S) hw
    rw [hr.weight_eq, ← withDensity_indicator hr.measurableSet, restrict_withDensity hS,
      hv, Measure.restrict_smul, show ν.restrict S = ν by
        rw [show ν = (μHE[m] : Measure E).restrict S from rfl, Measure.restrict_restrict hS,
          inter_self]] at h
    rw [withDensity_const]
    exact h.symm
  have hcg := (withDensity_eq_iff_of_sigmaFinite aemeasurable_const hg.aemeasurable).mp he
  obtain ⟨x, hx, hq⟩ := (hcg.and (ae_restrict_of_ae hθ)).exists
  by_cases hm : x ∈ M
  · obtain ⟨q, hq⟩ := hq hm
    exact ⟨q, by simpa [g, hm, hq] using hx⟩
  · exact ⟨0, by simpa [g, hm] using hx⟩

-- For every positive real weight the plane is stationary and rectifiable.
-- Precisely the integer weights yield integral varifolds.
private theorem weighted_plane (P : OpenGA.Grassmannian E m) (c : ℝ≥0) (hc : 0 < c) :
    let V := (c : ℝ≥0∞) • planeVarifold P
    IsStationaryOn univ V ∧ IsRectifiableOn univ V ∧
    (IsIntegralOn univ V ↔ ∃ n : ℕ, c = n) := by
  intro V
  have hs := isStationaryOn_planeVarifold P
  have hw : weight V = (c : ℝ≥0∞) • weight (planeVarifold P) :=
    Measure.map_smul _ measurable_fst.aemeasurable
  have hv : IsStationaryOn univ V := by
    refine ⟨⟨isOpen_univ, by simp, ?_⟩, ?_⟩
    · intro K hK _
      rw [hw, smul_apply]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hs.1.2.2 K hK (subset_univ _))
    · intro X hX
      rw [firstVariation, integral_smul_measure, ← firstVariation, hs.2 hX, smul_zero]
  obtain ⟨M, θ, Q, hr, hθ⟩ := isIntegralOn_planeVarifold P
  have hr' : RepresentsOn univ V M (fun x ↦ c * θ x) Q := by
    refine ⟨hv.1, hr.subset, hr.measurableSet, hr.rectifiable, hr.finiteArea,
      measurable_const.mul hr.measurableDensity, ?_, ?_, hr.measurablePlane, hr.tangent, ?_⟩
    · simpa only [NNReal.coe_mul, Pi.smul_def, smul_eq_mul] using hr.integrableDensity.smul (c : ℝ)
    · intro x
      rw [← hr.positive, mul_pos_iff_of_pos_left hc]
    · have hd : (fun x ↦ ((c * θ x : ℝ≥0) : ℝ≥0∞)) =
          (c : ℝ≥0∞) • (fun x ↦ (θ x : ℝ≥0∞)) := by
        ext x
        simp
      rw [hd, withDensity_smul' _ _ ENNReal.coe_ne_top, Measure.map_smul _
        (show Measurable (fun x ↦ (x, Q x)) from measurable_id.prodMk hr.measurablePlane).aemeasurable,
        ← hr.graph]
  refine ⟨hv, ⟨M, _, Q, hr'⟩, ?_, ?_⟩
  · intro h
    obtain ⟨n, hn⟩ := integer_of_plane_weight P h hw
    exact ⟨n, ENNReal.coe_inj.mp (by simpa using hn)⟩
  · rintro ⟨n, hn⟩
    refine ⟨M, _, Q, hr', ?_⟩
    filter_upwards [hθ] with x hx hM
    obtain ⟨q, hq⟩ := hx hM
    exact ⟨n * q, by simp [hn, hq]⟩

private theorem stationary_integer_plane (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1)
    (P : OpenGA.Grassmannian E m) (q : ℕ) (hq : 0 < q) {I : Set ℝ} (hI : OrdConnected I) :
    Brakke.IsIntegralBrakkeFlowOn m univ I (fun _ ↦ (q : ℝ≥0∞) • weight (planeVarifold P)) := by
  obtain ⟨hs, _, hh⟩ := weighted_plane P q (by exact_mod_cast hq)
  have hf := stationary_flow hm hd hI (hh.mpr ⟨q, rfl⟩) hs
  have hw : weight (((q : ℝ≥0) : ℝ≥0∞) • planeVarifold P) =
      ((q : ℝ≥0) : ℝ≥0∞) • weight (planeVarifold P) :=
    Measure.map_smul _ measurable_fst.aemeasurable
  rw [hw] at hf
  simpa only [ENNReal.coe_natCast] using hf

-- A constant positive weight is admissible throughout a time interval of
-- positive length exactly when it is integral. Even changing the lift cannot help.
private theorem plane_flow_iff (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1)
    (P : OpenGA.Grassmannian E m) (c : ℝ≥0) (hc : 0 < c) {a b : ℝ} (hab : a < b) :
    Brakke.IsIntegralBrakkeFlowOn m univ (Icc a b)
      (fun _ ↦ (c : ℝ≥0∞) • weight (planeVarifold P)) ↔ ∃ n : ℕ, c = n := by
  constructor
  · rintro ⟨V, H, h⟩
    have : NeZero (volume.restrict (Icc a b)) :=
      ⟨mt Measure.restrict_eq_zero.mp (by rw [Real.volume_Icc]; exact
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')⟩
    obtain ⟨t, hi, hw, _⟩ := h.slices.exists
    obtain ⟨n, hn⟩ := integer_of_plane_weight P hi hw.symm
    exact ⟨n, ENNReal.coe_inj.mp (by simpa using hn)⟩
  · rintro ⟨n, rfl⟩
    simpa only [ENNReal.coe_natCast] using
      stationary_integer_plane hm hd P n (by exact_mod_cast hc) ordConnected_Icc

-- Every positive integer multiplicity on a linear hyperplane may disappear.
private theorem disappearing_integer_plane (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1)
    (P : OpenGA.Grassmannian E m) (q : ℕ) (hq : 0 < q) {I : Set ℝ} (hI : OrdConnected I) (τ : ℝ) :
    MeasureTheory.IsIntegralBrakkeFlowOn m I
      ((Iio τ).indicator fun _ ↦ (q : ℝ≥0∞) • weight (planeVarifold P)) :=
  toPaperLib_brakke ((stationary_integer_plane hm hd P q hq hI).drop τ)

-- On a right half-line the initial mass may be lost immediately.
private theorem initial_only (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1)
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν] (a : ℝ) :
    Brakke.IsIntegralBrakkeFlowOn m univ (Ici a)
      (({a} : Set ℝ).indicator fun _ ↦ ν) := by
  let μ := ({a} : Set ℝ).indicator fun _ ↦ ν
  have hz : ∀ᵐ t ∂(volume : Measure ℝ), μ t = 0 :=
    (volume.ae_ne a).mono fun _ ht ↦ indicator_of_notMem ht _
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, hm, hd, isOpen_univ, ordConnected_Ici, by simp,
    ?_, measurable_const, ?_, ?_, ?_, ?_⟩
  · intro f _
    apply aestronglyMeasurable_zero.congr
    filter_upwards [ae_restrict_of_ae hz] with t ht
    change 0 = ∫ x, f x ∂μ t
    rw [ht, integral_zero_measure]
  · filter_upwards [ae_restrict_of_ae hz] with t ht
    exact ⟨empty_slice_integral hd isOpen_univ, ht.trans (by simp [weight]),
      hasOrthogonalMeanCurvatureOn_zero_iff.mpr (isStationaryOn_zero isOpen_univ)⟩
  · intro s t _ K hK _
    refine ⟨ν K, hK.measure_lt_top, fun r _ ↦ ?_⟩
    by_cases h : r = a <;> simp [h]
  · simp
  intro s t hst hi φ hp
  obtain ⟨K, hK, _, hKφ⟩ := hp.2
  have hf (u : ℝ) (hu : u ∈ Icc s t) : Integrable (fun x ↦ φ (x, u)) (μ u) := by
    have : IsFiniteMeasureOnCompacts (μ u) := by
      by_cases h : u = a <;> simp [μ, h] <;> infer_instance
    apply (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp
    · apply ContinuousOn.integrableOn_compact hK
      intro x _
      exact ((hp.1 (x, u) ⟨mem_univ x, hu⟩).1.continuousAt.comp
        (f := fun y : E ↦ (y, u)) (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
    · intro x hx
      by_contra h
      exact hx (hKφ u hu x (mem_univ _) h)
  have hz' : ∀ᵐ r ∂volume.restrict (Icc s t), μ r = 0 := ae_restrict_of_ae hz
  have he : (fun r ↦ ∫ x, integrand (fun _ ↦ 0) φ r x ∂μ r) =ᵐ[volume.restrict (Icc s t)]
      (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hz'] with r hr
    simp [hr]
  refine ⟨hf s (left_mem_Icc.mpr hst), hf t (right_mem_Icc.mpr hst), ?_,
    (integrable_congr he).mpr (integrable_zero _ _ _), ?_⟩
  · filter_upwards [hz'] with r hr
    rw [show ({a} : Set ℝ).indicator (fun _ ↦ ν) r = 0 from hr]
    exact integrable_zero_measure
  rw [integral_congr_ae he, integral_zero]
  rcases hst.eq_or_lt with rfl | h
  · simp
  have hta : a < t := lt_of_le_of_lt (hi (left_mem_Icc.mpr hst)) h
  rw [indicator_of_notMem (show t ∉ ({a} : Set ℝ) from hta.ne') _, integral_zero_measure,
    sub_nonpos]
  exact integral_nonneg fun x ↦ (hp.1 (x, s) ⟨mem_univ x, left_mem_Icc.mpr h.le⟩).2

-- The same stationary rectifiable half-weight can occur at the initial time,
-- even though persisting throughout the interval would violate integrality.
private theorem half_weight_initial_only (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1)
    (P : OpenGA.Grassmannian E m) {a b : ℝ} (hab : a < b) :
    let c := ((1 / 2 : ℝ≥0) : ℝ≥0∞)
    let V := c • planeVarifold P
    let ν := c • weight (planeVarifold P)
    let μ := ({a} : Set ℝ).indicator fun _ ↦ ν
    IsStationaryOn univ V ∧ IsRectifiableOn univ V ∧ ¬ IsIntegralOn univ V ∧
      ¬ Brakke.IsIntegralBrakkeFlowOn m univ (Icc a b) (fun _ ↦ ν) ∧
      μ a = ν ∧ Brakke.IsIntegralBrakkeFlowOn m univ (Icc a b) μ ∧
      MeasureTheory.IsIntegralBrakkeFlowOn m (Icc a b) μ := by
  intro c V ν μ
  have hpos : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hn : ¬ ∃ n : ℕ, (1 / 2 : ℝ≥0) = n := by
    rintro ⟨n, he⟩
    have hn : n < 1 := by exact_mod_cast (show (n : ℝ≥0) < 1 by rw [← he]; norm_num)
    simp [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)] at he
  obtain ⟨hs, hr, hi⟩ := weighted_plane P _ hpos
  have hw : weight V = ν := Measure.map_smul _ measurable_fst.aemeasurable
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ hw ▸ hs.1.2.2 K hK (subset_univ _)⟩
  have hf := (initial_only hm hd ν a).mono (J := Icc a b) ordConnected_Icc Icc_subset_Ici_self
  exact ⟨hs, hr, mt hi.mp hn, mt (plane_flow_iff hm hd P _ hpos hab).mp hn,
    by simp [μ], hf, toPaperLib_brakke hf⟩

assert_no_sorry disappearing_integer_plane
assert_no_sorry half_weight_initial_only

assert_no_sorry LeanGeometry.GMT.Varifold.IsIntegralOn
assert_no_sorry LeanGeometry.GMT.Varifold.IsRectifiableOn
assert_no_sorry LeanGeometry.GMT.Varifold.RepresentsOn

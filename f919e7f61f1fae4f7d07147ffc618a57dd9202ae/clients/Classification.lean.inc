
-- Append to the registered test. In this family alone the one-way comparison
-- can be complemented by reconstructing the weight from a PaperLib slice.
private theorem integer_of_projection_weight (P : OpenGA.Grassmannian E m)
    {V : Measure (E × (E →L[ℝ] E))} {c : ℝ≥0∞}
    (hi : IsIntegralVarifoldOn m univ V)
    (hw : c • weight (planeVarifold P) = varifoldWeight m V) :
    ∃ n : ℕ, c = n := by
  let S : Set E := P.plane
  let ν := (μHE[m] : Measure E).restrict S
  have hS : MeasurableSet S := P.plane.isClosed_of_finiteDimensional.measurableSet
  have hv : weight (planeVarifold P) = ν := weight_planeVarifold P
  have : IsFiniteMeasureOnCompacts ν :=
    ⟨fun K hK ↦ hv ▸ (isStationaryOn_planeVarifold P).1.2.2 K hK (subset_univ _)⟩
  have : NeZero ν := ⟨fun h ↦ planeVarifold_ne_zero P
    ((Measure.map_eq_zero_iff measurable_fst.aemeasurable).mp (hv.trans h))⟩
  obtain ⟨h, M, θ, Q, _, hM, _, hθ, _, hp, hn, hQ, _, heq⟩ := hi
  rw [h.varifoldWeight_eq_map_fst, heq,
    Measure.map_map measurable_fst (show Measurable (fun x ↦ (x, Q x)) from
      measurable_id.prodMk hQ), show (Prod.fst ∘ fun x ↦ (x, Q x)) = id from rfl,
    Measure.map_id, hv, ← withDensity_indicator hM] at hw
  have he := congrArg (fun μ : Measure E ↦ μ.restrict S) hw
  rw [Measure.restrict_smul, show ν.restrict S = ν by
    rw [show ν = (μHE[m] : Measure E).restrict S from rfl, Measure.restrict_restrict hS,
      inter_self], ← withDensity_const, restrict_withDensity hS] at he
  have hg := (hθ.coe_nnreal_ennreal.indicator hM).aemeasurable (μ := ν)
  have hcg := (withDensity_eq_iff_of_sigmaFinite aemeasurable_const hg).mp he
  obtain ⟨x, hx, hq⟩ := (hcg.and (ae_restrict_of_ae hn)).exists
  by_cases hm : x ∈ M
  · obtain ⟨q, hq⟩ := hq hm
    exact ⟨q, by simpa [hm, hq] using hx⟩
  · exact ⟨0, by simpa [hm] using hx⟩

private theorem classify_constant_plane (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1)
    (P : OpenGA.Grassmannian E m) (c : ℝ≥0∞) {I : Set ℝ}
    (hI : OrdConnected I) (hne : volume I ≠ 0) :
    let μ := fun _ : ℝ ↦ c • weight (planeVarifold P)
    (Brakke.IsIntegralBrakkeFlowOn m univ I μ ↔ ∃ n : ℕ, c = n) ∧
    (MeasureTheory.IsIntegralBrakkeFlowOn m I μ ↔ ∃ n : ℕ, c = n) := by
  intro μ
  have fromUpstream : MeasureTheory.IsIntegralBrakkeFlowOn m I μ → ∃ n : ℕ, c = n := by
    intro h
    have : NeZero (volume.restrict I) := ⟨mt Measure.restrict_eq_zero.mp hne⟩
    obtain ⟨_, V, _, hs, _⟩ := MeasureTheory.isIntegralBrakkeFlowOn_iff.mp h
    obtain ⟨t, hv, hw, _⟩ := hs.exists
    exact integer_of_projection_weight P hv hw
  have toLocal : (∃ n : ℕ, c = n) → Brakke.IsIntegralBrakkeFlowOn m univ I μ := by
    rintro ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa [μ] using (zero_flow hm hd (isOpen_univ : IsOpen (univ : Set E)) hI)
    exact stationary_integer_plane hm hd P n hn hI
  exact ⟨⟨fun h ↦ fromUpstream (toPaperLib_brakke h), toLocal⟩,
    ⟨fromUpstream, fun h ↦ toPaperLib_brakke (toLocal h)⟩⟩

assert_no_sorry classify_constant_plane
#print axioms integer_of_projection_weight
#print axioms classify_constant_plane

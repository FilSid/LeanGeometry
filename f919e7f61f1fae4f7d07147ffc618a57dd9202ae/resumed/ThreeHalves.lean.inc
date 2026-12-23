
-- Append after BrakkeMultiplicity.lean and clients/Classification.lean.inc.
private theorem three_halves_not_nat :
    ¬ ∃ n : ℕ, ((3 / 2 : ℝ≥0) : ℝ≥0∞) = n := by
  rintro ⟨n, hn⟩
  have he : (3 / 2 : ℝ≥0) = n :=
    ENNReal.coe_inj.mp (by simpa only [ENNReal.coe_natCast] using hn)
  have hl : 1 < n := by exact_mod_cast (show 1 < (n : ℝ≥0) by rw [← he]; norm_num)
  have hr : n < 2 := by exact_mod_cast (show (n : ℝ≥0) < 2 by rw [← he]; norm_num)
  omega

private theorem no_integral_lift_three_halves (P : OpenGA.Grassmannian E m) :
    let ν := ((3 / 2 : ℝ≥0) : ℝ≥0∞) • weight (planeVarifold P)
    (¬ ∃ V : Measure (E × OpenGA.Grassmannian E m), IsIntegralOn univ V ∧ ν = weight V) ∧
    (¬ ∃ W : Measure (E × (E →L[ℝ] E)), IsIntegralVarifoldOn m univ W ∧
      ν = varifoldWeight m W) := by
  intro ν
  constructor
  · rintro ⟨V, hi, hw⟩
    exact three_halves_not_nat (integer_of_plane_weight P hi hw.symm)
  · rintro ⟨W, hi, hw⟩
    exact three_halves_not_nat (integer_of_projection_weight P hi hw)

-- One exceptional set works simultaneously for every plane, even in a nonconstant flow.
private theorem ae_ne_three_halves_plane {I : Set ℝ} {μ : ℝ → Measure E}
    (h : Brakke.IsIntegralBrakkeFlowOn m univ I μ ∨ MeasureTheory.IsIntegralBrakkeFlowOn m I μ) :
    ∀ᵐ t ∂volume.restrict I, ∀ P : OpenGA.Grassmannian E m,
      μ t ≠ ((3 / 2 : ℝ≥0) : ℝ≥0∞) • weight (planeVarifold P) := by
  obtain ⟨_, W, _, hs, _⟩ := MeasureTheory.isIntegralBrakkeFlowOn_iff.mp
    (h.elim toPaperLib_brakke id)
  filter_upwards [hs] with t ht
  intro P he
  exact (no_integral_lift_three_halves P).2 ⟨W t, ht.1, he.symm.trans ht.2.1⟩

private theorem not_constant_three_halves (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1)
    (P : OpenGA.Grassmannian E m) {I : Set ℝ} (hI : OrdConnected I) (hne : volume I ≠ 0) :
    let μ := fun _ : ℝ ↦ ((3 / 2 : ℝ≥0) : ℝ≥0∞) • weight (planeVarifold P)
    ¬ Brakke.IsIntegralBrakkeFlowOn m univ I μ ∧ ¬ MeasureTheory.IsIntegralBrakkeFlowOn m I μ := by
  intro μ
  obtain ⟨hl, hp⟩ := classify_constant_plane hm hd P ((3 / 2 : ℝ≥0) : ℝ≥0∞) hI hne
  exact ⟨mt hl.mp three_halves_not_nat, mt hp.mp three_halves_not_nat⟩

private theorem three_halves_initial_only (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1)
    (P : OpenGA.Grassmannian E m) {I : Set ℝ} (hI : OrdConnected I) {a : ℝ} (ha : IsLeast I a) :
    let c := ((3 / 2 : ℝ≥0) : ℝ≥0∞)
    let V := c • planeVarifold P
    let ν := c • weight (planeVarifold P)
    let μ := ({a} : Set ℝ).indicator fun _ ↦ ν
    IsStationaryOn univ V ∧ IsRectifiableOn univ V ∧
    μ a = ν ∧ (∀ t, a < t → μ t = 0) ∧
    Brakke.IsIntegralBrakkeFlowOn m univ I μ ∧ MeasureTheory.IsIntegralBrakkeFlowOn m I μ := by
  intro c V ν μ
  obtain ⟨hs, hr, _⟩ := weighted_plane P (3 / 2) (by norm_num)
  have hw : weight V = ν := Measure.map_smul _ measurable_fst.aemeasurable
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ hw ▸ hs.1.2.2 K hK (subset_univ _)⟩
  have hf := (initial_only hm hd ν a).mono hI (fun _ ht ↦ ha.2 ht)
  exact ⟨hs, hr, indicator_of_mem (mem_singleton a) _, fun _ ht ↦ indicator_of_notMem ht.ne' _,
    hf, toPaperLib_brakke hf⟩

assert_no_sorry three_halves_not_nat
assert_no_sorry no_integral_lift_three_halves
assert_no_sorry ae_ne_three_halves_plane
assert_no_sorry not_constant_three_halves
assert_no_sorry three_halves_initial_only
#print axioms three_halves_not_nat
#print axioms no_integral_lift_three_halves
#print axioms ae_ne_three_halves_plane
#print axioms not_constant_three_halves
#print axioms three_halves_initial_only

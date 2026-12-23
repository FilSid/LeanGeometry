
-- Independent check. Concatenate after test/LeanGeometryTests/BrakkeMultiplicity.lean.
-- An alternative lift cannot make the initial half-weight integral.
private theorem no_integral_initial_lift
    (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1)
    (P : OpenGA.Grassmannian E m) (a : ℝ) :
    ∃ μ : ℝ → Measure E,
      Brakke.IsIntegralBrakkeFlowOn m univ (Ici a) μ ∧
      μ a = ((1/2 : ℝ≥0) : ℝ≥0∞) • weight (planeVarifold P) ∧
      (∀ t, a < t → μ t = 0) ∧
      ¬ ∃ V : Measure (E × OpenGA.Grassmannian E m), IsIntegralOn univ V ∧ μ a = weight V := by
  let c := ((1/2 : ℝ≥0) : ℝ≥0∞)
  let ν := c • weight (planeVarifold P)
  have : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [show ν = c • weight (planeVarifold P) from rfl, smul_apply]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      ((isStationaryOn_planeVarifold P).1.2.2 K hK (subset_univ _))
  refine ⟨_, initial_only hm hd ν a, indicator_of_mem (mem_singleton a) (fun _ ↦ ν), ?_, ?_⟩
  · intro t ht
    simp [ht.ne']
  · rintro ⟨V, hi, hw⟩
    have he : weight V = c • weight (planeVarifold P) := by simpa [ν] using hw.symm
    obtain ⟨n, hn⟩ := integer_of_plane_weight P hi he
    have eq : (1/2 : ℝ≥0) = n := ENNReal.coe_inj.mp (by simpa [c] using hn)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst n
      norm_num at eq
    · have one : (1 : ℝ≥0) ≤ n := by exact_mod_cast hn
      rw [← eq] at one
      exact (show (1/2 : ℝ≥0) < 1 by norm_num).not_ge one

#print axioms integer_of_plane_weight
#print axioms weighted_plane
#print axioms plane_flow_iff
#print axioms initial_only
#print axioms no_integral_initial_lift

assert_no_sorry plane_flow_iff
assert_no_sorry initial_only
assert_no_sorry no_integral_initial_lift
#print axioms stationary_integer_plane
#print axioms disappearing_integer_plane
#print axioms half_weight_initial_only

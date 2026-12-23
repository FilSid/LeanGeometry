import LeanGeometry.GMT.Varifold.Integral

open MeasureTheory Set LeanGeometry.GMT LeanGeometry.GMT.Varifold
open scoped ENNReal NNReal

namespace P6Independent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {U : Set E}
  {V : Measure (E × OpenGA.Grassmannian E m)}

-- The same integral measure admits a representative whose multiplicity is one half at
-- an actual carrier point and whose plane there can be prescribed arbitrarily.
theorem exceptional_point (hm : 0 < m) (hi : IsIntegralOn U V) (hne : V ≠ 0)
    (Q : OpenGA.Grassmannian E m) :
    ∃ M η T, RepresentsOn U V M η T ∧
      (∀ᵐ y ∂μHE[m], y ∈ M → ∃ n : ℕ, η y = n) ∧
      ∃ x ∈ M, η x = 1/2 ∧ T x = Q ∧ ¬ ∃ n : ℕ, η x = n := by
  classical
  obtain ⟨M, θ, P, h, hθ⟩ := hi
  obtain ⟨x, hx⟩ : M.Nonempty := by
    by_contra hn
    have hem := Set.not_nonempty_iff_eq_empty.mp hn
    apply hne
    rw [h.graph, hem]
    simp
  let η : E → ℝ≥0 := fun y ↦ if y = x then 1/2 else θ y
  let T : E → OpenGA.Grassmannian E m := fun y ↦ if y = x then Q else P y
  have hae : ∀ᵐ y ∂μHE[m], y ≠ x := by
    rw [ae_iff]
    simpa using (Measure.euclideanHausdorffMeasure_zero_or_top hm {x}).resolve_right (by simp)
  have hnew : RepresentsOn U V M η T := by
    refine ⟨h.varifold, h.subset, h.measurableSet, h.rectifiable, h.finiteArea,
      Measurable.ite (measurableSet_singleton x) measurable_const h.measurableDensity,
      ?_, ?_, Measurable.ite (measurableSet_singleton x) measurable_const h.measurablePlane,
      ?_, ?_⟩
    · apply h.integrableDensity.congr
      filter_upwards [ae_restrict_of_ae hae] with y hy
      simp [η, hy]
    · intro y
      by_cases hy : y = x
      · subst y
        simp [η, hx]
      · simpa [η, hy] using h.positive y
    · filter_upwards [hae, h.tangent] with y hy ht
      simpa [T, hy] using ht
    · have hd : (fun y ↦ (θ y : ℝ≥0∞)) =ᵐ[μHE[m].restrict M] fun y ↦ (η y : ℝ≥0∞) := by
        filter_upwards [ae_restrict_of_ae hae] with y hy
        simp [η, hy]
      rw [h.graph, ← withDensity_congr_ae hd]
      apply Measure.map_congr
      rw [Filter.EventuallyEq, ae_withDensity_iff h.measurableDensity.coe_nnreal_ennreal]
      filter_upwards [ae_restrict_of_ae hae] with y hy _
      simp [T, hy]
  refine ⟨M, η, T, hnew, ?_, x, hx, by simp [η], by simp [T], ?_⟩
  · filter_upwards [hae, hθ] with y hy hnat
    simpa [η, hy] using hnat
  · rintro ⟨n, hn⟩
    have hlt : n < 1 := by
      exact_mod_cast (show (n : ℝ≥0) < 1 by rw [← hn]; norm_num [η])
    have hz := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
    norm_num [η, hz] at hn

#print axioms exceptional_point
end P6Independent

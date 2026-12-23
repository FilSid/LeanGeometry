module
import LeanGeometry.Compat.Brakke.PaperLib

open MeasureTheory Set Metric LeanGeometry.GMT
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

-- Independent of the local-to-PaperLib implication. An integral PaperLib weight
-- dominates every subordinate measure ν ≤ μHE[m] absolutely continuous with respect to it.
private theorem dominates {V : Measure (E × (E →L[ℝ] E))} {ν : Measure E}
    (hV : IsIntegralVarifoldOn m univ V) (hle : ν ≤ μHE[m])
    (hac : ν ≪ varifoldWeight m V) : ν ≤ varifoldWeight m V := by
  obtain ⟨h, M, θ, Q, _, hM, _, _, _, hp, hi, hQ, _, heq⟩ := hV
  have hw : varifoldWeight m V =
      (μHE[m].restrict M).withDensity (fun x ↦ (θ x : ℝ≥0∞)) := by
    rw [h.varifoldWeight_eq_map_fst, heq,
      Measure.map_map measurable_fst (show Measurable (fun x ↦ (x, Q x)) from measurable_id.prodMk hQ)]
    exact Measure.map_id
  rw [hw] at hac ⊢
  have hmem : ∀ᵐ x ∂ν, x ∈ M :=
    (hac.trans (withDensity_absolutelyContinuous _ _)).ae_le (ae_restrict_mem hM)
  have h1 : (1 : E → ℝ≥0∞) ≤ᵐ[μHE[m].restrict M] (fun x ↦ (θ x : ℝ≥0∞)) := by
    filter_upwards [ae_restrict_of_ae hi, ae_restrict_mem hM] with x hx hxM
    obtain ⟨n, hn⟩ := hx hxM
    have hpos : 0 < n := by
      have ho := (hp x).mpr hxM
      rw [hn] at ho
      exact_mod_cast ho
    change 1 ≤ (θ x : ℝ≥0∞)
    rw [hn]
    exact_mod_cast (show 1 ≤ n from hpos)
  calc
    ν = ν.restrict M := (Measure.restrict_eq_self_of_ae_mem hmem).symm
    _ ≤ μHE[m].restrict M := Measure.restrict_mono Subset.rfl hle
    _ = (μHE[m].restrict M).withDensity 1 := withDensity_one.symm
    _ ≤ _ := withDensity_mono h1

-- No constant positive subunit plane weight on a set of times of positive volume.
-- No interval or codimension condition is needed on the receiving side.
private theorem no_subunit {I : Set ℝ} (hI : volume I ≠ 0) (P : OpenGA.Grassmannian E m)
    {c : ℝ≥0∞} (hc : 0 < c) (hc' : c < 1) :
    ¬ MeasureTheory.IsIntegralBrakkeFlowOn m I
      (fun _ ↦ c • (μHE[m] : Measure E).restrict (P.plane : Set E)) := by
  intro h
  have : NeZero (volume.restrict I) := ⟨mt Measure.restrict_eq_zero.mp hI⟩
  obtain ⟨_, V, _, hs, _⟩ := MeasureTheory.isIntegralBrakkeFlowOn_iff.mp h
  obtain ⟨t, hv, hw, _⟩ := hs.exists
  let ν := (μHE[m] : Measure E).restrict (P.plane : Set E)
  have hdom : ν ≤ varifoldWeight m (V t) :=
    dominates hv Measure.restrict_le_self (by rw [← hw]; exact Measure.absolutelyContinuous_smul hc.ne')
  rw [← hw] at hdom
  have he : ν (ball (0 : E) 1) = volume (ball (0 : P.plane) 1) := by
    rw [show ν = (μHE[m] : Measure E).restrict (P.plane : Set E) from rfl,
      restrict_plane_eq_map_volume, Measure.map_apply measurable_subtype_coe measurableSet_ball]
    rfl
  have hpos : 0 < ν (ball (0 : E) 1) := he.symm ▸ measure_ball_pos volume _ one_pos
  have hfin : ν (ball (0 : E) 1) < ⊤ := he.symm ▸ measure_ball_lt_top
  have hlt := ENNReal.mul_lt_mul_left hpos.ne' hfin.ne hc'
  rw [one_mul] at hlt
  exact hlt.not_ge (hdom _)

example (P : OpenGA.Grassmannian E m) {a b : ℝ} (hab : a < b) :
    ¬ MeasureTheory.IsIntegralBrakkeFlowOn m (Icc a b)
      (fun _ ↦ ((1 / 2 : NNReal) : ℝ≥0∞) • (μHE[m] : Measure E).restrict (P.plane : Set E)) :=
  no_subunit (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
    P (by norm_num) (by norm_num)

#print axioms dominates
#print axioms no_subunit

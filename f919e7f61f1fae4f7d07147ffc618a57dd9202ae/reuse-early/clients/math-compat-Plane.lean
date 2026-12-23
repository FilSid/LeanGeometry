module
import LeanGeometry.MeanCurvatureFlow.Brakke.Examples.Plane

open LeanGeometry.MeanCurvatureFlow.Brakke MeasureTheory Set

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} (P : OpenGA.Grassmannian E m)
  {I : Set ℝ} {a τ : ℝ}

-- No requirement that τ be interior or even lie in I.
example (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1) (hI : OrdConnected I) (s : ℝ) :
    IsIntegralBrakkeFlowOn m univ I
      (fun t ↦ if t < s then (μHE[m] : Measure E).restrict (P.plane : Set E) else 0) := by
  have he : (fun t ↦ if t < s then (μHE[m] : Measure E).restrict (P.plane : Set E) else 0) =
      (Iio s).indicator (fun _ ↦ (μHE[m] : Measure E).restrict (P.plane : Set E)) := by
    funext t
    by_cases ht : t < s
    · rw [ite_eq_left ht, indicator_of_mem ht]
    · rw [ite_eq_right ht, indicator_of_notMem ht]
  rw [he]
  exact disappearing_plane hm hd P hI s

-- The right endpoint belongs to the positive slice; the caller needs no dimension premise.
example (ha : a < τ) (hi : Icc a τ ⊆ I) :
    ¬ IsIntegralBrakkeFlowOn m univ I
      (fun t ↦ if t < τ then 0 else (μHE[m] : Measure E).restrict (P.plane : Set E)) := by
  have he : (fun t ↦ if t < τ then 0 else (μHE[m] : Measure E).restrict (P.plane : Set E)) =
      (Ici τ).indicator (fun _ ↦ (μHE[m] : Measure E).restrict (P.plane : Set E)) := by
    funext t
    by_cases ht : t < τ
    · rw [ite_eq_left ht, indicator_of_notMem (not_le.mpr ht)]
    · rw [ite_eq_right ht, indicator_of_mem (not_lt.mp ht)]
  rw [he]
  exact not_appearing_plane P ha hi

-- Test both directions at the same last endpoint, and compute the actual endpoint values.
example (ha : a < τ) :
    let ν := (μHE[m] : Measure E).restrict (P.plane : Set E)
    let μ := (Iio τ).indicator (fun _ ↦ ν)
    let ξ := (Ici τ).indicator (fun _ ↦ ν)
    μ a = ν ∧ μ τ = 0 ∧ ξ a = 0 ∧ ξ τ = ν ∧
      (0 < m → Module.finrank ℝ E = m + 1 → IsIntegralBrakkeFlowOn m univ (Icc a τ) μ) ∧
      ¬ IsIntegralBrakkeFlowOn m univ (Icc a τ) ξ := by
  exact ⟨indicator_of_mem ha _, indicator_of_notMem (lt_irrefl τ) _,
    indicator_of_notMem (not_le.mpr ha) _, indicator_of_mem le_rfl _,
    fun hm hd ↦ disappearing_plane hm hd P ordConnected_Icc τ,
    not_appearing_plane P ha Subset.rfl⟩
end

-- Instantiate an actual pair of flows' candidates in positive dimension and codimension one.
example :
    let E := EuclideanSpace ℝ (Fin 3)
    ∃ P : OpenGA.Grassmannian E 2,
      let ν := (μHE[2] : Measure E).restrict (P.plane : Set E)
      IsIntegralBrakkeFlowOn 2 univ (Icc 0 1) ((Iio 1).indicator fun _ ↦ ν) ∧
      ¬ IsIntegralBrakkeFlowOn 2 univ (Icc 0 1) ((Ici 1).indicator fun _ ↦ ν) := by
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    decide
  obtain ⟨L, hL⟩ := finrank_le_iff_exists_linearMap.mp h
  let P : OpenGA.Grassmannian (EuclideanSpace ℝ (Fin 3)) 2 :=
    ⟨L.range, (LinearMap.finrank_range_of_inj hL).trans finrank_euclideanSpace_fin⟩
  exact ⟨P, disappearing_plane (by decide) finrank_euclideanSpace_fin P ordConnected_Icc 1,
    not_appearing_plane P zero_lt_one Subset.rfl⟩

#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.disappearing_plane
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.not_appearing_plane

-- The bundled flow predicate imposes the dimension constraint independently of the candidate.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} {I : Set ℝ}
    (μ : ℝ → Measure E) (h : ¬ (0 < m ∧ Module.finrank ℝ E = m + 1)) :
    ¬ IsIntegralBrakkeFlowOn m univ I μ := by
  rintro ⟨_, _, w⟩
  exact h ⟨w.positive, w.hypersurface⟩

module

import LeanGeometry.GMT.Rectifiable.TangentTransfer

open Filter Topology Set MeasureTheory LeanGeometry.GMT
open scoped ENNReal CompactlySupported

namespace IndependentTransferReview

-- The entire closed universal type, with no auxiliary data supplied to the result.
example : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {A B : Set E} {z : E} {L : OpenGA.Grassmannian E k},
    MeasurableSet A → MeasurableSet B → A ⊆ B →
    (∃ U ∈ 𝓝 z, ((μHE[k] : Measure E).restrict B) U < ⊤) →
    HasUnitTangentAt A z L →
    Tendsto (fun t : ℝ ↦ (μHE[k] : Measure E) ((B \ A) ∩ Metric.ball z t) /
      ENNReal.ofReal t ^ k) (𝓝[>] 0) (𝓝 0) →
    HasUnitTangentAt B z L :=
  @LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : ℕ} {P : OpenGA.Grassmannian E m} {x : E}

-- A strict enlargement. The extra Borel set may have infinite area, even locally away from x.
private theorem strictEnlargement (hx : x ∈ P.plane)
    (A : Set E) (hA : MeasurableSet A) (point : E) (hpoint : point ∈ A)
    (hoff : point ∉ P.plane) (ε : ℝ) (hε : 0 < ε)
    (hfar : ∀ a ∈ A, ε ≤ dist a x) :
    (P.plane : Set E) ⊂ ((P.plane : Set E) ∪ A) ∧
      HasUnitTangentAt ((P.plane : Set E) ∪ A) x P := by
  have hP : MeasurableSet (P.plane : Set E) :=
    P.plane.isClosed_of_finiteDimensional.measurableSet
  have htan := hasUnitTangentAt_plane (P := P) hx
  refine ⟨⟨subset_union_left, fun h ↦ hoff (h (.inr hpoint))⟩, ?_⟩
  refine HasUnitTangentAt.of_subset_of_tendsto_sdiff hP (hP.union hA) subset_union_left
    ?_ htan ?_
  · obtain ⟨U, hU, hfin⟩ := htan.2.1
    refine ⟨U ∩ Metric.ball x ε, inter_mem hU (Metric.ball_mem_nhds _ hε), ?_⟩
    rw [Measure.restrict_apply' (hP.union hA)]
    rw [Measure.restrict_apply' hP] at hfin
    apply lt_of_le_of_lt (measure_mono ?_) hfin
    rintro a ⟨⟨ha, hball⟩, hp | hA'⟩
    · exact ⟨ha, hp⟩
    · exact (not_lt_of_ge (hfar a hA') (Metric.mem_ball.mp hball)).elim
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hε)]
      with r hr
    have hzero : (((P.plane : Set E) ∪ A) \ (P.plane : Set E)) ∩ Metric.ball x r = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro a ⟨⟨hp | ha, hnp⟩, hball⟩
      · exact hnp hp
      · exact not_lt_of_ge (hfar a ha) ((Metric.mem_ball.mp hball).trans hr)
    rw [hzero, measure_empty, ENNReal.zero_div]

-- Exterior of a ball around a point of a proper plane. Recover the integral
-- identity for every signed test and arbitrary m, including positive dimensions.
example (hx : x ∈ P.plane) (y : E) (hy : y ∉ P.plane) (f : C_c(E, ℝ)) :
    Tendsto (fun t : ℝ ↦ (t ^ m)⁻¹ *
      ∫ w in ((P.plane : Set E) ∪ (Metric.ball x (dist y x))ᶜ),
        f (t⁻¹ • (w - x)) ∂μHE[m]) (𝓝[>] 0)
      (𝓝 (∫ w in (P.plane : Set E), f w ∂μHE[m])) := by
  have hne : y ≠ x := by rintro rfl; exact hy hx
  have enlarged := strictEnlargement (P := P) hx _ measurableSet_ball.compl y
    (fun h ↦ (lt_irrefl _ (Metric.mem_ball.mp h))) hy (dist y x) (dist_pos.mpr hne)
    (fun _ h ↦ le_of_not_gt fun he ↦ h (Metric.mem_ball.mpr he))
  simpa only [one_mul] using enlarged.2.2.2 f

-- A concrete zero-plane in the line, with an entire ray added at distance one.
example : ∃ P : OpenGA.Grassmannian ℝ 0,
    ({0} : Set ℝ) ⊂ ({0} ∪ Ici (1 : ℝ)) ∧
    HasUnitTangentAt ({0} ∪ Ici (1 : ℝ)) 0 P := by
  let P : OpenGA.Grassmannian ℝ 0 := ⟨⊥, by simp⟩
  have hp : (P.plane : Set ℝ) = {0} := rfl
  refine ⟨P, ?_⟩
  rw [← hp]
  apply strictEnlargement (P := P) P.plane.zero_mem _ measurableSet_Ici 1 le_rfl
    (by rw [show P.plane = ⊥ from rfl]; simp) 1 one_pos
  intro a ha
  rw [Real.dist_eq, sub_zero]
  exact le_trans ha (le_abs_self _)

#print axioms LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff
#print axioms strictEnlargement
#check @LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff

end IndependentTransferReview

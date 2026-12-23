module
import LeanGeometry.GMT.Rectifiable.TangentPlane

open LeanGeometry.GMT MeasureTheory Metric Set Filter Topology
open scoped ENNReal CompactlySupported

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    {M : Set E} {x : E} {P Q : OpenGA.Grassmannian E m} {μ : Measure E} {θ c : ℝ}

-- Source formula in both directions with ordinary functions and the source finiteness premise.
-- No Borel-carrier assumption needed for this comparison.
example (fin : ∀ K : Set E, IsCompact K → μHE[m] (M ∩ K) < ∞) :
    HasUnitTangentAt M x P ↔
      ∀ f : E → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun r : ℝ ↦ (∫ y in M, f (r⁻¹ • (y - x)) ∂μHE[m]) / r ^ m)
          (𝓝[>] 0) (𝓝 (∫ z in (P.plane : Set E), f z ∂μHE[m])) := by
  constructor
  · intro h f hf hfc
    have ht := h.2.2 (⟨⟨f, hf⟩, hfc⟩ : C_c(E, ℝ))
    rw [one_mul] at ht
    simp_rw [div_eq_inv_mul]
    exact ht
  · intro h
    refine ⟨one_pos, ⟨closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩, fun f ↦ ?_⟩
    · rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
      exact fin _ (isCompact_closedBall _ _)
    · simpa only [div_eq_inv_mul, one_mul] using h f f.continuous f.hasCompactSupport

-- Lean's value of the integral for nonintegrable functions cannot fake the limit.
example (h : HasFlatTangentAt μ x P θ) (φ : C_c(E, ℝ)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Integrable (fun y ↦ φ (r⁻¹ • (y - x))) μ := by
  obtain ⟨s, hs, hμ⟩ := h.2.1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨R, hR, hrange⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (div_pos hδ hR))] with r (hr : 0 < r) (hrδ : r < δ / R)
  let g := fun y ↦ φ (r⁻¹ • (y - x))
  have hg : Continuous g := φ.continuous.comp (continuous_const.smul (continuous_id.sub continuous_const))
  have hsupp' : Function.support g ⊆ ball x δ := by
    intro y hy
    have hle := hrange (r⁻¹ • (y - x)) (subset_tsupport φ hy)
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr] at hle
    rw [mem_ball, dist_eq_norm]
    exact hle.trans_lt ((lt_div_iff₀ hR).mp hrδ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall x δ).exists_bound_of_continuousOn hg.continuousOn
  apply (integrableOn_iff_integrable_of_support_subset hsupp').mp
  apply Integrable.mono' (integrableOn_const (C := C) (lt_of_le_of_lt (measure_mono hball) hμ).ne)
    hg.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact hC y (ball_subset_closedBall hy)

-- Scaling can apply independently to arbitrary positive multiplicity.
example (h : HasFlatTangentAt μ x P θ) (hc : 0 < c) :
    HasFlatTangentAt (ENNReal.ofReal c • μ) x P (c * θ) := h.smul hc

example (P : OpenGA.Grassmannian E m) :
    (μHE[m] : Measure P.plane).map (Subtype.val : P.plane → E) =
    (volume : Measure P.plane).map (Subtype.val : P.plane → E) :=
  (restrict_plane_eq_map P).symm.trans (restrict_plane_eq_map_volume P)

-- Same density as an edge at the origin, different tangent. Characterize *all* proposed limits.
example (hx : x ∈ P.plane) :
    HasFlatTangentAt (ENNReal.ofReal (1/2) • (μHE[m] : Measure E).restrict (P.plane : Set E))
      x Q θ ↔ Q = P ∧ θ = 1/2 := by
  have h : HasFlatTangentAt (ENNReal.ofReal (1/2) • (μHE[m] : Measure E).restrict
      (P.plane : Set E)) x P (1/2) := by
    simpa only [mul_one] using HasFlatTangentAt.smul (hasUnitTangentAt_plane hx)
      (show (0 : ℝ) < 1/2 by norm_num)
  exact ⟨fun h' ↦ h'.unique h, by rintro ⟨rfl, rfl⟩; exact h⟩

example : ¬ HasFlatTangentAt μ x P 0 := fun h ↦ (lt_irrefl _) h.1

-- Zero measure cannot give a positive weight even on the zero-plane.
example : ¬ HasFlatTangentAt (0 : Measure E) x P θ := by
  intro h
  obtain ⟨f, hone, _, hcompact, hnn⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (0 : E))) isClosed_empty (disjoint_empty _)
  let g : C_c(E, ℝ) := ⟨f, hcompact⟩
  have hg := setIntegral_plane_pos (P := P) P.plane.zero_mem g (fun z ↦ (hnn z).1)
    (hone (mem_singleton _))
  apply (mul_pos h.1 hg).ne'
  apply tendsto_nhds_unique (h.2.2 g)
  simpa only [integral_zero_measure, mul_zero] using
    (show Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0) from tendsto_const_nhds)

-- Real point mass for m = 0 and ambient line at a nonzero point for m = dim E.
example : ∃ P : OpenGA.Grassmannian ℝ 0, HasFlatTangentAt (Measure.dirac 0) 0 P 1 := by
  let P : OpenGA.Grassmannian ℝ 0 := ⟨⊥, by simp⟩
  refine ⟨P, ?_⟩
  have h := hasUnitTangentAt_plane (P := P) P.plane.zero_mem
  have he : (P.plane : Set ℝ) = {0} := by ext y; simp [P, OpenGA.Grassmannian.plane]
  unfold HasUnitTangentAt at h
  rw [he, Measure.euclideanHausdorffMeasure_zero, Measure.restrict_singleton,
    Measure.hausdorffMeasure_zero_singleton, one_smul] at h
  exact h

example : ∃ P : OpenGA.Grassmannian ℝ 1, HasUnitTangentAt univ 3 P := by
  let P : OpenGA.Grassmannian ℝ 1 := ⟨⊤, by simp⟩
  have he : (P.plane : Set ℝ) = univ := by ext y; simp [P, OpenGA.Grassmannian.plane]
  exact ⟨P, he ▸ hasUnitTangentAt_plane (P := P) (x := 3) (by simp [P, OpenGA.Grassmannian.plane])⟩

#print axioms LeanGeometry.GMT.HasFlatTangentAt
#print axioms LeanGeometry.GMT.HasUnitTangentAt
#print axioms LeanGeometry.GMT.HasFlatTangentAt.smul
#print axioms LeanGeometry.GMT.restrict_plane_eq_map
#print axioms LeanGeometry.GMT.restrict_plane_eq_map_volume
#print axioms LeanGeometry.GMT.hasUnitTangentAt_plane
#print axioms LeanGeometry.GMT.setIntegral_plane_pos
#print axioms LeanGeometry.GMT.HasFlatTangentAt.unique

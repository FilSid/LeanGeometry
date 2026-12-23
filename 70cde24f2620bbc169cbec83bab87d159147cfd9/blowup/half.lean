module

import LeanGeometry.GMT.Rectifiable.HalfPlane

open Filter MeasureTheory Metric Set Topology LeanGeometry.GMT
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {P Q : OpenGA.Grassmannian E m} {v : E}

-- The selected side has the intended sign and contains its edge.
example (P : OpenGA.Grassmannian E m) (v y : E) :
    y ∈ halfPlane P v ↔ y ∈ P.plane ∧ 0 ≤ ⟪y, v⟫_ℝ := Iff.rfl

example (hv : v ∈ P.plane) (hne : v ≠ 0) :
    0 ∈ halfPlane P v ∧ v ∈ halfPlane P v ∧ -v ∉ halfPlane P v := by
  have hp := real_inner_self_pos.mpr hne
  refine ⟨⟨P.plane.zero_mem, by simp⟩, ⟨hv, hp.le⟩, ?_⟩
  intro h
  have hn := h.2
  rw [inner_neg_left] at hn
  exact hp.not_ge (neg_nonneg.mp hn)

-- The closure statement is topological only. Check the cone at every aperture.
example (P : OpenGA.Grassmannian E m) (v : E) :
    IsClosed (halfPlane P v) ∧
    ∀ ε : ℝ, 0 < ε → {y ∈ halfPlane P v | ε * ‖y‖ < infDist y P.plane} = ∅ := by
  refine ⟨isClosed_halfPlane P v, fun ε hε ↦ ?_⟩
  simpa only [OpenGA.Grassmannian.projection, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
    using halfPlane_outsideCone_eq_empty P v hε

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {x : E} {θ : ℝ}

-- A closed half-space through x forces orthogonality of every tangent direction.
example (h : HasFlatTangentAt μ x P θ)
    (hs : ∀ᵐ y ∂μ, 0 ≤ ⟪y - x, v⟫_ℝ) :
    ∀ y ∈ P.plane, ⟪y, v⟫_ℝ = 0 := by
  have he : (P.plane : Set E) ⊆ {z | 0 ≤ ⟪z, v⟫_ℝ} := by
    apply h.plane_subset (isClosed_le continuous_const (continuous_id.inner continuous_const))
    filter_upwards [hs] with z hz
    intro t ht
    change 0 ≤ ⟪t • (z - x), v⟫_ℝ
    rw [real_inner_smul_left]
    exact mul_nonneg ht.le hz
  intro y hy
  have hneg : 0 ≤ ⟪-y, v⟫_ℝ := he (P.plane.neg_mem hy)
  rw [inner_neg_left] at hneg
  exact le_antisymm (neg_nonneg.mp hneg) (he hy)

-- Removing closedness fails. All positive zooms miss zero a.e. on a positive-dimensional
-- full plane, whose tangent still contains zero.
example (hm : 0 < m) (P : OpenGA.Grassmannian E m) :
    HasUnitTangentAt (P.plane : Set E) 0 P ∧
    (∀ᵐ y ∂μHE[m].restrict (P.plane : Set E), ∀ t : ℝ, 0 < t →
        t • (y - 0) ∈ ({0} : Set E)ᶜ) ∧
    ¬ (P.plane : Set E) ⊆ ({0} : Set E)ᶜ := by
  refine ⟨hasUnitTangentAt_plane P.plane.zero_mem, ?_, fun h ↦ h P.plane.zero_mem rfl⟩
  have : Nontrivial P.plane := Module.finrank_pos_iff.mp (by rw [P.finrank_plane]; exact hm)
  have hzero : μHE[m].restrict (P.plane : Set E) {0} = 0 := by
    rw [restrict_plane_eq_map_volume, Measure.map_apply measurable_subtype_coe (measurableSet_singleton _)]
    exact measure_mono_null (fun y hy ↦ show y ∈ ({0} : Set P.plane) from Subtype.ext hy)
      (measure_singleton _)
  filter_upwards [compl_mem_ae_iff.mpr hzero] with z hz
  intro t ht
  simpa only [mem_compl_iff, mem_singleton_iff, sub_zero] using
    (smul_ne_zero ht.ne' (show z ≠ 0 from hz))

-- Same carrier and basepoint. Exclude even a possible multiplicity 1/2 on any Q.
example (hv : v ∈ P.plane) (hne : v ≠ 0) :
    Tendsto (fun r : ℝ ↦ (μHE[m].restrict (halfPlane P v)) (ball 0 r) /
      (volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * ENNReal.ofReal (r ^ m)))
      (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    (∀ Q : OpenGA.Grassmannian E m, ∀ θ : ℝ,
       ¬ HasFlatTangentAt (μHE[m].restrict (halfPlane P v)) 0 Q θ) :=
  ⟨hasDensityAt_halfPlane hv hne, fun _ _ ↦ not_hasFlatTangentAt_halfPlane hv hne⟩

-- The hypothesis on v matters. Orthogonality, including v = 0, leaves a whole plane.
example (horth : ∀ y ∈ P.plane, ⟪y, v⟫_ℝ = 0) :
    HasUnitTangentAt (halfPlane P v) 0 P := by
  have he : halfPlane P v = (P.plane : Set E) :=
    Set.ext fun y ↦ ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, (horth y hy).ge⟩⟩
  rw [he]
  exact hasUnitTangentAt_plane P.plane.zero_mem

-- Nonvacuous instance in dimension one.
example :
    ∃ P : OpenGA.Grassmannian ℝ 1,
      HasDensityAt 1 (μHE[1].restrict (halfPlane P 1)) 0 (1 / 2) ∧
      ¬ HasFlatTangentAt (μHE[1].restrict (halfPlane P 1)) 0 P (1 / 2) := by
  let P : OpenGA.Grassmannian ℝ 1 := ⟨⊤, by simp⟩
  have hv : (1 : ℝ) ∈ P.plane := Submodule.mem_top
  exact ⟨P, hasDensityAt_halfPlane hv one_ne_zero, not_hasFlatTangentAt_halfPlane hv one_ne_zero⟩

#print axioms LeanGeometry.GMT.halfPlane
#print axioms LeanGeometry.GMT.isClosed_halfPlane
#print axioms LeanGeometry.GMT.halfPlane_outsideCone_eq_empty
#print axioms LeanGeometry.GMT.HasFlatTangentAt.plane_subset
#print axioms LeanGeometry.GMT.hasDensityAt_halfPlane
#print axioms LeanGeometry.GMT.not_hasFlatTangentAt_halfPlane

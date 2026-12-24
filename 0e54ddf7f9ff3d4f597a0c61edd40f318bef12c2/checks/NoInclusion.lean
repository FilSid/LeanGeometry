module
import LeanGeometry.GMT.Rectifiable.HalfPlane
import LeanGeometry.GMT.Rectifiable.TangentTransfer

open Filter LeanGeometry.GMT MeasureTheory Metric Set Topology
open scoped ENNReal

-- Start from a line and keep just a ray. The one-sided error sees no loss.
theorem noTransferWithoutInclusion :
    ∃ (N M : Set ℝ) (P : OpenGA.Grassmannian ℝ 1),
      MeasurableSet N ∧ MeasurableSet M ∧ ¬ N ⊆ M ∧
      (∃ s ∈ 𝓝 (0 : ℝ), (μHE[1].restrict M) s < ⊤) ∧
      HasUnitTangentAt N 0 P ∧
      Tendsto (fun r : ℝ ↦ μHE[1] ((M \ N) ∩ ball 0 r) / (ENNReal.ofReal r) ^ 1)
        (𝓝[>] 0) (𝓝 0) ∧
      ¬ HasUnitTangentAt M 0 P := by
  let P : OpenGA.Grassmannian ℝ 1 := ⟨⊤, by simp⟩
  have hv : (1 : ℝ) ∈ P.plane := Submodule.mem_top
  have hs : halfPlane P 1 ⊆ (P.plane : Set ℝ) := fun _ h ↦ h.1
  have ht := hasUnitTangentAt_plane (P := P) P.plane.zero_mem
  have hbad : ¬ HasUnitTangentAt (halfPlane P 1) 0 P :=
    not_hasFlatTangentAt_halfPlane hv one_ne_zero
  refine ⟨P.plane, halfPlane P 1, P, P.plane.isClosed_of_finiteDimensional.measurableSet,
    (isClosed_halfPlane P 1).measurableSet, fun h ↦ hbad ((Subset.antisymm hs h).symm ▸ ht),
    ?_, ht, ?_, hbad⟩
  · obtain ⟨s, hs', h⟩ := ht.2.1
    exact ⟨s, hs', (Measure.restrict_mono hs le_rfl s).trans_lt h⟩
  · simp only [sdiff_eq_empty.mpr hs, empty_inter, measure_empty, ENNReal.zero_div]
    exact tendsto_const_nhds

#print axioms noTransferWithoutInclusion

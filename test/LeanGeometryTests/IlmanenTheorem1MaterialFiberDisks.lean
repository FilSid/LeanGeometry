module

import LeanGeometry.MeanCurvatureFlow.TangentFlow.BranchedShrinker
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenTheorem1MaterialFiberDisks

open LeanGeometry.Ilmanen1995 Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

variable {M E J : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ℕ → ProperImmersedSurfaceSlice M E}
    {m : ℕ} {p : E} {r s η : ℝ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {U : ℕ → J → Set M}

/-- Pull a label back from the fiber. Its actual marked portion has the
prescribed limit and its image is an embedded closed disk at every step. -/
private theorem all_fiber_disks (h : HasRealizedComponentLabels S p r s η V U) :
    ∃ (e : J ≃ Fin m) (φ : ℕ → ℕ) (t : ℕ → ℝ),
      StrictMono φ ∧ Tendsto t atTop (𝓝 s) ∧ (∀ n, t n ∈ Ioo (r/4) (r/2)) ∧
      ∀ q, let B := fun n ↦ U (φ n) q ∩ (S (φ n)).position ⁻¹' closedBall p (t n)
        (∀ n, IsClosedEmbedding ((B n).domRestrict (S (φ n)).position) ∧
          Nonempty (↥((S (φ n)).position '' B n) ≃ₜ ↥(closedBall (0:ℂ) 2))) ∧
        VagueMeasureTendsto (fun n ↦ (S (φ n)).partVarifold (B n)) atTop (V (e q)) ∧
        VagueMeasureTendsto (fun n ↦ (μHE[2] : Measure E).restrict ((S (φ n)).position '' B n))
          atTop (surfaceVarifoldMass (V (e q))) := by
  obtain ⟨e,φ,t,D,hφ,ht,hD,hv,hμ⟩ := h
  refine ⟨e.symm,φ,t,hφ,ht,fun n ↦ (hD n).1,?_⟩
  intro q B
  have hd n := (hD n).2.2.2.2.2 (e.symm q)
  have he : B = fun n ↦ D n (e.symm q) := by
    ext n
    rw [(hd n).1, e.apply_symm_apply]
  rw [he]
  exact ⟨fun n ↦ ⟨(hd n).2.1,(hd n).2.2.2.1⟩,hv _,hμ _⟩

assert_no_sorry UnconditionalShrinkerAtlasData.original_fiber_labels
assert_no_sorry CollaredRegion.closed_disk_of_outer_coordinates
assert_no_sorry ProperImmersedSurfaceSlice.IsComponentLabeling.closed_disks
assert_no_sorry HasEmbeddedComponentSequence.realize
assert_no_sorry HasGraphDiskSelection.fiber_component_disks
assert_no_sorry theorem1_material_fiber_disks
assert_no_sorry all_fiber_disks

end LeanGeometryTests.IlmanenTheorem1MaterialFiberDisks

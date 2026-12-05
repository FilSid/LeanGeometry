module

public import LeanGeometry.Ilmanen1995.RegularSphereLevelComponents
public import LeanGeometry.Ilmanen1995.RegularSphereComponentPeriodsParam
public import LeanGeometry.Ilmanen1995.FiniteArcVertexPorts
public import LeanGeometry.Ilmanen1995.FiniteIntervalComponentPeriods

/-! # Periodic material traces of a regular sphere

The actual chart arcs are identified only through their physical endpoints.
This construction gives continuous embedded circle traces and does not
require an orientation of the source material.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set

/-- A compact Hausdorff space with a real atlas admits a periodic embedded
trace for each of its actual connected components. -/
public theorem exists_periodic_component_traces_of_chartedSpace_real
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℝ X] :
    ∃ (path : ConnectedComponents X → ℝ → X) (T : ConnectedComponents X → ℝ),
      ∀ i, 0 < T i ∧ Continuous (path i) ∧ Periodic (path i) (T i) ∧
        InjOn (path i) (Ioc 0 (T i)) ∧
        path i '' Ioc 0 (T i) = ConnectedComponents.mk ⁻¹' {i} := by
  obtain ⟨V, hV, hFin, A, hEnds, hOpen⟩ := LineChartArc.exists_finite_chartArc_decomposition
    (X := X)
  let _ : Finite (ConnectedComponents ↥(Vᶜ)) := hFin
  apply exists_periodic_component_traces_of_interval_fibers (V := V)
    (fun e ↦ (A e).parameter) (fun e ↦ (A e).continuous_parameter)
  · rintro ⟨e, b⟩
    exact hEnds e (by cases b <;> simp [LineChartArc.ends])
  · intro e t hMem
    have ho := (A e).parameter_mem_openArc t
    rw [hOpen] at ho
    obtain ⟨z, _, heq⟩ := ho
    exact z.property (heq ▸ hMem)
  · intro x hx
    have heq (d : ConnectedComponents ↥(Vᶜ) × Bool) :
        (A d.1).parameter (if d.2 then 1 else 0) = (A d.1).endpoint d.2 := by
      rcases d with ⟨e, b⟩
      cases b <;> simp [LineChartArc.endpoint]
    simpa only [heq] using LineChartArc.exists_endpointPorts_equiv A hOpen hV x hx
  · intro x hx
    exact LineChartArc.existsUnique_openParameter A hOpen hx

local notation "Plane" => ℝ × ℝ

/-- A proper immersed surface's actual regular sphere preimage has finitely
many material components, each with its own continuous periodic embedded
trace on a half-open period interval. This preserves material multiplicity
under the ambient immersion. -/
public theorem ProperImmersedSurfaceSlice.exists_periodicSphereComponentTraces
    {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) :
    let L : Set M := S.position ⁻¹' Metric.sphere y r
    Finite (ConnectedComponents L) ∧
    ∃ (path : ConnectedComponents L → ℝ → L) (T : ConnectedComponents L → ℝ),
      ∀ i, 0 < T i ∧ Continuous (path i) ∧ Periodic (path i) (T i) ∧
        InjOn (path i) (Ioc 0 (T i)) ∧
        path i '' Ioc 0 (T i) = ConnectedComponents.mk ⁻¹' {i} := by
  obtain ⟨hK, A, _, _, _, _, hFin, _, _⟩ := S.exists_sphereLevel_components y hr hReg
  let _ : CompactSpace ↥(S.position ⁻¹' Metric.sphere y r) := isCompact_iff_compactSpace.mp hK
  let _ := A
  exact ⟨hFin, exists_periodic_component_traces_of_chartedSpace_real⟩

/-- Arrangement data already supplies the actual regularity of the sphere
level, so it can directly supply its own periodic material traces. -/
public theorem RegularBallCoordinateArrangement.exists_periodicSphereComponentTraces
    {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
    (D : RegularBallCoordinateArrangement S y r) (hr : 0 ≤ r) :
    let L : Set M := S.position ⁻¹' Metric.sphere y r
    Finite (ConnectedComponents L) ∧
    ∃ (path : ConnectedComponents L → ℝ → L) (T : ConnectedComponents L → ℝ),
      ∀ i, 0 < T i ∧ Continuous (path i) ∧ Periodic (path i) (T i) ∧
        InjOn (path i) (Ioc 0 (T i)) ∧
        path i '' Ioc 0 (T i) = ConnectedComponents.mk ⁻¹' {i} :=
  S.exists_periodicSphereComponentTraces y hr D.sphereLevel_chart_regular

end LeanGeometry.Ilmanen1995

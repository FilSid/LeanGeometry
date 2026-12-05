module

public import LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

/-! # Face germs seen in an overlapping chart of the same material slice -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A physical face and the transition from its own chart to a second
material chart have the same full germ near an overlapping corner. The
whole face need not lie in the second chart. -/
public theorem material_face_eventuallyEq_chart_transition (S : ProperImmersedSurfaceSlice M E)
    (i j : ℕ) {q : Plane → Plane} {z : Plane}
    (hq : ContinuousAt q z) (hz : q z ∈ (S.charts i).target) :
    (S.charts j) ∘ (S.inverse i ∘ q) =ᶠ[𝓝 z] ((S.charts i).symm.trans (S.charts j)) ∘ q := by
  filter_upwards [hq.eventually ((S.charts i).open_target.mem_nhds hz)] with w hw
  rw [comp_apply,comp_apply,comp_apply,S.inverse_eq i hw,OpenPartialHomeomorph.trans_apply]

/-- In overlap coordinates the actual face has the derivative of the
chart transition composed with its own face derivative. -/
public theorem material_face_fderiv_in_chart (S : ProperImmersedSurfaceSlice M E) (i j : ℕ)
    {q : Plane → Plane} {z : Plane} (hq : ContDiffAt ℝ 1 q z)
    (hz : q z ∈ (S.charts i).target) (hOverlap : S.inverse i (q z) ∈ (S.charts j).source) :
    let τ := (S.charts i).symm.trans (S.charts j)
    ContDiffAt ℝ 1 ((S.charts j) ∘ (S.inverse i ∘ q)) z ∧
    fderiv ℝ ((S.charts j) ∘ (S.inverse i ∘ q)) z =
      (fderiv ℝ τ (q z)).comp (fderiv ℝ q z) := by
  intro τ
  have hNear := S.material_face_eventuallyEq_chart_transition i j hq.continuousAt hz
  have hzτ : q z ∈ τ.source := by
    refine ⟨hz, ?_⟩
    change (S.charts i).symm (q z) ∈ (S.charts j).source
    rwa [← S.inverse_eq i hz]
  have hτ : ContDiffAt ℝ 1 τ (q z) :=
    ((S.transitions i j).of_le (by decide)).contDiffAt (τ.open_source.mem_nhds hzτ)
  have hDer := (hτ.differentiableAt_one.hasFDerivAt.comp z hq.differentiableAt_one.hasFDerivAt)
  exact ⟨(hτ.comp z hq).congr_of_eventuallyEq hNear,
    hNear.fderiv_eq.trans hDer.fderiv⟩

/-- The two coordinate descriptions of the ambient position of an
actual face agree near an overlapping corner, including their edge jets. -/
public theorem ambient_face_eventuallyEq_in_chart (S : ProperImmersedSurfaceSlice M E)
    (i j : ℕ) {q : Plane → Plane} {z : Plane}
    (hq : ContinuousAt q z) (hz : q z ∈ (S.charts i).target)
    (hOverlap : S.inverse i (q z) ∈ (S.charts j).source) :
    (S.position ∘ S.inverse i) ∘ q =ᶠ[𝓝 z]
      (S.position ∘ S.inverse j) ∘ ((S.charts j) ∘ (S.inverse i ∘ q)) := by
  let a := S.charts i
  let b := S.charts j
  have hCont : ContinuousAt (S.inverse i) (q z) :=
    (a.symm.continuousOn.congr (S.inverse_eq i)).continuousAt (a.open_target.mem_nhds hz)
  have hNear := (hCont.comp_of_eq hq rfl).eventually (b.open_source.mem_nhds hOverlap)
  filter_upwards [hNear] with w hw
  have hwB : S.inverse i (q w) ∈ b.source := hw
  change S.position (S.inverse i (q w)) = S.position (S.inverse j (b (S.inverse i (q w))))
  rw [S.inverse_eq j (b.map_source hwB), b.left_inv hwB]

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

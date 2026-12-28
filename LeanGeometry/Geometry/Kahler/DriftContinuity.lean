module

public import LeanGeometry.Geometry.Kahler.ConeDrift
public import LeanGeometry.Geometry.Kahler.ConeLocalEnergy
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Integrability of the compactly supported drift identity -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm
open KAWA Matrix Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Continuity also holds for unbounded potentials on the regular locus. -/
theorem driftLaplacian_continuous (hw : IsPositiveForm w) (f p : FunR) :
    Continuous (hw.driftLaplacian f p) := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hi : ContinuousAt Ring.inverse (metricMatrix w e (e.val x)).det := by
    simp only [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hw.posDef e hz).det_pos.ne'
  have hA := (continuousAt_matrix_inv _ hi).comp (metricMatrix_smooth w e hz).continuousAt
  have hB := (metricMatrix_smooth (ddC n X p) e hz).continuousAt
  have ht : Continuous (fun m : M ↦ m.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have h := (ht.continuousAt.comp (hA.mul hB)).comp (e.val.continuousAt hx)
  apply ((continuousAt_const (y := (2 : ℝ)) |>.mul h).sub
    (hw.gradientPair_continuous f p).continuousAt).congr
  filter_upwards [e.val.open_source.eventually_mem hx] with y hy
  have he := hw.driftLaplacian_apply f p e (e.val.map_source hy)
  rw [e.val.left_inv hy] at he
  exact he.symm

/-- The Bochner integral in the drift formula has an integrable integrand,
even if the drift is not constant and the underlying volume is infinite. -/
theorem integrable_drift_test [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] (hw : IsPositiveForm w)
    (f p t : FunR) (ht : HasCompactSupport t) :
    Integrable (fun x ↦ t x * hw.driftLaplacian f p x + hw.gradientPair t p x) μ := by
  exact ((t.contMDiff.continuous.mul (hw.driftLaplacian_continuous f p)).add
    (hw.gradientPair_continuous t p)).integrable_of_hasCompactSupport
      ((ht.mul_right (f' := hw.driftLaplacian f p)).add (hw.gradientPair_hasCompactSupport t p ht))

end LeanGeometry.Kahler.IsPositiveForm

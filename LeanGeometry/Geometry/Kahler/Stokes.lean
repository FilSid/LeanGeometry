module

public import LeanGeometry.Bridges.Kahler.Divergence
public import LeanGeometry.Geometry.Kahler.TraceRigidity
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-!
# Stokes for exact real (1,1)-forms and the scalar reduction in KAWA Lemma 2.1

The Riemannian metric and measure are constructed from the actual Kähler
form. No orientation, volume normalization, positive dimension, connectedness
or solvability assumption is needed for the results here.
-/

public section
namespace KAWA

open Bundle MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Analysis.Integration
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Geometry.Metric.Coordinates
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w a : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Stokes for traces of exact real (1,1)-forms with the Kähler volume measure. -/
theorem integral_metricTrace_exact (hw : IsKahler w) (ha : IsExactForm a) :
    (∫ x, metricTrace hw a x ∂(riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetric hw))) = 0 := by
  obtain ⟨b, hb⟩ := ha
  simp_rw [← kahler_divergence_eq_trace hw b hb]
  exact Global.integral_divergence_eq_zero_of_compact (realMetric hw) (kahlerDualField hw b)

/-- The full tensor equation is equivalent to its trace for every smooth
real function and every exact real (1,1)-form. -/
theorem exact_poisson_iff_ddC (hw : IsKahler w) (ha : IsExactForm a)
    (u : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) :
    complexLaplacian hw u = metricTrace hw a ↔ ddC n X u = a := by
  refine poisson_iff_ddC_of_stokes hw (fun b hb ↦ ?_) a ha u
  exact ⟨riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetric hb),
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _,
    riemannianVolumeMeasure_isOpenPosMeasure _, fun _ h ↦ integral_metricTrace_exact hb h⟩

/-- Exact primitive real (1,1)-forms on a compact Kähler manifold vanish. -/
theorem exact_primitive_eq_zero (hw : IsKahler w) (ha : IsExactForm a)
    (htr : metricTrace hw a = 0) : a = 0 := by
  have h := (exact_poisson_iff_ddC hw ha 0).mp ((map_zero _).trans htr.symm)
  exact h.symm.trans (map_zero _)

/-- Dimension zero does not require a Poisson solver. -/
theorem exact_zero_dimensional (hw : IsKahler w) (ha : IsExactForm a) (hn : n = 0) :
    a = 0 := by
  subst n
  apply exact_primitive_eq_zero hw ha
  refine ContMDiffMap.ext fun x ↦ ?_
  let e := achart (Fin 0 → ℂ) x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have h := metricTrace_apply hw a e (e.val.map_source hx)
  rw [e.val.left_inv hx, Matrix.trace, Finset.sum_of_isEmpty] at h
  exact Complex.ofReal_injective (h.trans Complex.ofReal_zero.symm)

end KAWA

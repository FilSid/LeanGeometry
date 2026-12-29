module

public import LeanGeometry.Geometry.Complex.ExactForms
public import LeanGeometry.Geometry.Kahler.RicciContraction
import LeanGeometry.Geometry.Kahler.Stokes
import LeanGeometry.Geometry.Kahler.Pluriharmonic

/-! # Constant scalar curvature on the compact shrinking factor

The trace of the soliton equation forces the complex Laplacian to be
constant. Stokes first gives zero integral for this trace and then
annihilates the exact primitive form, including in dimension zero.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯} {a c : ℝ}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The trace of an exact real (1,1)-form on a compact Kähler manifold
vanishes if it is constant. The empty manifold is allowed. -/
theorem metricTrace_eq_zero_of_constant_of_exact (hw : IsKahler w)
    {b : ↥(closedForms n X)} (he : IsExactForm b) (hc : ∀ x, metricTrace hw b x = c) :
    metricTrace hw b = 0 := by
  refine ContMDiffMap.ext fun x ↦ ?_
  let : Nonempty X := ⟨x⟩
  let μ := riemannianVolumeMeasure (realEuclideanModel n) X (realMetric hw)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have h : (∫ y, metricTrace hw b y ∂μ) = 0 := integral_metricTrace_exact hw he
  simp only [hc, integral_const, smul_eq_mul] at h
  exact (hc x).trans ((mul_eq_zero.mp h).resolve_left (measureReal_univ_pos (μ := μ)).ne')

/-- On a compact Kähler manifold the soliton form equation with constant
scalar curvature implies the Einstein equation at the same scale and a
constant potential on each component. No Ricci sign is needed. -/
theorem einstein_of_constant_scalar (hw : IsKahler w)
    (he : ricciForm w hw + ddC n X f = a • w) (hc : ∀ x, scalarCurvature w hw x = c) :
    ricciForm w hw = a • w ∧ ∀ x, ∃ b : ℝ, ∀ y ∈ connectedComponent x, f y = b := by
  have ht (x : X) : complexLaplacian hw f x = a * n - c := by
    have h := congrArg (metricTrace hw) he
    rw [map_add, map_smul] at h
    have hx : scalarCurvature w hw x + complexLaplacian hw f x = a * metricTrace hw w x :=
      congrArg (fun u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯ ↦ u x) h
    rw [hc x, metricTrace_self hw x] at hx
    exact eq_sub_of_add_eq' hx
  have hzero := metricTrace_eq_zero_of_constant_of_exact hw (isExactForm_ddC f) ht
  have hd := exact_primitive_eq_zero hw (isExactForm_ddC f) hzero
  rw [hd, add_zero] at he
  exact ⟨he, constant_on_component_of_ddC_zero f hd⟩

end LeanGeometry.Kahler

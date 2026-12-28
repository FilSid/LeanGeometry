module

public import LeanGeometry.Bridges.Kahler.MixedProjectionNull
import LeanGeometry.Bridges.Kahler.MixedStokes
import LeanGeometry.Geometry.Kahler.ProjectedSupport
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Positivity of the potential current on projection tests

First move the Hessian of a compactly supported regular test to the
potential. Its Levi form is the positive metric. Projection cutoffs
preserve the sign and contribute no derivative terms, so dominated
convergence gives positivity even when the test support meets singularities.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms (n + 1) X)}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "J" => realEuclideanModel (n + 1)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- A nonnegative scalar test supported over a compact ambient set
pairs nonnegatively with the Hessian of the potential. -/
theorem integral_projection_test_nonneg (hw : IsPositiveForm w)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {j : X → Y} (hj : IsInducing j)
    (u : Y → Fin n → ℂ) (hu : Continuous u)
    (ha : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((u ∘ j) ∘ e.val.symm) z)
    (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0)
    (hz : ∀ z, z ∉ range j → MvPolynomial.eval (u z) P = 0)
    (f : FunR) (hf : ddC _ X f = w) (t : FunR) (ht : ∀ x, 0 ≤ t x)
    {K : Set Y} (hK : IsCompact K) (hs : tsupport t ⊆ j ⁻¹' K) :
    let B := fun i ↦ ddC _ X (smoothProjectionSq (u ∘ j) ha i)
    let D := mixedDensity w (Fin.cons (ddC _ X t) B)
    Integrable (fun x ↦ f x * D x) μ(w,hw) →
      0 ≤ ∫ x, f x * D x ∂μ(w,hw) := by
  intro B D hi
  let q := projectionCutoff (u ∘ j) ha P
  have hb := projectionCutoff_bounds (u ∘ j) ha P
  have hB (i) (e : Chart (n + 1) X) z (hz' : z ∈ e.val.target) :
      (metricMatrix (B i) e z).PosSemidef :=
    posSemidef_metricMatrix_ddC_sq (u ∘ j) i _ (smoothProjectionSq_apply _ ha i)
      e hz' ((ha e z hz').of_le (by simp))
  have hn : ∀ x, 0 ≤ mixedDensity w (Fin.cons w B) x := by
    apply hw.mixedDensity_nonneg
    intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rw [Fin.cons_zero]
      exact fun e z hz' ↦ (hw.posDef e hz').posSemidef
    rw [Fin.cons_succ]
    exact hB k
  have hcut (k : ℕ) : 0 ≤ ∫ x, q k x * (f x * D x) ∂μ(w,hw) := by
    have hc : HasCompactSupport (q k * t) :=
      hasCompactSupport_projection hj hK (t := t) (fun _ hx ↦ hs (subset_tsupport _ hx)) hu P hz k
    have h := hw.integral_mixedDensity_ddC_comm B hB (q k * t) f hc
    rw [hf] at h
    have he : (fun x ↦ q k x * (f x * D x)) = fun x ↦
        f x * mixedDensity w (Fin.cons (ddC _ X (q k * t)) B) x := by
      funext x
      rw [mixedDensity_projectionCutoff w (u ∘ j) ha P t k x]
      exact mul_left_comm _ _ _
    rw [he, ← h]
    exact integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (hb k x).1 (ht x)) (hn x)
  have hlim : Tendsto (fun k ↦ ∫ x, q k x * (f x * D x) ∂μ(w,hw)) atTop
      (𝓝 (∫ x, f x * D x ∂μ(w,hw))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x * D x‖)
      (fun k ↦ (q k).contMDiff.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      hi.norm ?_ ?_
    · intro k
      filter_upwards with x
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hb k x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb k x).2
    filter_upwards [hw.ae_tendsto_projectionCutoff (ddC _ X t) (u ∘ j) ha P hP] with x hx
    by_cases hD : D x = 0
    · simp only [hD, mul_zero]
      exact tendsto_const_nhds
    simpa only [one_mul] using (hx hD).mul_const (f x * D x)
  exact ge_of_tendsto' hlim hcut

end LeanGeometry.Kahler.IsPositiveForm

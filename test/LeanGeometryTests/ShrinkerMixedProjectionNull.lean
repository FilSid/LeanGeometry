module

import LeanGeometry.Bridges.Kahler.MixedProjectionNull
import Mathlib.Util.AssertNoSorry

/-! # The short projection supplies the convergence for a mixed current test -/

open LeanGeometry.Kahler KAWA MeasureTheory Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms (n + 1) X)}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel (n + 1)) (M := X) (realMetricOfPositive a h)

example (hw : IsPositiveForm w) (u : X → W)
    (hu : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0) (t : FunR) :
    let D := fun g : FunR ↦ mixedDensity w (Fin.cons (ddC _ X g)
      (fun i ↦ ddC _ X (smoothProjectionSq u hu i)))
    ∀ᵐ x ∂μ(w,hw), Tendsto (fun k ↦ D (projectionCutoff u hu P k * t) x)
      atTop (𝓝 (D t x)) := by
  intro D
  filter_upwards [hw.ae_tendsto_projectionCutoff (ddC _ X t) u hu P hP] with x hx
  have he (k : ℕ) : D (projectionCutoff u hu P k * t) x =
      projectionCutoff u hu P k x * D t x := mixedDensity_projectionCutoff w u hu P t k x
  simp_rw [he]
  by_cases hz : D t x = 0
  · simp only [hz, mul_zero]
    exact tendsto_const_nhds
  simpa only [one_mul] using (hx hz).mul_const (D t x)

assert_no_sorry LeanGeometry.Kahler.mixedDensity_projectionCutoff
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ae_mixedDensity_zero_of_eval_eq_zero
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ae_tendsto_projectionCutoff

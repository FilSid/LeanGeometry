module

import LeanGeometry.Bridges.Kahler.ProjectionPositive
import Mathlib.Util.AssertNoSorry

/-! # Positivity on a nonnegative restricted ambient test -/

open LeanGeometry.Kahler KAWA MeasureTheory Set Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms (n + 1) X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel (n + 1)) (M := X) (realMetricOfPositive a h)

example (hw : IsPositiveForm w) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {j : X → Y} (hj : IsInducing j) (u : Y → Fin n → ℂ) (hu : Continuous u)
    (ha : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((u ∘ j) ∘ e.val.symm) z)
    (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0)
    (hz : ∀ z, z ∉ range j → MvPolynomial.eval (u z) P = 0)
    (f : FunR) (hf : ddC _ X f = w)
    (η : Y → ℝ) (hη : HasCompactSupport η) (hn : ∀ y, 0 ≤ η y)
    (t : FunR) (ht : ∀ x, t x = η (j x)) :
    let B := fun i ↦ ddC _ X (smoothProjectionSq (u ∘ j) ha i)
    let D := mixedDensity w (Fin.cons (ddC _ X t) B)
    Integrable (fun x ↦ f x * D x) μ(w,hw) →
      0 ≤ ∫ x, f x * D x ∂μ(w,hw) := by
  refine hw.integral_projection_test_nonneg hj u hu ha P hP hz f hf t
    (fun x ↦ (hn (j x)).trans_eq (ht x).symm) hη.isCompact ?_
  rw [show (t : X → ℝ) = η ∘ j from funext ht]
  exact tsupport_comp_subset_preimage _ hj.continuous

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_projection_test_nonneg

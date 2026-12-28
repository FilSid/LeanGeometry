module

import LeanGeometry.Bridges.Kahler.AmbientRemoval
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set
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

example (hw : IsPositiveForm w)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {j : X → Y} (hj : Topology.IsInducing j)
    (u : Y → Fin n → ℂ) (hu : Continuous u)
    (ha : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((u ∘ j) ∘ e.val.symm) z)
    (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0)
    (hz : ∀ z, z ∉ range j → MvPolynomial.eval (u z) P = 0)
    (f : FunR) (hf : ddC _ X f = w) {F : Y → ℝ} (hF : Continuous F)
    (he : ∀ x, F (j x) = f x) {U : Set Y} (hU : IsOpen U)
    (ψ : X → ℝ) (hm : letI : MeasurableSpace X := borel X
      AEStronglyMeasurable ψ (μ(w,hw).restrict (j ⁻¹' U)))
    {M : ℝ} (hb : ∀ x, j x ∈ U → |ψ x| ≤ M)
    (t : FunR) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U) (ht : tsupport t ⊆ j ⁻¹' K) :
    let B := fun i ↦ ddC _ X (smoothProjectionSq (u ∘ j) ha i)
    let D := mixedDensity w (Fin.cons (ddC _ X t) B)
    (∀ y ∈ K, IntegrableAtFilter D (comap j (𝓝 y)) μ(w,hw)) →
    (∀ p : FunR, HasCompactSupport p → tsupport p ⊆ j ⁻¹' U →
      (∫ x, ψ x * mixedDensity w (Fin.cons (ddC _ X p) B) x ∂μ(w,hw)) =
        ∫ x, p x * mixedDensity w (Fin.cons w B) x ∂μ(w,hw)) →
    Integrable (fun x ↦ f x * D x) μ(w,hw) ∧
    Integrable (fun x ↦ ψ x * D x) μ(w,hw) ∧
    (∫ x, f x * D x ∂μ(w,hw)) = ∫ x, ψ x * D x ∂μ(w,hw) := by
  exact hw.integral_eq_of_ambient_support hj u hu ha P hP hz f hf hF he hU ψ hm hb t hK hKU ht

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_eq_of_ambient_support

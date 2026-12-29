module

import LeanGeometry.Bridges.Kahler.EquivariantVolume
import Mathlib.Util.AssertNoSorry

/-! # Removing the compact support from the tilted volume identity -/

open LeanGeometry.Kahler KAWA MeasureTheory Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (b : ↥(closedForms n X))
    (H D p F : FunR) {u v M K : ℝ} (hv : 0 ≤ v) (hK : 0 ≤ K)
    (hF : ∀ R : ℝ, IsCompact {x | F x ≤ R}) (hF₀ : ∀ x, 0 ≤ F x)
    (hi₀ : Integrable (fun x ↦ Real.exp (-u * F x))
      (riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive w hw)))
    (hi₁ : Integrable (fun x ↦ F x * Real.exp (-u * F x))
      (riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive w hw)))
    (hp : ∀ t ∈ Icc 0 v, IsPositiveForm (b + t • ddC n X p))
    (hh : ∀ t (ht : t ∈ Icc 0 v) x, (hp t ht).gradientPair (H + t • D) p x = 2 * D x)
    (hf : ∀ t ∈ Icc 0 v, ∀ x, u * F x ≤ H x + t * D x)
    (hd : ∀ t ∈ Icc 0 v, ∀ x, mixedDensity w (fun _ ↦ b + t • ddC n X p) x ≤ M)
    (hg : ∀ t (ht : t ∈ Icc 0 v) x, |(hp t ht).gradientPair F p x| ≤ K * F x) :
    let S (s : ℝ) (x : X) := Real.exp (-(H x + s * D x)) *
      mixedDensity w (fun _ ↦ b + s • ddC n X p) x
    let μ := riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive w hw)
    (∫ x, S v x ∂μ) = ∫ x, S 0 x ∂μ :=
  hw.integral_tilted_volume_eq b H D p F hv hK hF hF₀ hi₀ hi₁ hp hh hf hd hg

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_tilted_volume_eq

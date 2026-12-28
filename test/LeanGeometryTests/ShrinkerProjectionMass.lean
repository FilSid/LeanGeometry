module

import LeanGeometry.Bridges.Kahler.ProjectionMass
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
    {Y : Type*} [TopologicalSpace Y] {j : X → Y} (hj : Topology.IsInducing j) {y : Y}
    (u : Y → Fin n → ℂ) (hu : Continuous u)
    (ha : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((u ∘ j) ∘ e.val.symm) z)
    (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0)
    (hz : ∀ z, z ∉ range j → MvPolynomial.eval (u z) P = 0)
    (ζ : Y → ℝ) (hζ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (ζ ∘ j))
    (hk : IsCompact (tsupport ζ)) (hζ₁ : ∀ᶠ z in 𝓝 y, ζ z = 1)
    (ρ : (Fin n → ℂ) → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ z, 0 ≤ ρ z)
    (hρ₁ : ∀ᶠ z in 𝓝 y, ρ (u z) = 1) {C : Set X} (hC : IsCompact C)
    (hs : ∀ x, x ∉ C → ρ (u (j x)) ≠ 0 →
      (∀ᶠ z in 𝓝 (j x), ζ z = 1) ∨ (∀ᶠ z in 𝓝 (j x), ζ z = 0))
    (t : FunR) (ht : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      (metricMatrix (ddC _ X t) e z).PosSemidef) :
    IntegrableAtFilter (mixedDensity w
      (Fin.cons (ddC _ X t) (fun i ↦ ddC _ X (smoothProjectionSq (u ∘ j) ha i))))
      (comap j (𝓝 y)) μ(w,hw) := by
  exact hw.integrableAtFilter_projection hj u hu ha P hP hz ζ hζ hk hζ₁ ρ hρ hρ₀ hρ₁ hC hs t ht

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integrableAtFilter_projection

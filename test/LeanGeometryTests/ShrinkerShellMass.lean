module

import LeanGeometry.Bridges.Kahler.ShellMass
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
    {d : ℕ} (p : Y → Fin d → ℂ) (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (u : Y → Fin n → ℂ) (hu : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((u ∘ j) ∘ e.val.symm) z)
    (hs : ∃ (v : Y → Fin n → ℂ) (t : ℝ), 0 < t ∧ ∀ r : Fin n → Fin 3,
      HasProjectionShell p j y (fun z i ↦ v z i + ((t : ℂ) * ![1,-1,0] (r i)) * u z i))
    (f : FunR) (hf : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      (metricMatrix (ddC _ X f) e z).PosSemidef) :
    IntegrableAtFilter (mixedDensity w
      (Fin.cons (ddC _ X f) (fun i ↦ ddC _ X (smoothProjectionSq (u ∘ j) hu i))))
      (comap j (𝓝 y)) μ(w,hw) := by
  exact hw.integrableAtFilter_of_projection_shells hj p hp u hu hs f hf

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integrableAtFilter_of_projection_shells

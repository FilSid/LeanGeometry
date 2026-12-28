module

import LeanGeometry.Bridges.Kahler.MixedMass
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
    (B : Fin n → ↥(closedForms (n + 1) X))
    (hB : ∀ i (e : Chart (n + 1) X) z, z ∈ e.val.target → (metricMatrix (B i) e z).PosSemidef)
    (t : FunR) {C : Set X} (hC : IsCompact C)
    (hp : ∀ x, x ∉ C → 0 ≤ mixedDensity w (Fin.cons (ddC _ X t) B) x)
    (q : ℕ → FunR) (hq : ∀ k x, q k x ∈ Icc (0 : ℝ) 1)
    (hc : ∀ k, HasCompactSupport (q k * t))
    (hd : ∀ k x, mixedDensity w (Fin.cons (ddC _ X (q k * t)) B) x =
      q k x * mixedDensity w (Fin.cons (ddC _ X t) B) x)
    (hl : ∀ᵐ x ∂μ(w,hw), mixedDensity w (Fin.cons (ddC _ X t) B) x ≠ 0 →
      Tendsto (fun k ↦ q k x) atTop (𝓝 1)) :
    Integrable (mixedDensity w (Fin.cons (ddC _ X t) B)) μ(w,hw) := by
  exact hw.integrable_mixedDensity_of_cutoff B hB t hC hp q hq hc hd hl

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integrable_mixedDensity_of_cutoff

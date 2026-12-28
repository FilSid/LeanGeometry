module

import LeanGeometry.Bridges.Kahler.MixedRemoval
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
    (f : FunR) (hf : ddC _ X f = w) (ψ : X → ℝ) {U : Set X}
    (hψ : ∀ p : FunR, HasCompactSupport p → tsupport p ⊆ U →
      (∫ x, ψ x * mixedDensity w (Fin.cons (ddC _ X p) B) x ∂μ(w,hw)) =
        ∫ x, p x * mixedDensity w (Fin.cons w B) x ∂μ(w,hw))
    (t : FunR) (ht : tsupport t ⊆ U)
    (hi : Integrable (fun x ↦ f x * mixedDensity w (Fin.cons (ddC _ X t) B) x) μ(w,hw))
    (hi' : Integrable (fun x ↦ ψ x * mixedDensity w (Fin.cons (ddC _ X t) B) x) μ(w,hw))
    (q : ℕ → FunR) (hq : ∀ k x, q k x ∈ Icc (0 : ℝ) 1)
    (hc : ∀ k, HasCompactSupport (q k * t))
    (hd : ∀ k x, mixedDensity w (Fin.cons (ddC _ X (q k * t)) B) x =
      q k x * mixedDensity w (Fin.cons (ddC _ X t) B) x)
    (hl : ∀ᵐ x ∂μ(w,hw), mixedDensity w (Fin.cons (ddC _ X t) B) x ≠ 0 →
      Tendsto (fun k ↦ q k x) atTop (𝓝 1)) :
    (∫ x, f x * mixedDensity w (Fin.cons (ddC _ X t) B) x ∂μ(w,hw)) =
      ∫ x, ψ x * mixedDensity w (Fin.cons (ddC _ X t) B) x ∂μ(w,hw) := by
  exact hw.integral_eq_of_mixed_cutoff B hB f hf ψ hψ t ht hi hi' q hq hc hd hl

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_eq_of_mixed_cutoff

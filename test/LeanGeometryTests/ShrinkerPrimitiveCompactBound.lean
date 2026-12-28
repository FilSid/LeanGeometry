module

import LeanGeometry.Bridges.Kahler.PrimitiveCompactBound
import Mathlib.Util.AssertNoSorry

/-! # The first residual trace bounds the full volume error on compact sets -/

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    {ι : Type*} (ε : ι → ℝ) (hε : ∀ j, 0 < ε j)
    (A : ι → ↥(closedForms n X)) (hA : ∀ j, IsPositiveForm (A j))
    (β : X → Matrix (Fin d) (Fin d) ℂ) (hβ : ∀ x, (β x).PosSemidef)
    (hdom : ∀ j, ∀ᵐ x ∂μ(w,hw), ∃ (e : Chart n X) (z : V(n)),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
      (metricMatrix (A j) e z - Rᴴ * β x * R).PosSemidef)
    {K : Set X} (hK : IsCompact K)
    (W : ↥(closedForms n X)) (hW : IsPositiveForm W)
    (hupper : ∀ j (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K →
      (metricMatrix W e z - metricMatrix (A j) e z).PosSemidef) :
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let V₀ := fun j x ↦ (ε j ^ r)⁻¹ * horizontalMixedDensity w Q (A j) T x
    let m := fun j x ↦ (ε j ^ r)⁻¹ * horizontalMixedDensity w Q (A j) S x -
      V₀ j x * (β x).trace.re
    let a := fun j x ↦ (ε j ^ r)⁻¹ * mixedDensity w (fun _ ↦ A j) x -
      V₀ j x * (β x).det.re
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j, ∀ᵐ x ∂μ(w,hw), x ∈ K →
      0 ≤ a j x ∧ a j x ≤ L * m j x :=
  IsPositiveForm.exists_volume_bound_on_compact hw σ hd S T hS hT u hu hs ε hε A hA β hβ hdom hK W hW hupper

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_volume_bound_on_compact

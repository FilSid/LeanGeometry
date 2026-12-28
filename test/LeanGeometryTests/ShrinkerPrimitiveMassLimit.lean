module

import LeanGeometry.Bridges.Kahler.PrimitiveMassLimit
import Mathlib.Util.AssertNoSorry

/-! # Vanishing local mass under almost everywhere domination -/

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

example (hw : IsPositiveForm w) [Nonempty X]
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    (B : Opens E) (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact ((q ∘ u) ⁻¹' K))
    (hrange : ∀ x, q (u x) ∈ B) (hconn : IsConnected (B : Set E))
    (hfin : MeasureTheory.volume (B : Set E) < ⊤)
    (b : E → ℝ) (β : E → Matrix (Fin d) (Fin d) ℂ)
    (hb : ContinuousOn b B) (hβ₀ : ∀ y ∈ B, (β y).PosSemidef)
    (hβ : ∀ v : V(d), let L := fun x ↦ 2 * (star v ⬝ᵥ (β x *ᵥ v)).re
      LocallyIntegrableOn L B MeasureTheory.volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ x, weakLevi η (q v) x * b x) = ∫ x, η x * L x)
    {ι : Type*} {l : Filter ι} (ε : ι → ℝ) (hε : ∀ j, 0 < ε j) (ht : Tendsto ε l (𝓝 0))
    (p : ι → FunR) (hp : ∀ j, IsPositiveForm (ε j • w + ddC n X (p j)))
    (hU : TendstoLocallyUniformly (fun j x ↦ p j x) (b ∘ q ∘ u) l)
    (hdom : ∀ j, ∀ᵐ x ∂μ(w,hw), ∃ (e : Chart n X) (z : V(n)),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
      (metricMatrix (ε j • w + ddC n X (p j)) e z - Rᴴ * β (q (u x)) * R).PosSemidef) :
    let π := q ∘ u
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let A := fun j ↦ ε j • w + ddC n X (p j)
    let W := fun j x ↦ (ε j ^ r)⁻¹ * horizontalMixedDensity w Q (A j) T x
    let m := fun j x ↦ (ε j ^ r)⁻¹ * horizontalMixedDensity w Q (A j) S x -
      W j x * (β (π x)).trace.re
    ∃ c : ℝ, 0 < c ∧
      (letI : MeasurableSpace X := borel X
       ∀ j, (μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (W j x))).map π =
         ENNReal.ofReal c • (MeasureTheory.volume.restrict (B : Set E))) ∧
      (∀ j, ∀ᵐ x ∂μ(w,hw), 0 ≤ m j x) ∧
      ∀ K : Set E, IsCompact K → K ⊆ B →
        Tendsto (fun j ↦ ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (m j x) ∂μ(w,hw)) l (𝓝 0) :=
  IsPositiveForm.exists_vertical_limit_of_dominance hw σ hd S T hS hT u hu hs B hproper hrange hconn hfin b β hb hβ₀ hβ ε hε ht p hp hU hdom

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_vertical_limit_of_dominance

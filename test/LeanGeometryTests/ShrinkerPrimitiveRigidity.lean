module

import LeanGeometry.Bridges.Kahler.PrimitiveRigidity
import Mathlib.Util.AssertNoSorry

/-! # Volume rigidity from concavity on a regular base chart -/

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
    (ε : ℝ → ℝ) (hε : ∀ j, 0 < ε j) (ht : Tendsto ε atTop (𝓝 0))
    (p : ℝ → FunR) (hp : ∀ j, IsPositiveForm (ε j • w + ddC n X (p j)))
    (hU : TendstoLocallyUniformly (fun j x ↦ p j x) (b ∘ q ∘ u) atTop)
    (hdom : ∀ j, ∀ᵐ x ∂μ(w,hw), ∃ (e : Chart n X) (z : V(n)),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
      (metricMatrix (ε j • w + ddC n X (p j)) e z - Rᴴ * β (q (u x)) * R).PosSemidef)
    (hupper : ∀ K : Set E, IsCompact K → K ⊆ B →
      ∃ W : ↥(closedForms n X), IsPositiveForm W ∧
        ∀ j (e : Chart n X) z, z ∈ e.val.target → q (u (e.val.symm z)) ∈ K →
          (metricMatrix W e z - metricMatrix (ε j • w + ddC n X (p j)) e z).PosSemidef)
    (hε₀ : ε 0 = 1) (hp₀ : ε 0 • w + ddC n X (p 0) = w)
    (hdet : ∀ᵐ y ∂MeasureTheory.volume.restrict (B : Set E), 0 < (β y).det.re)
    (f : ℝ → E → ℝ)
    (hf : ∀ s ≥ 0, AEMeasurable (f s) (MeasureTheory.volume.restrict (B : Set E)))
    (hlog : ∀ᵐ y ∂MeasureTheory.volume.restrict (B : Set E),
      ConcaveOn ℝ (Ici 0) (fun s ↦ Real.log (f s y)))
    (hvol : letI : MeasurableSpace X := borel X
            ∀ s ≥ 0, ENNReal.ofReal ((ε s ^ r)⁻¹) •
                μ(ε s • w + ddC n X (p s),hp s).map (q ∘ u) =
              (MeasureTheory.volume.restrict (B : Set E)).withDensity
                (fun y ↦ ENNReal.ofReal (f s y))) :
    let π := q ∘ u
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let ρ := MeasureTheory.volume.restrict (B : Set E)
    (∃ c : ℝ, 0 < c ∧
      (letI : MeasurableSpace X := borel X
       (μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (horizontalMixedDensity w Q w T x))).map π =
         ENNReal.ofReal c • ρ) ∧
      (letI : MeasurableSpace X := borel X
       ∀ s ≥ 0, ENNReal.ofReal ((ε s ^ r)⁻¹) • μ(ε s • w + ddC n X (p s),hp s).map π =
         ρ.withDensity (fun y ↦ ENNReal.ofReal (c * (β y).det.re)))) ∧
    ∀ᵐ x ∂μ(w,hw), horizontalMixedDensity w Q w T x * (β (π x)).det.re = 1 :=
  IsPositiveForm.exists_volume_saturation hw σ hd S T hS hT u hu hs B hproper hrange hconn hfin b β hb hβ₀ hβ ε hε ht p hp hU hdom hupper hε₀ hp₀ hdet f hf hlog hvol

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_volume_saturation

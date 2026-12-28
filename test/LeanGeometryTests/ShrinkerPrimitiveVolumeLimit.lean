module

import LeanGeometry.Bridges.Kahler.PrimitiveVolumeLimit
import Mathlib.Util.AssertNoSorry

/-! # Local L¹ convergence of rescaled Riemannian volumes on the regular base -/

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
      (metricMatrix (ε j • w + ddC n X (p j)) e z - Rᴴ * β (q (u x)) * R).PosSemidef)
    (hupper : ∀ K : Set E, IsCompact K → K ⊆ B →
      ∃ W : ↥(closedForms n X), IsPositiveForm W ∧
        ∀ j (e : Chart n X) z, z ∈ e.val.target → q (u (e.val.symm z)) ∈ K →
          (metricMatrix W e z - metricMatrix (ε j • w + ddC n X (p j)) e z).PosSemidef) :
    let π := q ∘ u
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let A := fun j ↦ ε j • w + ddC n X (p j)
    let V₀ := fun j x ↦ (ε j ^ r)⁻¹ * horizontalMixedDensity w Q (A j) T x
    let ρ := MeasureTheory.volume.restrict (B : Set E)
    ∃ c : ℝ, 0 < c ∧
      (letI : MeasurableSpace X := borel X
       ∀ j, (μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (V₀ j x))).map π = ENNReal.ofReal c • ρ) ∧
      ∃ f : ι → E → ℝ,
        (∀ j, Measurable (f j) ∧ (∀ y, 0 ≤ f j y) ∧ LocallyIntegrableOn (f j) B ρ ∧
          (letI : MeasurableSpace X := borel X
           ENNReal.ofReal ((ε j ^ r)⁻¹) • (μ(A j,hp j)).map π =
             ρ.withDensity (fun y ↦ ENNReal.ofReal (f j y)))) ∧
        (∀ j, ∀ᵐ y ∂ρ, c * (β y).det.re ≤ f j y) ∧
        ∀ K : Set E, IsCompact K → K ⊆ B →
          Tendsto (fun j ↦ eLpNorm (f j - (fun y ↦ c * (β y).det.re)) 1 (ρ.restrict K))
            l (𝓝 0) :=
  IsPositiveForm.exists_volume_density_limit hw σ hd S T hS hT u hu hs B hproper hrange hconn hfin b β hb hβ₀ hβ ε hε ht p hp hU hdom hupper

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_volume_density_limit

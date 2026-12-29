module

import LeanGeometry.Bridges.Kahler.DirectFamilyLocal
import Mathlib.Util.AssertNoSorry

/-! # Weighted pushforward in a single trivializing chart -/

open KAWA LeanGeometry.Kahler MeasureTheory Filter Function IsManifold Set
open scoped ContDiff Manifold Topology ENNReal

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n d r : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N]
    [IsManifold I(n) ω X] [IsManifold I(r) ω N]
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (T : OpenPartialHomeomorph (V(d) × N) X)
    {s : Set V(d)} (hs : T.source = s ×ˢ univ)
    (hT : ContMDiffOn (I(d).prod I(r)) I(n) ω T T.source)
    (hR : ContMDiffOn I(n) (I(d).prod I(r)) ω T.symm T.target)
    (Θ : PositiveVolume n X) (Ω : V(d) → PositiveVolume r N)

variable (e : Chart r N) (hΩ : ∀ y ∈ s, ∀ (e : Chart r N) v, v ∈ e.val.target →
    (Ω y).density e v = Θ.atlasDensity (directFamilyChart P T e) (T (y,e.val.symm v)))

variable [T2Space N] [SigmaCompactSpace N] {b : ↥(closedForms r N)}
    (hb : IsPositiveForm b)
    [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)} (hw : IsPositiveForm w)

example
    (Z : X → V(d)) (hZ : @Measurable X V(d) (borel X) _ Z)
    (hbase : ∀ x ∈ T.target, (T.symm x).1 = Z x) (x₀ : X)
    {k : ℝ} (hk : 0 < k)
    (hmap : (volume : Measure E(n)).map (euclideanSplit P) =
      ENNReal.ofReal k • ((volume : Measure E(d)).prod (volume : Measure E(r))))
    (S : Set X) (hS : @MeasurableSet X (borel X) S)
    (hSe : S ⊆ (directFamilyChart P T e).source)
    (ρ : X → ℝ≥0∞) (hρ : @Measurable X ℝ≥0∞ (borel X) _ ρ) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace N := borel N
    let J := (euclideanModelEquiv d).symm
    let D := (J ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (k * 2 ^ n / 2 ^ r) *
      ∫⁻ x, (S.indicator ρ) (T (J y,x)) ∂hb.measureOfVolume (Ω (J y)))
    Measurable D ∧ (((hw.measureOfVolume Θ).withDensity ρ).restrict S).map
      (euclideanModelEquiv d ∘ Z) = (volume : Measure E(d)).withDensity D :=
  directFamily_map_chart P T hs hT hR Θ Ω e hΩ hb hw Z hZ hbase x₀ hk hmap S hS hSe ρ hρ

assert_no_sorry LeanGeometry.Kahler.directFamily_map_chart

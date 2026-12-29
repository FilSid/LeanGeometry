module

import LeanGeometry.Bridges.Kahler.DirectFamilyIntegral
import Mathlib.Util.AssertNoSorry

/-! # Local holomorphic families integrate arbitrary weights -/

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
    (Θ : PositiveVolume n X)

variable [T2Space N] [SigmaCompactSpace N] {b : ↥(closedForms r N)}
    (hb : IsPositiveForm b)
    [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    (Z : X → V(d)) (hZ : @Measurable X V(d) (borel X) _ Z)
    (hbase : ∀ x ∈ T.target, (T.symm x).1 = Z x)
    {k : ℝ} (hk : 0 < k)
    (hmap : (volume : Measure E(n)).map (euclideanSplit P) =
      ENNReal.ofReal k • ((volume : Measure E(d)).prod (volume : Measure E(r))))

example :
    ∃ Ω : V(d) → PositiveVolume r N,
      (∀ y ∈ s, ∀ (e : Chart r N) (v : V(r)), v ∈ e.val.target →
        ∀ q : Chart n X, T (y,e.val.symm v) ∈ q.val.source →
          let F := fun p : V(d) × V(r) ↦ q.val (T (p.1,e.val.symm p.2))
          ContDiffAt ℂ ω F (y,v) ∧
            (Ω y).density e v =
              Complex.normSq (fderiv ℂ (F ∘ P) (P.symm (y,v))).toLinearMap.det *
                Θ.density q (F (y,v))) ∧
      ∀ ρ : X → ℝ≥0∞, @Measurable X ℝ≥0∞ (borel X) _ ρ →
        letI : MeasurableSpace X := borel X
        letI : MeasurableSpace N := borel N
        let J := (euclideanModelEquiv d).symm
        let D := (J ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (k * 2 ^ n / 2 ^ r) *
          ∫⁻ x, ρ (T (J y,x)) ∂hb.measureOfVolume (Ω (J y)))
        Measurable D ∧ (((hw.measureOfVolume Θ).withDensity ρ).restrict T.target).map
          (euclideanModelEquiv d ∘ Z) = (volume : Measure E(d)).withDensity D :=
  exists_directFamily_of_trivialization P T hs hT hR Θ hb hw Z hZ hbase hk hmap

assert_no_sorry LeanGeometry.Kahler.exists_directFamily_of_trivialization

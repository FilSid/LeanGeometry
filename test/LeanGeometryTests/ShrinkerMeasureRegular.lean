module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureRegular
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Filter Function MeasureTheory IsManifold TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal
attribute [local instance] realEuclideanModel_manifold
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    {π : X → Y} {i : Y → V(m)}

example
    (hs : IsKahlerRicciShrinker w φ a) (hπ : IsProperMap π) (honto : Surjective π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hC : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y}))
    (g : OpenPartialHomeomorph Y V(d)) (B : Opens E(d)) (U : Opens X)
    [Nonempty U] [SigmaCompactSpace U]
    (hB : ∀ y ∈ B, let v := (euclideanModelEquiv d).symm y
      v ∈ g.target ∧ g.symm v ∈ regularValues n d π i ∧ IsEmbeddedChartAt i g (g.symm v))
    (hU : ∀ x, x ∈ U ↔ π x ∈ g.source ∧ euclideanModelEquiv d (g (π x)) ∈ B)
    (T : Finset (Fin n)) (hT : T.card = d)
    (hu : ∀ (j : Chart n U) z, z ∈ j.val.target →
      ContDiffAt ℂ ω ((fun x : U ↦ g (π x.val)) ∘ j.val.symm) z)
    {c : ℝ} (hc : 0 < c)
    (hmix : letI : MeasurableSpace U := borel U
      let u := fun x : U ↦ g (π x.val)
      let W := restrictClosed w U
      let Q := ∑ j, ddC n U (smoothProjectionSq u hu j)
      let μ₀ := riemannianVolumeMeasure (I := realEuclideanModel n) (M := U)
        (realMetricOfPositive W (positive_restrictClosed hs.positive U))
      (μ₀.withDensity (fun x ↦ ENNReal.ofReal (horizontalMixedDensity W Q W T x))).map
        (euclideanModelEquiv d ∘ u) = ENNReal.ofReal c • volume.restrict (B : Set E(d))) :
    ∃ V_F : ℝ, 0 < V_F ∧ c = 2 ^ d * V_F ∧ ∀ y ∈ B,
      let v := (euclideanModelEquiv d).symm y
      let F := {x : U // g (π x.val) = v}
      Set.range (fun x : F ↦ x.val.val) = π ⁻¹' {g.symm v} ∧
      ∃ (atlas : ChartedSpace V(n - d) F) (hK : CompactSpace F), letI := atlas
        letI := hK
        ∃ hF : IsManifold I(n - d) ω F, letI := hF
          ConnectedSpace F ∧ ∃ (b : ↥(closedForms (n - d) F)) (hb : IsPositiveForm b),
            (∀ (e : Chart (n - d) F) (j : Chart n U) t,
              t ∈ e.val.target → (e.val.symm t).val ∈ j.val.source →
              ContDiffAt ℂ ω (fun z ↦ j.val (e.val.symm z).val) t ∧
              Injective (fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t) ∧
              ∀ u s, b.val e t ![u,s] =
                (restrictClosed w U).val j (j.val (e.val.symm t).val)
                  ![fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t u,
                    fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t s]) ∧
            (hb.measureOfVolume hb.volume) univ = ENNReal.ofReal V_F :=
  hs.exists_fiber_volume_of_regular_mixed_measure hπ honto hh hC g B U hB hU T hT hu hc hmix

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_fiber_volume_of_regular_mixed_measure

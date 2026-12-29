module

import LeanGeometry.Bridges.Kahler.DirectImage
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex Set MeasureTheory
open scoped Manifold ContDiff ENNReal

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

variable {n d r : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N]
    [IsManifold I(n) ω X] [IsManifold I(r) ω N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N] {b : ↥(closedForms r N)}
    {s : Set V(d)}

example (hb : IsPositiveForm b)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (Θ : PositiveVolume n X)
    (T : V(d) × N → X) (Ω : V(d) → PositiveVolume r N)
    (hs : IsOpen s) (hc : ∀ y ∈ s, ∀ x, ContinuousAt T (y,x))
    (hΩ : ∀ y ∈ s, ∀ (e : Chart r N) (v : V(r)), v ∈ e.val.target →
      ∀ q : Chart n X, T (y,e.val.symm v) ∈ q.val.source →
        let F := fun p : V(d) × V(r) ↦ q.val (T (p.1,e.val.symm p.2))
        ContDiffAt ℂ ω F (y,v) ∧
          (Ω y).density e v =
            normSq (fderiv ℂ (F ∘ P) (P.symm (y,v))).toLinearMap.det *
              Θ.density q (F (y,v)))
    (hR : ∀ y ∈ s, ∀ x (q : Chart n X), T (y,x) ∈ q.val.source →
      ∀ u, 0 ≤ (ricciVolume Θ).val q (q.val (T (y,x))) ![u,I • u])
    {C : ℝ} (hC : 0 < C) :
    letI : MeasurableSpace N := borel N
    let m := fun t ↦ C * (hb.measureOfVolume (Ω t)).real univ
    ContDiffOn ℝ ∞ m s ∧ ∀ t ∈ s, 0 < m t ∧
      ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) t ![v,I • v]) :=
  hb.directImageMass_curvature_of_jacobian P Θ T Ω hs hc hΩ hR hC

variable [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}

example (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (T : OpenPartialHomeomorph (V(d) × N) X)
    (hs : T.source = s ×ˢ univ)
    (hT : ContMDiffOn (I(d).prod I(r)) I(n) ω T T.source)
    (hR : ContMDiffOn I(n) (I(d).prod I(r)) ω T.symm T.target)
    (Z : X → V(d)) (hZ : @Measurable X V(d) (borel X) _ Z)
    (hbase : ∀ x ∈ T.target, (T.symm x).1 = Z x) :
    ∃ C : ℝ, 0 < C ∧ ∀ Θ : PositiveVolume n X,
      (∀ (q : Chart n X) z, z ∈ q.val.target → q.val.symm z ∈ T.target →
        ∀ u, 0 ≤ (ricciVolume Θ).val q z ![u,I • u]) →
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace N := borel N
      let J := (euclideanModelEquiv d).symm
      ∃ m : V(d) → ℝ, ContDiffOn ℝ ∞ m s ∧
        (∀ y (hy : y ∈ s),
          m y = C * (hb.measureOfVolume (directFiberVolume P T hT hR Θ y
            (fun x ↦ by rw [hs]; exact ⟨hy,trivial⟩))).real univ ∧
          0 < m y ∧ ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
        ((hw.measureOfVolume Θ).restrict T.target).map (euclideanModelEquiv d ∘ Z) =
          (volume : Measure E(d)).withDensity
            ((J ⁻¹' s).indicator (fun p ↦ ENNReal.ofReal (m (J p)))) :=
  exists_directImage_of_trivialization hw hb P T hs hT hR Z hZ hbase

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.directImageMass_curvature_of_jacobian
assert_no_sorry LeanGeometry.Kahler.exists_directImage_of_trivialization

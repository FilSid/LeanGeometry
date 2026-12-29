module

import LeanGeometry.Bridges.Kahler.DirectImageVolume
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex MeasureTheory Function Set Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

variable {d : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(d) Y]
    [IsManifold I(d) ω Y]

example (e f : Chart d Y) {q : E(d)}
    (hq : q ∈ ((euclideanChart e).symm.trans (euclideanChart f)).source) :
    let T := (euclideanChart e).symm.trans (euclideanChart f)
    DifferentiableAt ℝ T q ∧ (fderiv ℝ T q).det =
      normSq (chartJac e f ((euclideanModelEquiv d).symm q)) :=
  euclideanChart_jacobian e f hq

example
    (ν : @Measure Y (borel Y)) (m : Chart d Y → V(d) → ℝ)
    (hμ : letI : MeasurableSpace Y := borel Y
      ∀ e : Chart d Y, let a := euclideanChart e
      (ν.restrict a.source).map a = (volume.restrict a.target).withDensity
        (fun q ↦ ENNReal.ofReal (m e ((euclideanModelEquiv d).symm q))))
    (hd : ∀ e, ContDiffOn ℝ ∞ (m e) e.val.target)
    (hp : ∀ e, ∀ z ∈ e.val.target, 0 < m e z) :
    ∃ Ω : PositiveVolume d Y, ∀ e, ∀ z ∈ e.val.target,
      m e z = 2 ^ d * Ω.density e z ∧
      (ricciVolume Ω).val e z = -localDDC (Real.log ∘ m e) z :=
  exists_positiveVolume_of_chart_densities ν m hμ hd hp

example [T2Space Y] [SigmaCompactSpace Y]
    {b : ↥(closedForms d Y)} (hb : IsPositiveForm b)
    (ν : @Measure Y (borel Y)) (Ω : PositiveVolume d Y)
    (hμ : letI : MeasurableSpace Y := borel Y
      ∀ e : Chart d Y, let a := euclideanChart e
      (ν.restrict a.source).map a = (volume.restrict a.target).withDensity
        (fun q ↦ ENNReal.ofReal (2 ^ d * Ω.density e ((euclideanModelEquiv d).symm q)))) :
    hb.measureOfVolume Ω = ν :=
  measureOfVolume_eq_of_chart_densities hb ν Ω hμ

assert_no_sorry LeanGeometry.Kahler.euclideanChart_jacobian
assert_no_sorry LeanGeometry.Kahler.exists_positiveVolume_of_chart_densities
assert_no_sorry LeanGeometry.Kahler.measureOfVolume_eq_of_chart_densities

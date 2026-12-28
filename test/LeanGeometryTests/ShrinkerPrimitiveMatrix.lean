module

import LeanGeometry.Geometry.Kahler.PrimitiveMatrix
import Mathlib.Util.AssertNoSorry

/-! Entrywise limits, line infima and semidefinite bounds use one matrix. -/

open LeanGeometry.Kahler
open Filter Set KAWA Matrix Complex
open scoped Topology Manifold ContDiff ComplexOrder

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ) (e : Chart n X) (z : V) (t : ℝ) :
    rescaledMetricMatrix w Φ a e z t = (
      let q := achart V (Φ t (e.val.symm z))
      let F := q.val ∘ Φ t ∘ e.val.symm
      let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
      Real.exp (-2 * a * t) • (Jᴴ * metricMatrix w q (F z) * J)) := rfl

assert_no_sorry LeanGeometry.Kahler.rescaledMetricMatrix

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ) (e : Chart n X) (z : V) (t : ℝ) :
    (rescaledMetricMatrix w Φ a e z t).IsHermitian ∧ ∀ u v : V,
      Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v =
        2 * (star u ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).im :=
  rescaledMetricMatrix_eval w Φ a e z t

assert_no_sorry LeanGeometry.Kahler.rescaledMetricMatrix_eval

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hm : ∀ v : V,
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t) :
    let M := rescaledMetricMatrix w Φ a e z
    let A := limUnder atTop M
    Tendsto M atTop (𝓝 A) ∧ A.PosSemidef ∧ (metricMatrix w e z - A).PosSemidef ∧
      (∀ t, (M t - A).PosSemidef) ∧
      (∀ u v, Tendsto (fun t ↦ Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v)
        atTop (𝓝 (2 * (star u ⬝ᵥ (A *ᵥ v)).im))) ∧
      ∀ v, (⨅ t, Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)) =
        2 * (star v ⬝ᵥ (A *ᵥ v)).re :=
  tendsto_rescaledMetricMatrix w Φ a e hz hm

assert_no_sorry LeanGeometry.Kahler.tendsto_rescaledMetricMatrix

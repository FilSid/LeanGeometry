module

import LeanGeometry.Geometry.Kahler.PrimitiveTransport
import Mathlib.Util.AssertNoSorry

/-! The scaled pullback relation is tested both along the flow and
on overlaps of arbitrary charts. -/

open LeanGeometry.Kahler
open Filter Set KAWA Matrix Complex
open scoped Topology Manifold ContDiff

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (s : ℝ) (hq : Φ s (e.val.symm z) ∈ q.val.source) :
    let F := q.val ∘ Φ s ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    let A := fun p x ↦ limUnder atTop (rescaledMetricMatrix w Φ a p x)
    Jᴴ * A q (F z) * J = Real.exp (2 * a * s) • A e z :=
  rescaledMetricMatrix_limit_flow w Φ a hd hm e q hz s hq

assert_no_sorry LeanGeometry.Kahler.rescaledMetricMatrix_limit_flow

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hq : e.val.symm z ∈ q.val.source) :
    let F := q.val ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    let A := fun p x ↦ limUnder atTop (rescaledMetricMatrix w Φ a p x)
    A e z = Jᴴ * A q (F z) * J :=
  rescaledMetricMatrix_limit_change w Φ a hd hm e q hz hq

assert_no_sorry LeanGeometry.Kahler.rescaledMetricMatrix_limit_change

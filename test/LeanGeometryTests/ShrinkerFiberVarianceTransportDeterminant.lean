module

import LeanGeometry.Bridges.Kahler.FiberVarianceTransportDeterminant
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix Set
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) {φ : FunR} {a : ℝ} (he : hw.ricci + ddC n X φ = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (r : ℕ) (t : ℝ) (e q : Chart n X) {z : V}
    (hz : z ∈ e.val.target) (hq : Φ t (e.val.symm z) ∈ q.val.source) :
    let F := q.val ∘ Φ t ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    let s := Real.exp (-2 * a * t)
    hw.scalarTransport Φ (a * r) t (e.val.symm z) * hw.volume.density e z =
      ((s ^ r)⁻¹ * s ^ n) * (Complex.normSq J.det * hw.volume.density q (F z)) :=
  hw.scalarTransport_volume_chart he Φ hγ hreg r t e q hz hq

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.scalarTransport_volume_chart

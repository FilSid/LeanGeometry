module

import LeanGeometry.Geometry.Kahler.AmbientMixedChart
import Mathlib.Util.AssertNoSorry

/-! # Ambient density in an arbitrary chart containing the chosen point -/

open LeanGeometry.Kahler KAWA Matrix
open scoped ContDiff Manifold

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
local notation "W" => (Fin d → ℂ)
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

example (hw : IsPositiveForm w) (A : ↥(closedForms (n + 1) X)) (p : X → W)
    (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → ContDiffAt ℂ ω (p ∘ e.val.symm) z)
    (B : Fin n → Mat) (e : Chart (n + 1) X) {x : X} (hx : x ∈ e.val.source) :
    let z := e.val x
    let J := LinearMap.toMatrix' (fderiv ℂ (p ∘ e.val.symm) z).toLinearMap
    ambientMixedDensity w A p B x =
      mixedDet (Fin.cons (metricMatrix A e z) (fun i ↦ Jᴴ * B i * J)) /
        (metricMatrix w e z).det.re := by
  have h := hw.ambientMixedDensity_chart A p hp B e (e.val.map_source hx)
  rw [e.val.left_inv hx] at h
  exact h

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ambientMixedDensity_chart

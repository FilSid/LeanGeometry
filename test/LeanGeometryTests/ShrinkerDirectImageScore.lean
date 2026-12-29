module

import LeanGeometry.Bridges.Kahler.DirectImageScore
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex Set MeasureTheory
open scoped Manifold ContDiff

local notation "V(" m ")" => (Fin m → ℂ)
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(r) X]
    [IsManifold 𝓘(ℂ, V(r)) ω X] {U : Set V(d)} {y : V(d)}
variable [T2Space X] [CompactSpace X] [PreconnectedSpace X] {w : ↥(closedForms r X)}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (Ω : V(d) → PositiveVolume r X)
    (hU : IsOpen U) (hy : y ∈ U)
    (hs : ∀ t ∈ U, ∀ (e : Chart r X) z, z ∈ e.val.target →
      ContDiffAt ℝ ∞ (fun p : V(d) × V(r) ↦ Real.log ((Ω p.1).density e p.2)) (t,z))
    (hn : ∀ (e : Chart r X) z, z ∈ e.val.target →
      let g := fun p : V(n) ↦ Real.log ((Ω (P p).1).density e (P p).2)
      ∀ u, 0 ≤ -(localDDC g (P.symm (y,z)) ![u,I • u])) (v : V(d)) :
    let μ := hw.measureOfVolume (Ω y)
    let f := fun t x ↦ volumeLogRatio (Ω t) (Ω y) x
    let S := fun x ↦ holomorphicPart (fderiv ℝ (fun t ↦ f t x) y) v
    (∫ x, ‖S x - (∫ z, S z ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤
      ∫ x, -(localDDC (fun t ↦ f t x) y ![v,I • v]) / 2 ∂μ :=
  hw.variance_le_log_density_curvature P Ω hU hy hs hn v

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.variance_le_log_density_curvature

module

import LeanGeometry.Bridges.Kahler.DirectImageCurvature
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex Set MeasureTheory
open scoped Manifold ContDiff

local notation "V(" m ")" => (Fin m → ℂ)
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(r) X]
    [IsManifold 𝓘(ℂ, V(r)) ω X] [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    [Nonempty X] {w : ↥(closedForms r X)} {U : Set V(d)} {y : V(d)} {C : ℝ}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (Ω : V(d) → PositiveVolume r X)
    (hU : IsOpen U) (hy : y ∈ U)
    (hs : ∀ t ∈ U, ∀ (e : Chart r X) z, z ∈ e.val.target →
      ContDiffAt ℝ ∞ (fun p : V(d) × V(r) ↦ Real.log ((Ω p.1).density e p.2)) (t,z))
    (hn : ∀ (e : Chart r X) z, z ∈ e.val.target →
      let g := fun p : V(n) ↦ Real.log ((Ω (P p).1).density e (P p).2)
      ∀ u, 0 ≤ -(localDDC g (P.symm (y,z)) ![u,I • u]))
    (hC : 0 < C) (v : V(d)) :
    let m := fun t ↦ C * (hw.measureOfVolume (Ω t)).real univ
    0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v]) :=
  hw.directImageMass_curvature_nonneg P Ω hU hy hs hn hC v

example (hw : IsPositiveForm w)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (Ω : V(d) → PositiveVolume r X)
    (hU : IsOpen U)
    (h : ∀ (e : Chart r X) p, (P p).1 ∈ U → (P p).2 ∈ e.val.target →
      let g := fun q : V(n) ↦ Real.log ((Ω (P q).1).density e (P q).2)
      ContDiffAt ℝ ∞ g p ∧ ∀ u, 0 ≤ -(localDDC g p ![u,I • u]))
    (hC : 0 < C) :
    let m := fun t ↦ C * (hw.measureOfVolume (Ω t)).real univ
    ContDiffOn ℝ ∞ m U ∧ ∀ t ∈ U, 0 < m t ∧
      ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) t ![v,I • v]) :=
  hw.directImageMass_curvature P Ω hU h hC

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.directImageMass_curvature_nonneg
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.directImageMass_curvature

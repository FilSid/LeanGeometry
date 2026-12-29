module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureFrame
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Filter Function IsManifold Matrix
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {q : X → V(d)} {y : V(d)}
  {P : V(n) ≃L[ℂ] (V(d) × V(r))}

example (σ : Fin n ≃ Fin d ⊕ Fin r)
    (z : OpenPartialHomeomorph X V(n)) (e : OpenPartialHomeomorph {p // q p = y} V(r))
    (h : IsFiberSlice q y P z e) (g : Chart n X) {v : V(r)} (hv : v ∈ e.target)
    (hg : (e.symm v).val ∈ g.val.source)
    (hq : DifferentiableAt ℂ (q ∘ g.val.symm) (g.val (e.symm v).val)) :
    let x := (e.symm v).val
    let A := (orderedSplit σ).trans P.symm
    let D := fderiv ℂ (g.val ∘ z.symm) (z x)
    let J := LinearMap.toMatrix' (D.toLinearMap.comp A.toLinearEquiv.toLinearMap)
    let R := LinearMap.toMatrix' (fderiv ℂ (q ∘ g.val.symm) (g.val x)).toLinearMap
    let L := LinearMap.toMatrix' (fderiv ℂ (fun t ↦ g.val (e.symm t).val) v).toLinearMap
    R * J = LinearMap.toMatrix' (horizontalProjection σ).toLinearMap ∧
    (∀ i j, J i (σ.symm (.inr j)) = L i j) ∧
    Complex.normSq J.det =
      Complex.normSq (LinearMap.det A.toLinearEquiv.toLinearMap) *
      Complex.normSq (canonicalTransition z g.val x) :=
  adapted_frame_of_fiber_slice σ z e h g hv hg hq

assert_no_sorry LeanGeometry.Kahler.adapted_frame_of_fiber_slice

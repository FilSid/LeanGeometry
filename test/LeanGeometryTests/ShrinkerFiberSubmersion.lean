module

import LeanGeometry.Geometry.Kahler.FiberSubmersion
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Function Filter Set Topology
open scoped ContDiff Manifold

variable {n k d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
local notation "V(" m ")" => (Fin m → ℂ)
variable [ChartedSpace V(n) X] {π : X → Y} {p : Y → V(d)}

example {g : OpenPartialHomeomorph Y V(k)}
    {u : V(n) → Y} {z : V(n)} (hg : IsEmbeddedChartAt p g (u z))
    (hu : ContinuousAt u z) (hd : ContDiffAt ℂ ω (p ∘ u) z) :
    ContDiffAt ℂ ω (g ∘ u) z :=
  hg.contDiffAt_comp hu hd

variable [IsManifold 𝓘(ℂ, V(n)) ω X]

example (hπ : Continuous π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    {x : X} (a : Chart n X) (ha : x ∈ a.val.source)
    {b : OpenPartialHomeomorph Y V(k)} (hb : IsEmbeddedChartAt p b (π x))
    (hs : Surjective (fderiv ℂ (b ∘ π ∘ a.val.symm) (a.val x)))
    (e : Chart n X) (he : x ∈ e.val.source)
    {g : OpenPartialHomeomorph Y V(k)} (hg : IsEmbeddedChartAt p g (π x)) :
    Surjective (fderiv ℂ (g ∘ π ∘ e.val.symm) (e.val x)) :=
  surjective_change_submersion_chart hπ hh a ha hb hs e he hg

example (hπ : IsProperMap π) (hp : Continuous p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (k : ℕ) : IsOpen (regularValues n k π p) :=
  isOpen_regularValues hπ hp hh k

assert_no_sorry LeanGeometry.Kahler.IsEmbeddedChartAt.contDiffAt_comp
assert_no_sorry LeanGeometry.Kahler.surjective_change_submersion_chart
assert_no_sorry LeanGeometry.Kahler.isOpen_regularValues

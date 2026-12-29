module

import LeanGeometry.Bridges.Kahler.FiberVarianceTransportMeasure
import Mathlib.Util.AssertNoSorry

open KAWA
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
    {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    [ChartedSpace V(d) {p // f p = y}] [IsManifold I(d) ω {p // f p = y}]

example (Ω : PositiveVolume n X)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val) (p : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) :
    inducedFiberVolume (scaleVolume Ω p) A hA =
      scaleVolume (inducedFiberVolume Ω A hA) (fiberPotential A hA p) :=
  inducedFiberVolume_scaleVolume Ω A hA p

assert_no_sorry KAWA.inducedFiberVolume_scaleVolume

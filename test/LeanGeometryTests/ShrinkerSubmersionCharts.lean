module

import LeanGeometry.Geometry.Complex.FiberAtlas
import Mathlib.Util.AssertNoSorry

/-! # Product charts and their induced fiber charts -/

open KAWA IsManifold Function
open scoped ContDiff Manifold
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [ChartedSpace V(m) Y]
    {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    {z : OpenPartialHomeomorph X V(n)}

example [IsManifold I(n) ω X] [IsManifold I(m) ω Y] [Nonempty X] (hf : ContMDiff I(n) I(m) ω f)
    (hs : ∀ x, Surjective (mfderiv I(n) I(m) f x)) :
    ∃ P : V(n) ≃L[ℂ] (V(m) × V(n - m)),
      ∀ x, ∃ z : OpenPartialHomeomorph X V(n),
        x ∈ z.source ∧ z ∈ maximalAtlas I(n) ω X ∧
        ∀ p ∈ z.source, f p ∈ (chartAt V(m) (f x)).source ∧
          (P (z p)).1 = chartAt V(m) (f x) (f p) :=
  submersion_charts hf hs

assert_no_sorry KAWA.submersion_charts

example (x : {p // f p = y}) (hx : x.val ∈ z.source)
    (hz : z ∈ maximalAtlas I(n) ω X)
    (hq : ∀ p ∈ z.source, f p ∈ (chartAt V(m) y).source ∧ (P (z p)).1 = chartAt V(m) y (f p)) :
    ∃ u : OpenPartialHomeomorph {p // f p = y} V(d),
      x ∈ u.source ∧ IsFiberSlice f y P z u :=
  exists_fiber_slice_of_chart x hx hz hq

assert_no_sorry KAWA.exists_fiber_slice_of_chart

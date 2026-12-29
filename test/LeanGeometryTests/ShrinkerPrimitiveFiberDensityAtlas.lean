module

import LeanGeometry.Geometry.Kahler.PrimitiveFiberDensityAtlas
import Mathlib.Util.AssertNoSorry

/-! # Fiber volume supplied by a holomorphic submersion -/

open KAWA Set Function IsManifold
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y]
  {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}

example [ChartedSpace V(d) {p // f p = y}]
    (z : {p // f p = y} → OpenPartialHomeomorph X V(n))
    (u : {p // f p = y} → OpenPartialHomeomorph {p // f p = y} V(d))
    (hu : atlas V(d) {p // f p = y} = range u)
    (hz : ∀ x, IsFiberSlice f y P (z x) (u x)) :
    ∃ A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n),
      ∀ e, IsFiberSlice f y P (A e) e.val :=
  exists_adapted_fiber_chart_choice z u hu hz
assert_no_sorry KAWA.exists_adapted_fiber_chart_choice

example [IsManifold I(n) ω X] [IsManifold I(m) ω Y]
    [Nonempty X] (Ω : PositiveVolume n X) (hf : ContMDiff I(n) I(m) ω f)
    (hs : ∀ x, Surjective (mfderiv I(n) I(m) f x)) :
    ∃ (P : V(n) ≃L[ℂ] (V(m) × V(n - m)))
      (z : X → OpenPartialHomeomorph X V(n)),
      (∀ x, x ∈ (z x).source ∧ z x ∈ maximalAtlas I(n) ω X ∧
        ∀ p ∈ (z x).source, f p ∈ (chartAt V(m) (f x)).source ∧
          (P (z x p)).1 = chartAt V(m) (f x) (f p)) ∧
      ∀ y : Y,
        ∃ u : {p // f p = y} → OpenPartialHomeomorph {p // f p = y} V(n - m),
          (∀ x, x ∈ (u x).source ∧ IsFiberSlice f y P (z x.val) (u x)) ∧
          ∃ c : ChartedSpace V(n - m) {p // f p = y},
            letI := c
            IsManifold I(n - m) ω {p // f p = y} ∧
            (∀ x, chartAt V(n - m) x = u x) ∧
            atlas V(n - m) {p // f p = y} = range u ∧
            ∃ Ωf : PositiveVolume (n - m) {p // f p = y},
              ∀ (e : Chart (n - m) {p // f p = y}) (x : {p // f p = y})
                (v : V(n - m)), e.val = u x → v ∈ e.val.target →
                  Ωf.density e v = Ω.atlasDensity (z x.val) (e.val.symm v).val :=
  exists_submersion_fiber_volume Ω hf hs
assert_no_sorry KAWA.exists_submersion_fiber_volume

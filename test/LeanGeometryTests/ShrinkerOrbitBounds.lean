module

import LeanGeometry.Geometry.Kahler.OrbitBounds
import Mathlib.Util.AssertNoSorry

open Filter Real Topology

example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (Ψ : Flow ℝ Y) (Φ : Flow ℝ X) {j : X → Y}
    (he : ∀ t x, j (Φ t x) = Ψ t (j x))
    {d : ℕ} {q : Y → Fin d → ℂ} (hq : IsInducing q) {o : Y} (ho : q o = 0)
    {β : Fin d → ℝ} (hβ : ∀ k, 0 < β k)
    (hscale : ∀ y t k, q (Ψ t y) k = (exp (β k * t) : ℂ) * q y k)
    {p : X → ℝ} {H : Y → ℝ} (hc : Continuous H)
    (hd : ∀ x t, HasDerivAt (fun s ↦ p (Φ s x)) (H (j (Φ t x))) t)
    (hb : ∃ D : ℝ, ∀ᶠ z in 𝓝 o, ∀ x, j x = z → |p x| ≤ D) (y : Y) :
    ∃ D : ℝ, ∀ᶠ z in 𝓝 y, ∀ x, j x = z → |p x| ≤ D  :=
  Ψ.locally_bounded_of_vertex Φ he hq ho hβ hscale hc hd hb y

assert_no_sorry Flow.locally_bounded_of_vertex

module

import LeanGeometry.Geometry.Kahler.ConeExtension
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Set Filter Topology

variable {X Y : Type*} [TopologicalSpace Y] {F : Y → ℝ} {j : X → Y} {o : Y}

example (hF : IsProperMap F) (hd : DenseRange j) (o : Y) :
    let G := fun y ↦ F y - F o
    Continuous G ∧ IsProperMap G ∧
      (∀ y, ∃ B : ℝ, ∀ᶠ z in 𝓝 y, |G z| ≤ B) ∧
      (∀ y, G y = limsup G (𝓝[range j] y)) ∧
      ∀ H : Y → ℝ, Continuous H → (∀ x, H (j x) = G (j x)) → H = G :=
  normalized_potential_extension hF hd o

example (P : Flow ℂ Y) {c : ℝ} (ho : c + F o = 0)
    (hreal : ∀ y t, c + F (realTime P t y) = Real.exp (2 * t) * (c + F y))
    (hrot : ∀ y (s : ℝ), F (P (s * Complex.I) y) = F y) :
    ∀ y z, F (P z y) - F o = Real.exp (2 * z.re) * (F y - F o) :=
  normalized_potential_complex_time P ho hreal hrot

assert_no_sorry LeanGeometry.Kahler.normalized_potential_extension
assert_no_sorry LeanGeometry.Kahler.normalized_potential_complex_time

module

import LeanGeometry.Geometry.Kahler.DirectImageLine
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex IsManifold Module
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {d : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(d) Y]

example (Ω : PositiveVolume d Y) (y : Y) (β : Dual ℂ (CanonicalLine d Y y)) :
    anticanonicalLineNormSq Ω y β =
      normSq (β (canonicalFrame (chartAt V(d) y) y)) * Ω.atlasDensity (chartAt V(d) y) y := rfl

variable [IsManifold I(d) ω Y] (Ω : PositiveVolume d Y) {y : Y}
    {a : OpenPartialHomeomorph Y V(d)}

example (ha : a ∈ maximalAtlas I(d) ω Y) (hy : y ∈ a.source)
    (β : Dual ℂ (CanonicalLine d Y y)) :
    anticanonicalLineNormSq Ω y β = normSq (β (canonicalFrame a y)) * Ω.atlasDensity a y :=
  anticanonicalLineNormSq_eq Ω ha hy β

example (e : Chart d Y) (hy : y ∈ e.val.source)
    (β : Dual ℂ (CanonicalLine d Y y)) :
    anticanonicalLineNormSq Ω y β =
      normSq (β (canonicalFrame e.val y)) * Ω.density e (e.val y) :=
  anticanonicalLineNormSq_chart Ω e hy β

example (e : Chart d Y) (hy : y ∈ e.val.source) :
    anticanonicalLineNormSq Ω y (anticanonicalFrame e.val y) = Ω.density e (e.val y) :=
  anticanonicalLineNormSq_frame Ω e hy

example {β : Dual ℂ (CanonicalLine d Y y)} (hβ : β ≠ 0) :
    0 < anticanonicalLineNormSq Ω y β :=
  anticanonicalLineNormSq_pos Ω hβ

assert_no_sorry LeanGeometry.Kahler.anticanonicalLineNormSq
assert_no_sorry LeanGeometry.Kahler.anticanonicalLineNormSq_eq
assert_no_sorry LeanGeometry.Kahler.anticanonicalLineNormSq_chart
assert_no_sorry LeanGeometry.Kahler.anticanonicalLineNormSq_frame
assert_no_sorry LeanGeometry.Kahler.anticanonicalLineNormSq_pos

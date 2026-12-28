module

import LeanGeometry.Geometry.Kahler.RescaledPrimitive
import Mathlib.Util.AssertNoSorry

/-! The weighted primitive has the factor 1/a at arbitrary positive scale. -/

open LeanGeometry.Kahler
open Real Filter Topology

example {X : Type*} [TopologicalSpace X]
    {a : ℝ} (ha : 0 < a) {F : ℝ → X → ℝ} {G : X → ℝ}
    (hx : ∀ t, Continuous (F t)) (ht : ∀ x, Continuous (fun t ↦ F t x))
    (hm : ∀ x, Antitone (fun t ↦ F t x)) (hG : Continuous G)
    (hlim : ∀ x, Tendsto (fun t ↦ F t x) atTop (𝓝 (G x))) :
    TendstoLocallyUniformly
      (fun s x ↦ 2 * exp (-2 * a * s) * (∫ t in 0..s, exp (2 * a * t) * F t x))
      (fun x ↦ G x / a) atTop :=
  tendstoLocallyUniformly_rescaled_primitive ha hx ht hm hG hlim

assert_no_sorry LeanGeometry.Kahler.tendstoLocallyUniformly_rescaled_primitive

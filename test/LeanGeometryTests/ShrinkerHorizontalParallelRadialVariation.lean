module

import LeanGeometry.Geometry.Kahler.HorizontalParallelRadialVariation
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Symb" => (E →L[ℝ] E →L[ℝ] E)

example {A : E → Symb} {W : E × ℝ → E} {x y : E} {t : ℝ}
    (hA : DifferentiableAt ℝ A (y + t • (x - y))) (hW : ContDiffAt ℝ 2 W (x,t))
    (h : ∀ᶠ z in 𝓝 x, HasDerivAt (fun s ↦ W (z,s))
      (-A (y + t • (z - y)) (z - y) (W (z,t))) t)
    (hR : let c := y + t • (x - y)
          ∀ u v, fderiv ℝ A c u v (W (x,t)) + A c u (A c v (W (x,t))) -
            (fderiv ℝ A c v u (W (x,t)) + A c v (A c u (W (x,t)))) = 0) (v : E) :
    let U := fun s : ℝ ↦ fderiv ℝ (fun z ↦ W (z,s)) x v +
      s • A (y + s • (x - y)) v (W (x,s))
    HasDerivAt U (-A (y + t • (x - y)) (x - y) (U t)) t :=
  hasDerivAt_radial_parallel_variation hA hW h hR v

assert_no_sorry LeanGeometry.Kahler.hasDerivAt_radial_parallel_variation

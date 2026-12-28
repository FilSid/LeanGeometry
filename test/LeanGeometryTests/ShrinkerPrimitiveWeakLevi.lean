module

import LeanGeometry.Bridges.Kahler.PrimitiveWeakLevi
import Mathlib.Util.AssertNoSorry

/-! The limit coefficient is locally integrable and has the expected test pairings. -/

open LeanGeometry.Kahler
open Filter MeasureTheory TopologicalSpace Set
open scoped Distributions Topology

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U : Opens (EuclideanSpace ℂ (Fin n))}

example {F : ℝ → E → ℝ} {f H M : E → ℝ}
    (v : E) (hd : ∀ t, ContDiffOn ℝ 2 (F t) U) (hf : TendstoLocallyUniformlyOn F f atTop U)
    (hm : ContinuousOn M U)
    (hb : ∀ᶠ t in atTop, ∀ x, x ∈ U → |weakLevi (F t) v x| ≤ M x)
    (ht : ∀ x, x ∈ U → Tendsto (fun t ↦ weakLevi (F t) v x) atTop (𝓝 (H x))) :
    LocallyIntegrableOn H U volume ∧ ∀ η : 𝓓(U, ℝ),
      (∫ x, weakLevi η v x * f x) = ∫ x, η x * H x :=
  integral_weakLevi_mul_eq_of_tendsto v hd hf hm hb ht

assert_no_sorry LeanGeometry.Kahler.integral_weakLevi_mul_eq_of_tendsto

module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeMarginal
import Mathlib.Util.AssertNoSorry

/-! # Measurable weighted marginals in a fixed splitting -/

open KAWA LeanGeometry.Kahler MeasureTheory
open scoped ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

example {m r : ℕ} (W : E(m) × E(r) → ℝ≥0∞) (hW : Measurable W) :
    Measurable (fun y ↦ ∫⁻ v, W (y,v) ∂volume) ∧
      (((volume : Measure E(m)).prod (volume : Measure E(r))).withDensity W).map Prod.fst =
        (volume : Measure E(m)).withDensity (fun y ↦ ∫⁻ v, W (y,v) ∂volume) :=
  map_withDensity_prod_fst W hW
assert_no_sorry LeanGeometry.Kahler.map_withDensity_prod_fst

example {n m r : ℕ} (P : V(n) ≃L[ℂ] (V(m) × V(r))) :
    ∃ k : ℝ, 0 < k ∧ ∀ W : E(n) → ℝ≥0∞, Measurable W →
      let L := euclideanSplit P
      Measurable (fun y ↦ ENNReal.ofReal k * ∫⁻ v, W (L.symm (y,v)) ∂volume) ∧
      ((volume : Measure E(n)).withDensity W).map (Prod.fst ∘ L) =
        (volume : Measure E(m)).withDensity
          (fun y ↦ ENNReal.ofReal k * ∫⁻ v, W (L.symm (y,v)) ∂volume) :=
  euclideanSplit_weighted_marginal P
assert_no_sorry LeanGeometry.Kahler.euclideanSplit_weighted_marginal

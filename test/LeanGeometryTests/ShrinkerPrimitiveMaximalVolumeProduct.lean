module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeProduct
import Mathlib.Util.AssertNoSorry

/-! # Haar product and Tonelli for a fixed complex splitting -/

open KAWA LeanGeometry.Kahler MeasureTheory
open scoped ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n m r : ℕ} (P : V(n) ≃L[ℂ] (V(m) × V(r)))

example : ∃ L : E(n) ≃L[ℝ] (E(m) × E(r)), L = euclideanSplit P := ⟨_, rfl⟩
assert_no_sorry LeanGeometry.Kahler.euclideanSplit

example (x : E(n)) : euclideanSplit P x =
      (euclideanModelEquiv m (P ((euclideanModelEquiv n).symm x)).1,
       euclideanModelEquiv r (P ((euclideanModelEquiv n).symm x)).2) := euclideanSplit_apply P x
assert_no_sorry LeanGeometry.Kahler.euclideanSplit_apply

example (y : E(m) × E(r)) :
    (euclideanSplit P).symm y = euclideanModelEquiv n
      (P.symm ((euclideanModelEquiv m).symm y.1, (euclideanModelEquiv r).symm y.2)) :=
  euclideanSplit_symm_apply P y
assert_no_sorry LeanGeometry.Kahler.euclideanSplit_symm_apply

example : ∃ k : ℝ, 0 < k ∧
    (volume : Measure E(n)).map (euclideanSplit P) =
      ENNReal.ofReal k • ((volume : Measure E(m)).prod (volume : Measure E(r))) :=
  euclideanSplit_map_volume P
assert_no_sorry LeanGeometry.Kahler.euclideanSplit_map_volume

example : ∃ k : ℝ, 0 < k ∧
      (volume : Measure E(n)).map (euclideanSplit P) =
        ENNReal.ofReal k • ((volume : Measure E(m)).prod (volume : Measure E(r))) ∧
      ∀ G : E(m) × E(r) → ℝ≥0∞, Measurable G →
        (∫⁻ x, G (euclideanSplit P x) ∂volume) = ENNReal.ofReal k *
          ∫⁻ y, ∫⁻ v, G (y,v) ∂volume ∂volume :=
  euclideanSplit_lintegral P
assert_no_sorry LeanGeometry.Kahler.euclideanSplit_lintegral

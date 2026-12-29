module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureJacobian
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory Set
open scoped ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n d r : ℕ}

noncomputable example (σ : Fin n ≃ Fin d ⊕ Fin r) : V(n) ≃L[ℂ] (V(d) × V(r)) := orderedSplit σ
assert_no_sorry LeanGeometry.Kahler.orderedSplit

example (σ : Fin n ≃ Fin d ⊕ Fin r) (j : Fin r) :
    orderedSplit σ (Pi.single (σ.symm (.inr j)) 1) = (0, Pi.single j 1) :=
  orderedSplit_single_inr σ j

assert_no_sorry LeanGeometry.Kahler.orderedSplit_single_inr

example (σ : Fin n ≃ Fin d ⊕ Fin r) :
    MeasurePreserving (euclideanSplit (orderedSplit σ)) volume
      ((volume : Measure E(d)).prod (volume : Measure E(r))) :=
  euclideanSplit_orderedSplit_measurePreserving σ

assert_no_sorry LeanGeometry.Kahler.euclideanSplit_orderedSplit_measurePreserving

example (σ : Fin n ≃ Fin d ⊕ Fin r)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) :
    let k := Complex.normSq (LinearMap.det
      ((orderedSplit σ).trans P.symm).toLinearEquiv.toLinearMap)
    0 < k ∧ (volume : Measure E(n)).map (euclideanSplit P) =
      ENNReal.ofReal k • ((volume : Measure E(d)).prod (volume : Measure E(r))) :=
  euclideanSplit_map_volume_eq σ P

assert_no_sorry LeanGeometry.Kahler.euclideanSplit_map_volume_eq

module

import LeanGeometry.KahlerRicciFlow.HeatLift
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Set
open scoped Matrix.Norms.Elementwise

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1500000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}
local notation "P" => ChartPoints s K
local notation "H" => (chartPieces s K α)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "D" => (potentialDomain s e K U α)

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : P → E → M) (h : HasLeviLift s K α a) :
    ∃ B : P → E →L[ℝ] M, (∀ p u, B p u = a p u) ∧
      ∀ i j, ∃ L R : E →L[ℝ] ↥H, ∀ u p,
        (L u).val.1 p = (B p u i j).re ∧ (R u).val.1 p = (B p u i j).im := h

example (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) :
    HasLeviLift (E := ↥D) s K α
      (fun p u ↦ chartLevi (fun x ↦ potentialValue u (x,p.2.val.1)) (e p.1) p.2.val.2) :=
  exists_potentialLevi (s := s) (α := α) (e := e) ho hk

end KAWA

assert_no_sorry KAWA.HasLeviLift
assert_no_sorry KAWA.exists_potentialLevi

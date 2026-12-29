module

import LeanGeometry.KahlerRicciFlow.DomainRealization
import Mathlib.Util.AssertNoSorry
import Mathlib.Topology.Order.ProjIcc

namespace KAWA

open Set Filter LeanGeometry Matrix
open scoped Topology Manifold ContDiff BoundedContinuousFunction ENNReal Matrix.Norms.Elementwise
noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1500000

local notation "J" => Icc (0 : ℝ) 1
local notation "clip" => (projIcc (0 : ℝ) 1 zero_le_one)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}
local notation "G" => (chartForcing s e K α)
local notation "P" => ChartPoints s K
local notation "H" => (chartPieces s K α)
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "D" => (potentialDomain s e K U α)
local notation "Q" => JetPoints s U


example (u : D) (x : X) (t : ℝ) :
    potentialValue u (x,t) = u.val.1 (x,clip t) := rfl

example : D →L[ℝ] G :=
  potentialTime (s := s) (e := e) (K := K) (U := U) (α := α)

example (i j : Fin n) : D →L[ℝ] ↥H × ↥H :=
  potentialEntry (s := s) (e := e) (K := K) (U := U) (α := α) i j

example (u : D)
    (hu : ∀ x, ∀ t ∈ J, potentialValue u (x,t) = 0) : u = 0 :=
  potentialValue_eq_zero u hu

example (u : D) (x : X) (t : ↥J) (ht : 0 < t.val) :
    HasDerivWithinAt (fun r ↦ potentialValue u (x,r))
      (u.val.2.1.val.1 (x,t)) (Iio t.val) t.val :=
  potentialTime_spec u x t ht

example (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (p : P) (u : D) (i j : Fin n) :
    let y := u.val.2.2.2.2 i j
    let a := chartLevi (fun x ↦ potentialValue u (x,p.2.val.1)) (e p.1) p.2.val.2
    y.1.val.1 p = (a i j).re ∧ y.2.val.1 p = (a i j).im :=
  potentialEntry_spec ho hk p u i j

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (u : D) (t : ℝ) (ht : t ∈ J) (j : Chart n X) (z : V) (hz : z ∈ j.val.target) :
    ContDiffAt ℝ 2 ((fun y ↦ potentialValue u (y,t)) ∘ j.val.symm) z :=
  potentialValue_contDiffAt hc ho hk u t ht j z hz

end
end KAWA

assert_no_sorry KAWA.potentialValue
assert_no_sorry KAWA.potentialTime
assert_no_sorry KAWA.potentialTime_spec
assert_no_sorry KAWA.potentialValue_eq_zero
assert_no_sorry KAWA.potentialEntry
assert_no_sorry KAWA.potentialEntry_spec
assert_no_sorry KAWA.potentialValue_contDiffAt

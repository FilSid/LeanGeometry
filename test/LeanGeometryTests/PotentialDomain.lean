module

import LeanGeometry.KahlerRicciFlow.PotentialDomain
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Set Filter
open scoped Topology BoundedContinuousFunction

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1500000

local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "D" => (potentialDomain s e K U α)

example : CompleteSpace ↥(chartPieces s K α) := inferInstance

example (i : ↥s) (t : ↥J) (z : ↥(U i)) : JetPoints s U := ⟨i,t,z⟩

example (v : JetField s U ℝ) (i : ↥s) (t : ↥J) (z : ↥(U i)) :
    jetSlice v i t z = v ⟨i,t,z⟩ := by simp [jetSlice,z.property]

example (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) :
    CompleteSpace ↥D := potentialDomain_complete hc hα ho hk

-- Limits in the product of the uniform and graph norms retain actual
-- spatial derivatives on all the open subcharts.
example (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (u : ℕ → PotentialData s e K U α) (v : PotentialData s e K U α)
    (hu : ∀ k, u k ∈ D) (hv : Tendsto u atTop (𝓝 v)) (i : ↥s) (t : ↥J) (z : V)
    (hz : z ∈ U i) :
    HasFDerivAt (jetSlice v.2.2.1 i t) (jetSlice v.2.2.2.1 i t z) z := by
  have hcomp := potentialDomain_complete hc hα ho hk
  have h : IsClosed (D : Set (PotentialData s e K U α)) :=
    (completeSpace_coe_iff_isComplete.mp hcomp).isClosed
  exact ((h.mem_of_tendsto hv (Eventually.of_forall hu)).2.1 i t z hz).2

end KAWA

assert_no_sorry KAWA.JetPoints
assert_no_sorry KAWA.JetField
assert_no_sorry KAWA.PotentialData
assert_no_sorry KAWA.jetSlice
assert_no_sorry KAWA.potentialDomain
assert_no_sorry KAWA.chartPieces_completeSpace
assert_no_sorry KAWA.potentialDomain_complete

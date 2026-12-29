module

import LeanGeometry.KahlerRicciFlow.PotentialExponent
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Filter Set Matrix
open scoped Topology

assert_no_sorry KAWA.potential_half
assert_no_sorry KAWA.potential_upgrade

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1500000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}

example (u : ↥(potentialDomain s e K U α)) :
    ∃ v : ↥(potentialDomain s e K U (α / 2)), v.val.1 = u.val.1 ∧
      (∀ p, v.val.2.1.val.1 p = u.val.2.1.val.1 p) ∧ v.val.2.2.2.1 = u.val.2.2.2.1 :=
  potential_half u

example (u : ℕ → ↥(potentialDomain s e K U α)) {C : ℝ} (hu : ∀ j, ‖u j‖ ≤ C)
    (v : ℕ → ↥(potentialDomain s e K U (α / 2)))
    (hv : ∀ j, (v j).val.1 = (u j).val.1 ∧
      (∀ p, (v j).val.2.1.val.1 p = (u j).val.2.1.val.1 p) ∧
      (v j).val.2.2.2.1 = (u j).val.2.2.2.1)
    {g : ↥(potentialDomain s e K U (α / 2))} (hg : Tendsto v atTop (𝓝 g)) :
    ∃ f : ↥(potentialDomain s e K U α), f.val.1 = g.val.1 ∧
      ∀ p, f.val.2.1.val.1 p = g.val.2.1.val.1 p :=
  potential_upgrade u hu v hv hg

-- For the chart heat operator the recovered full-exponent solution
-- has the same forcing at every point of every coordinate cylinder.
example (u : ℕ → ↥(potentialDomain s e K U α)) {C : ℝ} (hu : ∀ j, ‖u j‖ ≤ C)
    (A : ChartPoints s K → Matrix (Fin n) (Fin n) ℂ) (r : ↥(chartForcing s e K α)) :
    ∃ v : ℕ → ↥(potentialDomain s e K U (α / 2)),
      (∀ j, (v j).val.1 = (u j).val.1) ∧
      ∀ g : ↥(potentialDomain s e K U (α / 2)), Tendsto v atTop (𝓝 g) →
        (∀ p : ChartPoints s K, g.val.2.1.val.1 (chartPoint e p) -
          ((A p)⁻¹ * chartLevi (fun x ↦ g.val.1 (x,(chartPoint e p).2))
            (e p.1) p.2.val.2).trace.re = r.val.1 (chartPoint e p)) →
        ∃ f : ↥(potentialDomain s e K U α), ∀ p : ChartPoints s K,
          f.val.2.1.val.1 (chartPoint e p) -
            ((A p)⁻¹ * chartLevi (fun x ↦ f.val.1 (x,(chartPoint e p).2))
              (e p.1) p.2.val.2).trace.re = r.val.1 (chartPoint e p) := by
  choose v hv using fun j ↦ potential_half (u j)
  refine ⟨v, fun j ↦ (hv j).1, fun g hg he ↦ ?_⟩
  obtain ⟨f, hval, htime⟩ := potential_upgrade u hu v hv hg
  refine ⟨f, fun p ↦ ?_⟩
  rw [hval, htime]
  exact he p

end KAWA

module

import LeanGeometry.KahlerRicciFlow.HeatMaximum
import Mathlib.Util.AssertNoSorry

namespace KAWA

open Set Matrix LeanGeometry
open scoped Manifold ContDiff ENNReal

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1200000

local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
  {α β : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "P" => ChartPoints s K
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K β)

assert_no_sorry KAWA.chartHeat_abs_le_on
assert_no_sorry KAWA.chartHeat_abs_le
assert_no_sorry KAWA.chartHeat_sup_le
assert_no_sorry KAWA.potentialValue_zero_of_chartHeat
assert_no_sorry KAWA.chartHeat_zero_of_chartHeat
assert_no_sorry KAWA.chartHeat_eq_zero

example
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (u : ↥D)
    {T C : ℝ} (hT : T ≤ 1)
    (he : ∀ p : P, p.2.val.1 ∈ Ioc 0 T → |chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p| ≤ C)
    (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) : |potentialValue u (x,t)| ≤ t * C :=
  chartHeat_abs_le_on hp hc ho hk u hT he x ht

example
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (u : ↥D)
    (f : ↥G)
    (he : ∀ p : P, chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = f.val.1 (chartPoint e p))
    (x : X) {t : ℝ} (ht : t ∈ J) : |potentialValue u (x,t)| ≤ t * ‖f.val.1‖ :=
  chartHeat_abs_le hp hc ho hk u f he x ht

example
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (u : ↥D)
    (f : ↥G)
    (he : ∀ p : P, chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = f.val.1 (chartPoint e p)) :
    ‖u.val.1‖ ≤ ‖f.val.1‖ :=
  chartHeat_sup_le hp hc ho hk u f he

example
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (u : ↥D)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (he : ∀ p : P, p.2.val.1 ≤ t₀ → chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = 0)
    (x : X) {t : ℝ} (ht : t ∈ Icc 0 t₀) : potentialValue u (x,t) = 0 :=
  potentialValue_zero_of_chartHeat hp hc ho hk u ht₀ he x ht

example
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (u : ↥D)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (he : ∀ p : P, p.2.val.1 ≤ t₀ → chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = 0)
    (B : P → Matrix (Fin n) (Fin n) ℂ) (p : P) (h : p.2.val.1 ≤ t₀) :
    chartHeat B u p = 0 :=
  chartHeat_zero_of_chartHeat hp hc ho hk u ht₀ he B p h

example
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (u : ↥D)
    (he : ∀ p : P, chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = 0) : u = 0 :=
  chartHeat_eq_zero hp hc ho hk u he

-- Eliminate the lower-order term in a Schauder estimate.
example
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (u : ↥D)
    {L : ℝ} (hL : 0 ≤ L) (f : ↥G)
    (he : ∀ p : P, chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = f.val.1 (chartPoint e p))
    (h : ‖u‖ ≤ L * (‖f‖ + ‖u.val.1‖)) : ‖u‖ ≤ 2 * L * ‖f‖ := by
  have hv := chartHeat_sup_le hp hc ho hk u f he
  have hnorm : ‖f.val.1‖ ≤ ‖f‖ := le_max_left _ _
  calc
    _ ≤ L * (‖f‖ + ‖f‖) := h.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hv.trans hnorm) _) hL)
    _ = _ := by rw [← two_mul, mul_left_comm, mul_assoc]

-- Solving the heat equation for delayed data and re-evaluating at the
-- original coefficients produces no forcing on the preceding interval.
example
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (u : ↥D)
    (f : ↥G)
    (he : ∀ p : P, chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = f.val.1 (chartPoint e p))
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hf : ∀ x, ∀ t : ↥J, t.val ≤ t₀ → f.val.1 (x,t) = 0)
    (B : P → Matrix (Fin n) (Fin n) ℂ) (p : P) (h : p.2.val.1 ≤ t₀) :
    chartHeat B u p = 0 := by
  refine chartHeat_zero_of_chartHeat hp hc ho hk u ht₀ (fun q hq ↦ ?_) B p h
  exact (he q).trans (hf _ _ hq)

end KAWA

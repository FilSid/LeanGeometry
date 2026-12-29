module

import LeanGeometry.KahlerRicciFlow.HeatBounds
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Matrix Set Filter LeanGeometry
open scoped Topology Manifold ContDiff ENNReal Matrix.Norms.Elementwise

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1700000

local notation "J" => (Icc (0 : ℝ) 1)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
  {α S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "P" => ChartPoints s K
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K α)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "π" => (chartPoint (s := s) (K := K) e)

assert_no_sorry KAWA.SmoothMetricFamily.exists_heat_bounds

example (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hα : 0 < α) (hl : α < 1)
    (hs : ∀ a : ↥J, ∀ f : ↥G, ∃ u : ↥D, ∀ p : P,
      chartHeat (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2) u p = f.val.1 (π p)) :
    let A := fun q : P ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : ↥D, ∀ f : ↥G, (∀ p, chartHeat A u p = f.val.1 (π p)) → ‖u‖ ≤ C * ‖f‖) ∧
      (∀ u v : ↥D, ∀ f : ↥G, (∀ p, chartHeat A u p - chartHeat A v p = f.val.1 (π p)) →
        ‖u - v‖ ≤ C * ‖f‖) ∧
      (∀ f : ↥G, ∃! u : ↥D, ∀ p, chartHeat A u p = f.val.1 (π p)) ∧
      (∀ H : X × ℝ → ℝ, ContMDiff (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H →
        ∃ u : ↥D, ∀ p, chartHeat A u p = H ((π p).1,p.2.val.1)) :=
  hw.exists_heat_bounds hS hp hK hc ho hk hα hl hs

-- Supply the three premises of the approximation theorem at their
-- respective exponents. In particular the smooth data may be nonzero at t=0.
example (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hα : 0 < α) (hl : α < 1)
    (hs : ∀ a : ↥J, ∀ f : ↥G, ∃ u : ↥D, ∀ p : P,
      chartHeat (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2) u p = f.val.1 (π p))
    (hs' : ∀ a : ↥J, ∀ f : ↥(chartForcing s e K (α / 2)), ∃ u : ↥(potentialDomain s e K U (α / 2)), ∀ p : P,
      chartHeat (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2) u p = f.val.1 (π p))
    (r : ↥G) :
    ∃ u : ↥D, ∀ p : P,
      chartHeat (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = r.val.1 (π p) :=
  (hw.exists_heat_bounds hS hp hK hc ho hk hα hl hs).elim fun _ hh ↦
    (hw.exists_heat_bounds hS hp hK hc ho hk (half_pos hα)
      ((half_lt_self hα).trans hl) hs').elim fun _ hd ↦
      exists_chartHeat_of_smooth hK hl.le hc hα ho hk _ hd.2.2.1 hh.2.1 hh.2.2.2.2 r

end KAWA

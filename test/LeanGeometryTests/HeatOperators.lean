module

import LeanGeometry.KahlerRicciFlow.HeatOperators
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
local notation "H" => (chartPieces s K α)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "π" => (chartPoint (s := s) (K := K) e)

assert_no_sorry KAWA.SmoothMetricFamily.exists_heat_operators

example (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hα : 0 < α) (hl : α < 1) :
    ∃ T : (↥J × ↥J) → ↥D →L[ℝ] ↥G, Continuous T ∧
      ∀ d u (p : P), (T d u).val.1 (π p) =
        chartHeat (fun q ↦ metricMatrix (w (max d.1.val (min q.2.val.1 d.2.val)))
          (e q.1) q.2.val.2) u p :=
  hw.exists_heat_operators hS hp hK hc ho hk hα hl

-- Restrict the two parameters to the diagonal, retaining the operator topology.
example (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hα : 0 < α) (hl : α < 1) :
    ∃ F : ↥J → ↥D →L[ℝ] ↥G, Continuous F ∧
      ∀ a u (p : P), (F a u).val.1 (π p) =
        chartHeat (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2) u p := by
  refine (hw.exists_heat_operators hS hp hK hc ho hk hα hl).elim fun T h ↦ ?_
  have ht := h.1
  have he := h.2
  refine ⟨fun a ↦ T (a,a),ht.comp (continuous_id.prodMk continuous_id),fun a u p ↦ ?_⟩
  rw [he]
  unfold chartHeat
  dsimp only
  rw [max_eq_left (min_le_right _ _)]

end KAWA

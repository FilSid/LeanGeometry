module

import LeanGeometry.KahlerRicciFlow.ForcingApproximation
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Set Filter
open scoped Manifold Topology ContDiff ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K : X → Set (Fin n → ℂ)} {α : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K α)

assert_no_sorry KAWA.exists_forcing_approximation

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]


example
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (hl : α ≤ 1) (r : ↥G) :
    ∃ (C : ℝ) (f : ℕ → ↥G), (∀ j, ‖f j‖ ≤ C) ∧
      Tendsto (fun j ↦ (f j).val.1) atTop (𝓝 r.val.1) ∧
      ∀ j, ∃ H : X × ℝ → ℝ, ContMDiff (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H ∧
        ∀ x, ∀ t : ↥J, (f j).val.1 (x,t) = H (x,t.val) :=
  exists_forcing_approximation hK hc hα hl r

-- Choose a smooth datum to a prescribed uniform tolerance.
example
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (hl : α ≤ 1) (r : ↥G) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ (f : ↥G) (H : X × ℝ → ℝ),
      ‖f‖ ≤ C ∧ ‖f.val.1 - r.val.1‖ < ε ∧
      ContMDiff (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H ∧
      ∀ x, ∀ t : ↥J, f.val.1 (x,t) = H (x,t.val) := by
  obtain ⟨C,f,hb,ht,hs⟩ := exists_forcing_approximation hK hc hα hl r
  refine ⟨C,fun ε hε ↦ ?_⟩
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  obtain ⟨H,hH,he⟩ := hs j
  exact ⟨f j,H,hb j,by rwa [dist_eq_norm] at hj,hH,he⟩

end KAWA

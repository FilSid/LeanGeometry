module

import LeanGeometry.KahlerRicciFlow.AtlasPartition
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Set
open scoped Topology Manifold ContDiff

assert_no_sorry KAWA.exists_chart_partition
assert_no_sorry KAWA.contMDiff_chart_weighted

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

local notation "V" => (Fin n → ℂ)

example [T2Space X] [CompactSpace X] {s : Finset X} {e : X → Chart n X}
    {K : X → Set V}
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i)) :
    ∃ ρ : ↥s → X → ℝ, (∀ i, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
      (∀ i x, 0 ≤ ρ i x) ∧ (∀ x, ∑ i, ρ i x = 1) ∧
      ∀ i x, x ∈ tsupport (ρ i) → x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i) :=
  exists_chart_partition hc

example (e : Chart n X) {ρ : X → ℝ} (hρ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ ρ)
    (hs : ∀ x, x ∈ tsupport ρ → x ∈ e.val.source)
    {q : V × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : X × ℝ ↦ ρ p.1 * q (e.val p.1, p.2)) :=
  contMDiff_chart_weighted e hρ hs hq

-- Choose weights once, then glue any family of smooth coordinate functions.
example [T2Space X] [CompactSpace X] {s : Finset X} {e : X → Chart n X}
    {K : X → Set V}
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i)) :
    ∃ ρ : ↥s → X → ℝ, (∀ x, ∑ i, ρ i x = 1) ∧
      ∀ q : ↥s → V × ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (q i)) →
        ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : X × ℝ ↦ ∑ i, ρ i p.1 * q i ((e i).val p.1, p.2)) := by
  obtain ⟨ρ, hρ, _, hsum, hs⟩ := exists_chart_partition hc
  refine ⟨ρ, hsum, fun q hq ↦ ?_⟩
  exact contMDiff_finsetSum (fun i _ ↦
    contMDiff_chart_weighted (e i) (hρ i) (fun x hx ↦ (hs i x hx).1) (hq i))

end KAWA

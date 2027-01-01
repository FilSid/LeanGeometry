module

import LeanGeometry.Ilmanen1995.RadialEndCap
import LeanGeometry.Ilmanen1995.ExcisedSliceExhaustion
import Mathlib.Tactic.Choose
import Mathlib.Util.AssertNoSorry

/-! # Use the filled ends to choose buffered excisions -/

namespace LeanGeometryTests.IlmanenRadialEndCap

open LeanGeometry.Ilmanen1995 Filter Metric Set Topology TauCeti

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

-- These are the radial and topological data returned by the puncture filling,
-- together with the closed-ball finiteness of the concentration set.
example {Y ι E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E]
    {φ : ι → 𝔻* → Y} {f : Y → E} {c : ι → E} {R : ι → ℝ} {Q : Set E}
    (hφ : ∀ i, IsOpenEmbedding (φ i)) (hR : ∀ i, 0 < R i)
    (hrad : ∀ i (z : 𝔻*), ‖f (φ i z) - c i‖ = R i * ‖(z : ℂ)‖)
    (hfin : ∀ q ∈ Q, {i | c i = q}.Finite)
    (hT2 : T2Space (PunctureFilling φ))
    (hcont : Continuous (PunctureFilling.extend (φ := φ) f c))
    (hQ : PunctureFilling.extend (φ := φ) f c ⁻¹' Q = range (PunctureFilling.center φ))
    (hcompact : ∀ K : Set E, IsCompact K →
      IsCompact (PunctureFilling.extend (φ := φ) f c ⁻¹' K))
    (hloc : ∀ L : ℝ, 0 ≤ L → (Q ∩ closedBall 0 L).Finite) :
    ∃ (cap : E → ℝ) (a b δ : ℕ → ℝ) (F : ℕ → Set E),
      (∀ q ∈ Q, 0 < cap q) ∧ Tendsto a atTop atTop ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ n, ExcisedSliceBuffer Q cap (F n) (a n) (b n) (δ n) ∧
        ∀ q ∈ F n, (∀ i, c i = q → 4 * δ n < R i) ∧
          ∀ y, f y ∈ closedBall q (4 * δ n) → ∃! i, c i = q ∧ y ∈ range (φ i) := by
  choose! cap hpos hbelow hcover using exists_radialEndCap hφ hR hrad hfin hT2 hcont hQ hcompact
  obtain ⟨a,b,δ,F,h,_,_,ha,hδ⟩ := exists_excisedSliceBuffer_sequence hloc hpos
  refine ⟨cap,a,b,δ,F,hpos,ha,hδ,fun n ↦ ⟨h n,?_⟩⟩
  intro q hq
  have hqQ := (h n).subset hq
  have hlt := (h n).below q hq
  exact ⟨fun i hi ↦ hlt.trans (hbelow q hqQ i hi),
    fun y hy ↦ hcover q hqQ y (closedBall_subset_ball hlt hy)⟩

assert_no_sorry exists_radialEndCap

end LeanGeometryTests.IlmanenRadialEndCap

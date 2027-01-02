module

import LeanGeometry.Ilmanen1995.ExcisedMaterialSequence
import LeanGeometry.Ilmanen1995.GaussianBlowupSelection
import Mathlib.Util.AssertNoSorry

/-! # Excised surfaces at the actual selected Gaussian times -/

open LeanGeometry.Ilmanen1995 MeasureTheory Set Metric
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

example {M N E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace N] [SecondCountableTopology N] [ChartedSpace Plane N] [IsManifold IP ∞ N]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν Λ : Measure E} {C : ℝ} {B : ℝ → ℝ}
    (h : HasGaussianBlowupSelection F μ y T k t S W ν Λ C B)
    {ε : ℝ} (hε : 0 < ε) {G : N → E} (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G) :
    ∃ Q, HasCurvatureConcentrationSet S Λ ν.support Q ε B ∧
      ∀ cap : E → ℝ, (∀ q ∈ Q, 0 < cap q) →
        ∃ R r P, IsExcisedMaterialSequence Q cap (fun j ↦ (S j).position) G R r P ∧
          ∀ n, (P n).carrier \ (P n).ambientBoundary =
            (S n).position ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)) := by
  obtain ⟨Q, hQ, _⟩ := h.2.2.2.2 ε hε
  refine ⟨Q, hQ, ?_⟩
  intro cap hcap
  obtain ⟨R, r, P, hseq⟩ := exists_excisedMaterialSequence (F := fun j ↦ (S j).position)
    (fun L hL ↦ (hQ.2.2.2.2.2.1 L hL).1) hQ.2.2.2.1 hcap
    (fun j ↦ (h.1.2.2.2.1 j).2.2.2.2.1) (fun j ↦ (S j).proper) hG
  exact ⟨R, r, P, hseq, hseq.open_part⟩

assert_no_sorry LeanGeometry.Ilmanen1995.IsExcisedMaterialSequence
assert_no_sorry LeanGeometry.Ilmanen1995.exists_excisedMaterialSequence

module

import LeanGeometry.Ilmanen1995.UnitAnnulusQuantization
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenUnitAnnulusQuantization

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

assert_no_sorry exists_unit_annulus_quantization

/-- The limiting ratio of increasingly accurate, arbitrarily low energy
comparisons is exactly integral. The surface may change with the tolerance. -/
theorem integral_ratio {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [Nonempty M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    {N : ℕ} {b : ℝ} (hb : 0 ≤ b) (hbN : b ≤ N)
    (h : ∀ ε > 0, ∃ S : ProperImmersedSurfaceSlice M E,
      ContMDiff IP 𝓘(ℝ, E) ∞ S.position ∧
      (∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target) ∧
      S.curvatureEnergyMeasure.real (closedBall 0 2) < ε ∧
      ∀ r ∈ Icc (1:ℝ) 2, Real.pi*(b-ε)*r^2 < (surfaceVarifoldMass S.varifold).real (ball 0 r) ∧
        (surfaceVarifoldMass S.varifold).real (closedBall 0 r) < Real.pi*(b+ε)*r^2) :
    ∃ m : ℕ, m ≤ N ∧ b = m := by
  by_contra! hn
  have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ m ∈ Finset.range (N+1), σ < |b - (m:ℝ)| :=
    (Finset.range (N+1)).eventually_all.mpr fun m hm ↦
      (eventually_lt_nhds (abs_pos.mpr (sub_ne_zero.mpr
        (hn m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))))).filter_mono nhdsWithin_le_nhds
  obtain ⟨σ, hσ, hgap⟩ := ((show ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ from self_mem_nhdsWithin).and
    hsmall).exists
  obtain ⟨δ, hδ, hf⟩ := exists_unit_annulus_quantization N hσ
  obtain ⟨S, hS, h3, he, hm⟩ := h δ hδ
  obtain ⟨m, hN, hlt⟩ := hf S hS h3 b hb hbN he hm
  exact (hgap m (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))).not_ge hlt.le

assert_no_sorry integral_ratio

end LeanGeometryTests.IlmanenUnitAnnulusQuantization

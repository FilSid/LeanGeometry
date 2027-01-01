module

public import LeanGeometry.Ilmanen1995.NestedComponentLabels
public import LeanGeometry.Ilmanen1995.GaussianUnitComponents
import Mathlib.Tactic.Linarith

/-! # Choosing the same limiting sheets for all small cuts

Fix the labels and a single outer subsequence first. For any tolerance,
every sufficiently small scale then admits whole embedded components whose
limits have the same supports inside the full limiting ball, up to a
permutation. The tolerance and radius may vary after the outer choice.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {p : E} {a s η : ℝ} {m : ℕ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {φ : ℕ → ℕ}

/-- An extraction from a subsequence is an extraction from the original sequence
with exactly the same cuts, area bounds and marked limits. -/
public theorem HasEmbeddedComponentSequence.of_comp
    (h : HasEmbeddedComponentSequence (S ∘ φ) p a s η V) (hφ : StrictMono φ) :
    HasEmbeddedComponentSequence S p a s η V := by
  obtain ⟨hreg, ψ, t, D, hψ, ht, hD, harea, hv⟩ := h
  exact ⟨hreg, φ ∘ ψ, t, D, hφ.comp hψ, ht, hD, harea, hv⟩

end

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ ν : ℝ → Measure E} {σ : ℝ → Measure M} {y : E} {T : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular]
    {C : ℝ} {B : ℝ → ℝ}

/-- The fixed outer limits control all the smaller cuts. The sequence
for each such cut is still a subsequence of the one giving the outer limits. -/
public theorem HasIntegralGaussianBlowup.stable_unit_components
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧
        ∃ (a u : ℝ) (φ : ℕ → ℕ) (V : Fin m → Measure (SurfaceVarifoldPoint E)),
          0 < a ∧ u ∈ Icc a (a*2) ∧ StrictMono φ ∧
          HasEmbeddedComponentSequenceId (S ∘ φ) p a u 1 V ∧ HasLocalUnitComponents W θ p u V ∧
          ∀ η > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ s ∈ Icc (r/4) (r/2),
            ∃ L : Fin m → Measure (SurfaceVarifoldPoint E),
              HasEmbeddedComponentSequence (S ∘ φ) p (r/4) s η L ∧
              HasLocalUnitComponents W θ p s L ∧
              ∃ e : Equiv.Perm (Fin m), ∀ j, (surfaceVarifoldMass (L j)).support ∩
                Metric.ball p s = (surfaceVarifoldMass (V (e j))).support ∩ Metric.ball p s := by
  filter_upwards [h.nested_material_cuts hsel] with ε hε
  obtain ⟨Q, hQ, hq⟩ := hε
  refine ⟨Q, hQ, ?_⟩
  intro p hp
  obtain ⟨m, hm, he, hn⟩ := hq p hp
  obtain ⟨_, hw, _, hW, _, _, hθ, _⟩ := h
  have hlim := hn.exists_unit_limits hsel.1.2.2.2.2.1 hsel.1.unit_defect hθ
    (hW.symm ▸ hp.1) he zero_lt_one
  obtain ⟨a, ⟨ha, hnest⟩, u, hu, V, hX, hV⟩ :=
    ((eventually_mem_nhdsWithin.and hn).and hlim).exists
  obtain ⟨φ, hφ, hX'⟩ := hX.exists_id_subseq
  refine ⟨m, hm, he, a, u, φ, V, ha, hu, hφ, hX', hV, ?_⟩
  intro η hη
  have hsel' := hsel.comp_strictMono hφ
  have hsmall := (HasNestedMaterialCuts.comp_strictMono hn hφ).exists_unit_limits hsel'.1.2.2.2.2.1
    hsel'.1.unit_defect hθ (hW.symm ▸ hp.1) he hη
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  change 0 < a at ha
  filter_upwards [Ioo_mem_nhdsGT (lt_min ha hδ)] with r hr
  have h₀ := hr.1
  obtain ⟨hra, hrδ⟩ := lt_min_iff.mp hr.2
  have hb : r / 4 ∈ Ioc 0 (a / 2) := ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, L, hY, hL⟩ := hsub (show r / 4 ∈ Ioo 0 δ from ⟨hb.1, by linarith⟩)
  refine ⟨s, ⟨hs.1, by linarith only [hs.2]⟩, L, hY, hL, hX'.match_nested hY ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (hnest.2.2 _ hb)] with i hi
  exact hi.2.2

end LeanGeometry.Ilmanen1995

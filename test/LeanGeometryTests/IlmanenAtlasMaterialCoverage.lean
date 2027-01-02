module

import LeanGeometry.Ilmanen1995.AtlasMaterialCoverage
import LeanGeometry.Ilmanen1995.ConcentrationThreshold
import Mathlib.Util.AssertNoSorry

/-! # The actual blowup diagonal covers the material near every regular point -/

open Filter Function Set MeasureTheory LeanGeometry.Ilmanen1995
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
    [IsManifold IP ∞ M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {Λ : Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ}

example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    {z : E} (hz : z ∈ (ν (-1)).support \ Q) :
    ∃ i : ↥(D.atlas.immersion ⁻¹' {z}) → D.atlas.ι,
      (∀ q, q.val ∈ range (D.atlas.ιMap (i q)) ∧ z ∈ D.atlas.D (i q) ∩ D.atlas.U (i q)) ∧
      (Pairwise fun q q' ↦ z ∉ D.atlas.O (i q) (i q')) ∧
      ∃ ρ > 0, (∀ q, Metric.closedBall z ρ ⊆ D.atlas.U (i q)) ∧
        ∀ᶠ k in atTop,
          (∀ q, (D.compSet (i q) k ∩ (S (D.diag k)).position ⁻¹' Metric.ball z ρ).Nonempty) ∧
          ∀ x, (S (D.diag k)).position x ∈ Metric.ball z ρ → ∃! q, x ∈ D.compSet (i q) k :=
  D.exists_fiber_material_cover h hsel hz

-- Construct the atlas before choosing z. Its diagonal works for all z,
-- with a finite cover of cardinality θ z and a tail depending on z.
example [Nonempty M] [Λ.Regular]
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B) :
    ∃ Q, HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold d) B ∧
      ∃ D : UnconditionalShrinkerAtlasData M E S W ν θ Q,
        ∀ z ∈ (ν (-1)).support \ Q, ∃ s : Finset D.atlas.ι, (s.card : ℝ) = θ z ∧
          ∃ ρ > 0, ∀ᶠ k in atTop,
            (S (D.diag k)).position ⁻¹' Metric.ball z ρ ⊆ ⋃ j ∈ s, D.compSet j k := by
  obtain ⟨Q, hQ, hcuts⟩ := h.nested_material_cuts_at_threshold hsel le_rfl
    (branchedConcentrationThreshold_pos d) le_rfl
  obtain ⟨D⟩ := exists_unconditional_shrinker_chart_atlas h hsel hQ hcuts
  refine ⟨Q, hQ, D, fun z hz ↦ ?_⟩
  obtain ⟨i, hi, hsep, ρ, hρ, _, hev⟩ := D.exists_fiber_material_cover h hsel hz
  obtain ⟨hf, hc⟩ :=
    D.atlas.fiber_multiplicity_eq_density (D.fiber_finite z hz) (D.fiber_mult z hz)
  let := hf.fintype
  have hinj : Injective i := by
    intro q q' heq
    by_contra hne
    exact hsep hne (by rw [← heq, D.atlas.O_refl]; exact (hi q).2)
  refine ⟨Finset.univ.image i, ?_, ρ, hρ, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hc
  filter_upwards [hev] with k hk x hx
  obtain ⟨q, hq, _⟩ := hk.2 x hx
  exact mem_iUnion₂.mpr ⟨i q, Finset.mem_image_of_mem _ (Finset.mem_univ q), hq⟩

assert_no_sorry LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData.exists_fiber_material_cover

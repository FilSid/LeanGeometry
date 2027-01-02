module

import LeanGeometry.Ilmanen1995.AtlasEndComparison
import LeanGeometry.Ilmanen1995.AtlasMaterialCuts
import Mathlib.Util.AssertNoSorry

/-! # The same blowup produces the cuts, regular atlas and end maps -/

open LeanGeometry.Ilmanen1995
open Function Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}

example
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B) :
    ∃ cap : E → ℝ, (∀ q ∈ Q, 0 < cap q) ∧
      ∀ {Z : Set E} {a b δ R : ℝ} {r : E → ℝ}, ExcisedSliceBuffer Q cap Z a b δ →
        R ∈ Ioo a b → (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) →
        ∃ V U : Opens D.atlas.manifold,
          (V : Set _) = D.atlas.immersion ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ∧
          (U : Set _) = D.atlas.immersion ⁻¹' (ball 0 R \ Q) ∧
          ∃ e : Diffeomorph IP IP V U ∞, ∀ x : V,
            (∀ q ∈ Z, D.atlas.immersion x.val ∉ ball q (3 * δ)) → (e x).val = x.val :=
  D.exists_end_comparison h hsel hQ

example (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    {L : ℝ} (hd : d ≤ L) :
    ∃ Q, HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold L) B ∧
      ∃ (D : UnconditionalShrinkerAtlasData M E S W ν θ Q) (R : ℕ → ℝ) (r : ℕ → E → ℝ),
        Tendsto R atTop atTop ∧ (∀ q ∈ Q, Tendsto (fun n ↦ r n q) atTop (𝓝 0)) ∧
        ∀ n, ∃ (K : CompactSmoothSubsurface M ∞) (V U : Opens D.atlas.manifold),
          K.carrier \ K.ambientBoundary =
            (S (D.diag n)).position ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)) ∧
          (V : Set _) = D.atlas.immersion ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)) ∧
          (U : Set _) = D.atlas.immersion ⁻¹' (ball 0 (R n) \ Q) ∧
          Nonempty (Diffeomorph IP IP V U ∞) := by
  obtain ⟨Q, hQ, D, _, _⟩ := h.exists_atlas_with_nested_cuts hsel hd
  obtain ⟨cap, R, r, K, _, hseq, hc⟩ := D.exists_excised_material_and_atlas h hsel hQ
  refine ⟨Q, hQ, D, R, r, hseq.outer_tendsto, fun q hq ↦ (hseq.inner q hq).2.2, fun n ↦ ?_⟩
  obtain ⟨V, U, hV, hU, he⟩ := hc n
  exact ⟨K n, V, U, hseq.open_part n, hV, hU, he⟩

assert_no_sorry UnconditionalShrinkerAtlasData.exists_end_comparison
assert_no_sorry UnconditionalShrinkerAtlasData.exists_excised_material_and_atlas

module

import LeanGeometry.Ilmanen1995.AtlasMovingComponentArea
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # Moving material centers and shrinking annuli on the actual diagonal -/

open Filter Function Set MeasureTheory Topology LeanGeometry.Ilmanen1995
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
    (hQ : IsClosed Q) {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ (s : Finset D.atlas.ι) (δ : ℝ), 0 < δ ∧ ∀ᶠ k in atTop,
      let X := S (D.diag k)
      ∀ x, X.position x ∈ K →
        let p := X.position x
        let U := connectedComponentIn (X.position ⁻¹' Metric.ball p (2 * δ)) x
        IsOpen U ∧ IsConnected U ∧
        (∃ i ∈ s, D.tailIdx i ≤ k ∧ U ⊆ D.compSet i k ∧
          IsClosedEmbedding ((D.compSet i k).domRestrict X.position) ∧
          Metric.closedBall p (2 * δ) ⊆ D.atlas.U i \ Q) ∧
        (∀ r ∈ Ioc (0 : ℝ) δ, IsCompact (U ∩ X.position ⁻¹' Metric.closedBall p r) ∧
          X.area.real (U ∩ X.position ⁻¹' Metric.ball p r) ∈
            Ioo (3 / 4 * Real.pi * r ^ 2) (Real.pi * (1 + 1 / 8) * r ^ 2)) ∧
        ∀ a > 0, a * 2 ≤ δ →
          X.area.real (U ∩ (fun u ↦ ‖X.position u - p‖) ⁻¹' Ioo a (a * 2)) <
            15 / 4 * Real.pi * a ^ 2 :=
  D.exists_moving_component_area_bounds h hsel hQ hK hKQ

example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    {L ε : ℝ} (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ δ > 0, ∃ δ₀ ∈ Ioc (0 : ℝ) δ, ∀ᶠ k in atTop,
      let X := S (D.diag k)
      ∀ x, X.position x ∈ K →
        let p := X.position x
        let U := connectedComponentIn (X.position ⁻¹' Metric.ball p (2 * δ)) x
        ∀ a > 0, a * 2 ≤ δ₀ →
          X.area.real (U ∩ (fun u ↦ ‖X.position u - p‖) ⁻¹' Ioo a (a * 2)) <
            4 * Real.pi * a ^ 2 ∧
          (∀ r ∈ Ioo a (a * 2), 3 / 4 * Real.pi * r ^ 2 ≤
            X.area.real (U ∩ X.position ⁻¹' Metric.ball p r)) ∧
          (32 : ℝ) ^ 3 * (∫ u in U ∩ X.position ⁻¹' Metric.closedBall p (a * 2),
            X.secondFundamentalSq u ∂X.area) < Real.pi / 16 :=
  D.exists_moving_component_annular_bounds h hsel hQ hd hε hK hKQ

-- Choose the atlas first. The centers and scales may vary on its diagonal.
example [Nonempty M] [Λ.Regular]
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B) :
    ∃ Q, HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold d) B ∧
      ∃ D : UnconditionalShrinkerAtlasData M E S W ν θ Q,
        ∀ K : Set E, IsCompact K → K ⊆ Qᶜ →
        ∃ δ > 0, ∀ (x : ℕ → M) (a : ℕ → ℝ),
          (∀ᶠ k in atTop, (S (D.diag k)).position (x k) ∈ K) →
          (∀ᶠ k in atTop, 0 < a k) → Tendsto a atTop (𝓝 0) →
          ∀ᶠ k in atTop,
            let X := S (D.diag k)
            let p := X.position (x k)
            let U := connectedComponentIn (X.position ⁻¹' Metric.ball p (2 * δ)) (x k)
            a k * 2 ≤ δ ∧
            X.area.real (U ∩ (fun u ↦ ‖X.position u - p‖) ⁻¹' Ioo (a k) (a k * 2)) <
              4 * Real.pi * a k ^ 2 ∧
            (∀ r ∈ Ioo (a k) (a k * 2), 3 / 4 * Real.pi * r ^ 2 ≤
              X.area.real (U ∩ X.position ⁻¹' Metric.ball p r)) ∧
            (32 : ℝ) ^ 3 * (∫ u in U ∩ X.position ⁻¹' Metric.closedBall p (a k * 2),
              X.secondFundamentalSq u ∂X.area) < Real.pi / 16 := by
  obtain ⟨Q, hQ, hcuts⟩ := h.nested_material_cuts_at_threshold hsel le_rfl
    (branchedConcentrationThreshold_pos d) le_rfl
  obtain ⟨D⟩ := exists_unconditional_shrinker_chart_atlas h hsel hQ hcuts
  refine ⟨Q, hQ, D, fun K hK hKQ ↦ ?_⟩
  obtain ⟨δ, hδ, δ₀, hδ₀, hev⟩ := D.exists_moving_component_annular_bounds h hsel hQ
    le_rfl ⟨branchedConcentrationThreshold_pos d, le_rfl⟩ hK hKQ
  refine ⟨δ, hδ, fun x a hx ha ht ↦ ?_⟩
  filter_upwards [hev, hx, ha, ht.eventually (eventually_lt_nhds (half_pos hδ₀.1))]
    with k hk hxk hak hsmall
  have hle : a k * 2 ≤ δ₀ := by linarith
  exact ⟨hle.trans hδ₀.2, hk (x k) hxk (a k) hak hle⟩

assert_no_sorry LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData.exists_moving_component_area_bounds
assert_no_sorry LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData.exists_moving_component_annular_bounds

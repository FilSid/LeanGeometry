module

import LeanGeometry.Ilmanen1995.AtlasCompactCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # All material and atlas points over K are covered on a single tail -/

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
    ∃ (n : ℕ) (w : Fin n → D.FiberWindow) (s : Finset D.atlas.ι) (δ : ℝ),
      0 < δ ∧ (∀ j, (w j).center ∈ K ∧ δ < (w j).radius / 4) ∧
      (∀ i, i ∈ s ↔ ∃ j q, (w j).label q = i) ∧
      (∀ p ∈ K ∩ (ν (-1)).support, ∃ j, p ∈ Metric.ball (w j).center ((w j).radius / 4) ∧
        Metric.closedBall p δ ⊆ Metric.ball (w j).center ((w j).radius / 2)) ∧
      ∀ᶠ k in atTop, (∀ j, (w j).MaterialAt k) ∧
        (∀ i ∈ s, D.tailIdx i ≤ k ∧ IsClosed (D.compSet i k) ∧
          IsOpen (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' D.atlas.U i) ∧
          IsClosedEmbedding ((D.compSet i k).domRestrict (S (D.diag k)).position)) ∧
        ∀ x, (S (D.diag k)).position x ∈ K →
          ∃ j, (S (D.diag k)).position x ∈ Metric.ball (w j).center ((w j).radius / 4) ∧
            Metric.closedBall ((S (D.diag k)).position x) δ ⊆
              Metric.ball (w j).center ((w j).radius / 2) :=
  D.exists_compact_material_cover h hsel hQ hK hKQ

-- Both preimages use the very same finite set of chart indices.
example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    {ε : ℝ} (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ s : Finset D.atlas.ι,
      D.atlas.immersion ⁻¹' K ⊆ ⋃ i ∈ s, range (D.atlas.ιMap i) ∧
      ∀ᶠ k in atTop, (∀ i ∈ s, D.tailIdx i ≤ k) ∧
        (S (D.diag k)).position ⁻¹' K ⊆ ⋃ i ∈ s, D.compSet i k := by
  obtain ⟨n, w, s, _, _, _, hs, hc, hev⟩ :=
    D.exists_compact_material_cover h hsel hQ.2.2.2.1 hK hKQ
  have hball (j : Fin n) {z : E} (hz : z ∈ Metric.ball (w j).center ((w j).radius / 4)) :
      z ∈ Metric.closedBall (w j).center (w j).radius :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (by linarith [(w j).radius_pos] : (w j).radius / 4 ≤ (w j).radius) hz)
  refine ⟨s, ?_, ?_⟩
  · intro y hy
    have hm : D.atlas.immersion y ∈ (ν (-1)).support \ Q :=
      D.range_eq ▸ mem_range_self y
    obtain ⟨j, hj, _⟩ := hc _ ⟨hy, hm.1⟩
    obtain ⟨q, hq, _⟩ := (w j).unique y (hball j hj)
    exact mem_iUnion₂.mpr ⟨_, (hs _).mpr ⟨j, q, rfl⟩, hq⟩
  filter_upwards [hev] with k hk
  refine ⟨fun i hi ↦ (hk.2.1 i hi).1, ?_⟩
  intro x hx
  obtain ⟨j, hj, _⟩ := hk.2.2 x hx
  obtain ⟨q, hq, _⟩ := (hk.1 j).unique x (hball j hj)
  exact mem_iUnion₂.mpr ⟨_, (hs _).mpr ⟨j, q, rfl⟩, hq⟩

assert_no_sorry LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData.exists_compact_material_cover

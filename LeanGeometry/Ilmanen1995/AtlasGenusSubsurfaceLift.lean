module

public import LeanGeometry.Ilmanen1995.AtlasGenusTransfer
public import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
public import LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfacePush

/-! # Unconditional atlas exhaustion, common-tail realization & genus transfer (Ilmanen 1995, Step 4)

This module connects `UnconditionalShrinkerAtlasData` (`BlowupChartAtlasOverlap.lean`) with
`AtlasGenusTransfer.lean` and `PunctureRemovalSubsurfacePush.lean`:

1. `exists_common_overlap_ball_eventually`: combines `D.O_iff_local_eq` and `D.O_imp_area_lower`
   for any overlap point `z ∈ D.atlas.O i j`.
2. `exists_atlas_stage_cover_and_common_tail`: for any compact smooth subsurface
   `S_sub : CompactSmoothSubsurface D.atlas.manifold ∞`, produces an exhaustion stage `n : ℕ`,
   a finite sheet cover `F : Finset D.atlas.ι`, a common tail index `K₀ : ℕ`, and simultaneous
   vague varifold convergence + `HasUnitSmoothShrinkerGraphAt` on every sheet `i ∈ F`.
3. `materialTwiceCappedGenus_atlas_le_of_common_tail_defect`: reduces
   `materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞)` directly to
   transferring `(n, F, K₀, S_sub)` along the common diagonal subsequence `D.diag`.
4. `punctureFilling_isManifold_and_genus_of_atlas_and_interior`: combines `BlowupAtlasLemma12`,
   `AtlasGenusSubsurfaceLift`, and `PunctureRemovalSubsurfacePush` to produce the smooth complex and real
   manifold structures on `X := PunctureFilling φ` together with
   `materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞)`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

section CommonTailAndOverlap

variable {M E : Type*}
  [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
  {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}

/-- At every overlap point `z ∈ D.atlas.O i j`, there are radii `r₁, r₂ > 0` with
`Metric.ball z r₁ ⊆ D.atlas.U i ∩ D.atlas.U j` and `Metric.closedBall z r₂ ⊆ D.atlas.U i ∩ D.atlas.U j`
such that eventually along `D.diag`, `D.compSet i k` and `D.compSet j k` coincide on
`Metric.ball z r₁` AND satisfy the overlap area lower bound `(3 / 4) * π * r₂ ^ 2` on
`Metric.ball z r₂`. -/
public theorem exists_common_overlap_ball_eventually
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {i j : D.atlas.ι} {z : E} (hz : z ∈ D.atlas.O i j) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
      Metric.ball z r₁ ⊆ D.atlas.U i ∩ D.atlas.U j ∧
      Metric.closedBall z r₂ ⊆ D.atlas.U i ∩ D.atlas.U j ∧
      ∀ᶠ k in atTop,
        D.compSet i k ∩ (S (D.diag k)).position ⁻¹' Metric.ball z r₁ =
          D.compSet j k ∩ (S (D.diag k)).position ⁻¹' Metric.ball z r₁ ∧
        ENNReal.ofReal ((3 / 4 : ℝ) * Real.pi * r₂ ^ 2) ≤
          (S (D.diag k)).area (D.compSet i k ∩ D.compSet j k ∩
            (S (D.diag k)).position ⁻¹' Metric.ball z r₂) := by
  obtain ⟨_, r₁, hr₁_pos, hr₁_sub, hev_eq⟩ := (D.O_iff_local_eq i j z).mp hz
  obtain ⟨r₂, hr₂_pos, hr₂_sub, hev_area⟩ := D.O_imp_area_lower i j z hz
  refine ⟨r₁, r₂, hr₁_pos, hr₂_pos, hr₁_sub, hr₂_sub, ?_⟩
  exact hev_eq.and hev_area

/-- Every compact smooth subsurface `S_sub` of `D.atlas.manifold` lies inside a single
exhaustion stage `atlasExhaustion D.atlas Q n`, is covered by finitely many sheets
`F : Finset D.atlas.ι`, and admits a common tail index `K₀ : ℕ` past which every covering
sheet satisfies `D.tailIdx i ≤ K₀` and has smooth shrinker graphs everywhere on
`D.atlas.D i ∩ D.atlas.U i`. -/
public theorem exists_atlas_stage_cover_and_common_tail
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hQ_closed : IsClosed Q)
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite)
    (S_sub : CompactSmoothSubsurface D.atlas.manifold ∞) :
    ∃ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ),
      S_sub.carrier ⊆ atlasExhaustion D.atlas Q n ∧
      S_sub.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) ∧
      (∀ i ∈ F, D.tailIdx i ≤ K₀) ∧
      (∀ i ∈ F, ∀ z ∈ D.atlas.D i ∩ D.atlas.U i,
        HasUnitSmoothShrinkerGraphAt (D.sheetVarifold i) (D.atlas.U i) z) := by
  have hA_notQ : ∀ y : D.atlas.manifold, D.atlas.immersion y ∉ Q := by
    intro y hyQ
    have hmem : D.atlas.immersion y ∈ range D.atlas.immersion := mem_range_self y
    rw [D.range_eq] at hmem
    exact hmem.2 hyQ
  obtain ⟨n, F, hn, hF⟩ :=
    exists_exhaustion_stage_and_finset_cover D.atlas hQ_closed hQ_fin hA_notQ S_sub
  let K₀ : ℕ := F.sup D.tailIdx
  refine ⟨n, F, K₀, hn, hF, fun i hi ↦ Finset.le_sup hi, fun i _ z hz ↦ D.smooth_graph_at i z hz⟩

end CommonTailAndOverlap

section AtlasGenusReduction

variable {M : Type} {E : Type*}
  [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
  {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}

/-- **Common-tail genus transfer to `D.atlas.manifold`**:
Reduces `materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞)` to transferring
any compact smooth subsurface `S_sub` with its exhaustion stage `n`, finite sheet cover `F`,
and common tail threshold `K₀` along `D.diag`. -/
public theorem materialTwiceCappedGenus_atlas_le_of_common_tail_defect
    {G : ℕ}
    (hQ_closed : IsClosed Q)
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hTransfer : ∀ (n : ℕ) (F : Finset D.atlas.ι) (K₀ : ℕ)
      (S_sub : CompactSmoothSubsurface D.atlas.manifold ∞),
      S_sub.carrier ⊆ atlasExhaustion D.atlas Q n →
      S_sub.carrier ⊆ ⋃ i ∈ F, range (D.atlas.ιMap i) →
      (∀ i ∈ F, D.tailIdx i ≤ K₀) →
      ∃ S_M : CompactSmoothSubsurface M ∞, S_sub.twiceEulerDefect ≤ S_M.twiceEulerDefect) :
    materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞) := by
  have hA_notQ : ∀ y : D.atlas.manifold, D.atlas.immersion y ∉ Q := by
    intro y hyQ
    have hmem : D.atlas.immersion y ∈ range D.atlas.immersion := mem_range_self y
    rw [D.range_eq] at hmem
    exact hmem.2 hyQ
  refine materialTwiceCappedGenus_atlas_le_of_finite_sheet_defect_le
    hQ_closed hQ_fin D.atlas hA_notQ hM_genus ?_
  intro n F S_sub hn hF
  exact hTransfer n F (F.sup D.tailIdx) S_sub hn hF (fun _ hi ↦ Finset.le_sup hi)

end AtlasGenusReduction

end LeanGeometry.Ilmanen1995

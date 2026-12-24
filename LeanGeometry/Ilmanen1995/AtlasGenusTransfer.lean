module

public import LeanGeometry.Ilmanen1995.BranchedEndInstance
public import LeanGeometry.Ilmanen1995.PunctureRemovalGenus
public import LeanGeometry.Ilmanen1995.ExhaustionGenusTransfer
import Mathlib.Tactic.Linarith

/-! # Atlas exhaustion & finite-sheet genus transfer (Ilmanen 1995, Theorem 1, Step 4)

This module proves the compact-sheet-cover and exhaustion genus-transfer reductions on
`A.manifold` for any `EmbeddedShrinkerChartAtlas E`:

1. `exists_finset_sheet_cover`: every compact subset `K ⊆ A.manifold` is covered by finitely
   many open sheet images `range (A.ιMap i)` (`i ∈ F : Finset A.ι`).
2. `exists_exhaustion_stage_and_finset_cover`: every compact smooth subsurface
   `S : CompactSmoothSubsurface A.manifold ∞` lies in a single stage `atlasExhaustion A Q n`
   and is simultaneously covered by finitely many sheet images `range (A.ιMap i)` (`i ∈ F`).
3. `materialTwiceCappedGenus_atlas_le_of_finite_sheet_defect_le`: reduces
   `materialTwiceCappedGenus ∞ (univ : Set A.manifold) ≤ (G : ℕ∞)` to transferring any compact
   smooth subsurface `S` with its finite sheet cover `F : Finset A.ι` and stage `n : ℕ` to
   `S_M : CompactSmoothSubsurface M ∞` satisfying `S.twiceEulerDefect ≤ S_M.twiceEulerDefect`.
4. `punctureFilling_isManifold_and_genus_relaxed`: combines `AtlasGenusTransfer` and
   `PunctureRemovalGenus` to conclude `IsManifold 𝓘(ℝ, ℂ) ∞ X`, `IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ X`,
   and `materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞)` using the strictly weaker
   defect-inequality forms of `hTransfer` and `hPuncture`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

section SheetCover

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every compact subset `K` of `A.manifold` is covered by finitely many open sheet images
`range (A.ιMap i)`. -/
public theorem exists_finset_sheet_cover
    (A : EmbeddedShrinkerChartAtlas E) {K : Set A.manifold} (hK : IsCompact K) :
    ∃ F : Finset A.ι, K ⊆ ⋃ i ∈ F, range (A.ιMap i) := by
  have hopen : ∀ i : A.ι, IsOpen (range (A.ιMap i)) := fun i ↦
    (A.ιMap_isOpenEmbedding i).isOpen_range
  have hcover : K ⊆ ⋃ i : A.ι, range (A.ιMap i) := by
    intro q _
    obtain ⟨i, a, rfl⟩ := A.ιMap_surjective q
    exact mem_iUnion.mpr ⟨i, a, rfl⟩
  exact hK.elim_finite_subcover (fun i ↦ range (A.ιMap i)) hopen hcover

/-- Every compact smooth subsurface `S` of `A.manifold` lies inside a single exhaustion stage
`atlasExhaustion A Q n` and is covered by finitely many open sheet images `range (A.ιMap i)`. -/
public theorem exists_exhaustion_stage_and_finset_cover
    (A : EmbeddedShrinkerChartAtlas E) {Q : Set E}
    (hQ_closed : IsClosed Q)
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite)
    (hA_notQ : ∀ y : A.manifold, A.immersion y ∉ Q)
    (S : CompactSmoothSubsurface A.manifold ∞) :
    ∃ (n : ℕ) (F : Finset A.ι),
      S.carrier ⊆ atlasExhaustion A Q n ∧
      S.carrier ⊆ ⋃ i ∈ F, range (A.ιMap i) := by
  have hsub : S.carrier ⊆ ⋃ n : ℕ, atlasExhaustion A Q n := by
    rw [atlasExhaustion_iUnion_eq_univ A hQ_closed hA_notQ]
    exact subset_univ _
  obtain ⟨n, hn⟩ := exists_subset_stage_of_isCompact S.isCompact_carrier
    (atlasExhaustion A Q) (atlasExhaustion_mono A Q) (atlasExhaustion_isOpen A hQ_fin) hsub
  obtain ⟨F, hF⟩ := exists_finset_sheet_cover A S.isCompact_carrier
  exact ⟨n, F, hn, hF⟩

end SheetCover

section RelaxedGenusTransfer

variable {M : Type} {E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Relaxed finite-sheet exhaustion genus transfer to `A.manifold`**:
Using the concrete exhaustion `atlasExhaustion A Q`, proves
`materialTwiceCappedGenus ∞ (univ : Set A.manifold) ≤ (G : ℕ∞)` from a defect-inequality
transfer defined on any compact smooth subsurface `S` together with a stage `n : ℕ` and
finite sheet cover `F : Finset A.ι`. -/
public theorem materialTwiceCappedGenus_atlas_le_of_finite_sheet_defect_le
    {G : ℕ} {Q : Set E}
    (hQ_closed : IsClosed Q)
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite)
    (A : EmbeddedShrinkerChartAtlas E)
    (hA_notQ : ∀ y : A.manifold, A.immersion y ∉ Q)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hTransfer : ∀ (n : ℕ) (F : Finset A.ι) (S : CompactSmoothSubsurface A.manifold ∞),
      S.carrier ⊆ atlasExhaustion A Q n →
      S.carrier ⊆ ⋃ i ∈ F, range (A.ιMap i) →
      ∃ S_M : CompactSmoothSubsurface M ∞, S.twiceEulerDefect ≤ S_M.twiceEulerDefect) :
    materialTwiceCappedGenus ∞ (univ : Set A.manifold) ≤ (G : ℕ∞) := by
  refine materialTwiceCappedGenus_le_of_exhaustion_defect_le
    (atlasExhaustion A Q) (atlasExhaustion_mono A Q)
    (atlasExhaustion_isOpen A hQ_fin)
    (atlasExhaustion_iUnion_eq_univ A hQ_closed hA_notQ)
    hM_genus ?_
  intro n S hSn
  obtain ⟨F, hF⟩ := exists_finset_sheet_cover A S.isCompact_carrier
  exact hTransfer n F S hSn hF

/-- **Smooth manifold structures and relaxed genus bound on `X := PunctureFilling φ`**:
Combines `materialTwiceCappedGenus_atlas_le_of_finite_sheet_defect_le` with
`materialTwiceCappedGenus_punctureFilling_le_of_defect_le_excision` so that both the
exhaustion transfer and the finite puncture excision need only preserve `twiceEulerDefect`
up to inequality (`≤`). -/
public theorem punctureFilling_isManifold_and_genus_relaxed
    {G : ℕ} {Q : Set E}
    (hQ_closed : IsClosed Q)
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite)
    (A : EmbeddedShrinkerChartAtlas E)
    (hA_notQ : ∀ y : A.manifold, A.immersion y ∉ Q)
    {ι : Type*} (φ : ι → 𝔻* → A.manifold)
    [ChartedSpace ℂ A.manifold] [IsManifold IC ∞ A.manifold]
    (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
      IsManifold.maximalAtlas IC ∞ A.manifold)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hTransfer : ∀ (n : ℕ) (F : Finset A.ι) (S : CompactSmoothSubsurface A.manifold ∞),
      S.carrier ⊆ atlasExhaustion A Q n →
      S.carrier ⊆ ⋃ i ∈ F, range (A.ιMap i) →
      ∃ S_M : CompactSmoothSubsurface M ∞, S.twiceEulerDefect ≤ S_M.twiceEulerDefect)
    (hExcise :
      letI : ChartedSpace Plane (PunctureFilling φ) :=
        @chartedSpacePlaneOfComplex (PunctureFilling φ) _ (PunctureFilling.chartedSpace hφ_emb)
      ∀ (S : CompactSmoothSubsurface (PunctureFilling φ) ∞) (F : Finset ι),
        (∀ i : ι, PunctureFilling.center φ i ∈ S.carrier ↔ i ∈ F) →
        ∃ S' : CompactSmoothSubsurface A.manifold ∞,
          S.twiceEulerDefect ≤ S'.twiceEulerDefect) :
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    @IsManifold ℝ _ ℂ _ _ ℂ _ IC ∞ X _ cX ∧
      @IsManifold ℝ _ Plane _ _ Plane _ IP ∞ X _ pX ∧
      @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) := by
  intro X cX pX
  let _ : ChartedSpace Plane X := pX
  have hY_genus : materialTwiceCappedGenus ∞ (univ : Set A.manifold) ≤ (G : ℕ∞) :=
    materialTwiceCappedGenus_atlas_le_of_finite_sheet_defect_le
      hQ_closed hQ_fin A hA_notQ hM_genus hTransfer
  exact ⟨PunctureFilling.isManifold hφ_emb hφ_atlas,
    isManifold_punctureFilling_plane hφ_emb hφ_atlas,
    materialTwiceCappedGenus_punctureFilling_le_of_defect_le_excision
      hφ_emb hY_genus hExcise⟩

end RelaxedGenusTransfer

end LeanGeometry.Ilmanen1995

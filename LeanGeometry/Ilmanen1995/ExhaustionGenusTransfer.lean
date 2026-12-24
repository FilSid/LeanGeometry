module

public import LeanGeometry.Ilmanen1995.CompactSurfaceGenus
public import LeanGeometry.Ilmanen1995.GenusComparison
public import LeanGeometry.Ilmanen1995.RegularBranchedLocus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exhaustion genus transfer & puncture-filling genus preservation (Ilmanen 1995, Theorem 1, Step 4)

This module proves the genus-bound transfer lemmas needed in Ilmanen 1995, Theorem 1, Step 4
(pp. 24–25):

1. **Topological invariance of `twiceEulerDefect`**:
   - `twiceEulerDefect_eq_of_homeomorph`: homeomorphic compact smooth subsurfaces with
     homeomorphic boundaries have identical `twiceEulerDefect`.
   - `twiceEulerDefect_eq_of_boundary_preserving_homeomorph`: any homeomorphism
     `e : S₁.carrier ≃ₜ S₂.carrier` mapping `S₁.boundary` onto `S₂.boundary` preserves
     `twiceEulerDefect`.
2. **Exhaustion genus transfer (`Y_k ≃ₘ^∞ θ_Y⁻¹(F_k) ↪ Y`)**:
   - `materialTwiceCappedGenus_le_of_exhaustion`: if `Y` has an increasing open exhaustion
     `U : ℕ → Set Y` (`⋃ i, U i = univ`) such that every compact smooth subsurface inside
     some stage `U k` has `twiceEulerDefect ≤ (G : ℤ)`, then
     `materialTwiceCappedGenus n (univ : Set Y) ≤ (G : ℕ∞)`.
   - `materialTwiceCappedGenus_le_of_exhaustion_homeomorph`: if every compact smooth
     subsurface `S` of `Y` inside some stage `U k` admits a boundary-preserving homeomorph
     to a compact smooth subsurface `S_M` of `M`, and
     `materialTwiceCappedGenus n (univ : Set M) ≤ (G : ℕ∞)`, then
     `materialTwiceCappedGenus n (univ : Set Y) ≤ (G : ℕ∞)`.
   - `materialTwiceCappedGenus_le_of_subsurface_embedding`: if every compact smooth
     subsurface `S` of `Y` has `S.twiceEulerDefect ≤ S'.twiceEulerDefect` for some compact
     smooth subsurface `S'` of `M` (e.g. via the Step 4 diffeomorphism `Y_k ≃ₘ^∞ θ_Y⁻¹(F_k)`
     or seam-disk modification), then `materialTwiceCappedGenus n (univ : Set Y) ≤ (G : ℕ∞)`.
3. **Puncture-filling genus preservation (`Y ↪ X`)**:
   - `cappedGenusDefect_puncture_eq`: `cappedGenusDefect c (b + k) (χ - k) = cappedGenusDefect c b χ`.
   - `twiceEulerDefect_eq_of_puncture_removal`: removing `k` open coordinate disks from a
     compact smooth subsurface `S` preserves `twiceEulerDefect` identically.
   - `materialTwiceCappedGenus_le_of_puncture_removal`: if every compact smooth subsurface
     `S` of `X` yields (after removing `k` small open coordinate disks around finitely many
     added puncture centers) a compact smooth subsurface `S'` of `Y` with identical component
     count, `+k` boundary components, and `-k` Euler characteristic, then
     `materialTwiceCappedGenus n (univ : Set Y) ≤ (G : ℕ∞)` implies
     `materialTwiceCappedGenus n (univ : Set X) ≤ (G : ℕ∞)`.
   - `materialTwiceCappedGenus_le_of_defect_le_puncture_removal`: relaxed inequality version
     (`S.twiceEulerDefect ≤ S'.twiceEulerDefect`).
4. **Composition with `EmbeddedShrinkerChartAtlas`** (from `RegularBranchedLocus.lean`):
   - `EmbeddedShrinkerChartAtlas.materialTwiceCappedGenus_le`
   - `EmbeddedShrinkerChartAtlas.materialTwiceCappedGenus_puncture_le`
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section TopologicalInvariance

universe u

variable {M Y : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  [TopologicalSpace Y] [ChartedSpace Plane Y] {n : ℕ∞ω}

/-- Homeomorphic compact smooth subsurfaces with homeomorphic boundaries have
identical `twiceEulerDefect`. -/
public theorem twiceEulerDefect_eq_of_homeomorph
    (S₁ : CompactSmoothSubsurface M n) (S₂ : CompactSmoothSubsurface Y n)
    (eC : S₁.carrier ≃ₜ S₂.carrier) (eB : S₁.boundary ≃ₜ S₂.boundary) :
    S₁.twiceEulerDefect = S₂.twiceEulerDefect := by
  have hc : Nat.card (ConnectedComponents S₁.carrier) =
      Nat.card (ConnectedComponents S₂.carrier) :=
    Nat.card_congr (connectedComponentsHomeomorph eC).toEquiv
  have hb : Nat.card (ConnectedComponents S₁.boundary) =
      Nat.card (ConnectedComponents S₂.boundary) :=
    Nat.card_congr (connectedComponentsHomeomorph eB).toEquiv
  have hχ : materialEulerCharacteristic S₁.carrier =
      materialEulerCharacteristic S₂.carrier :=
    materialEulerCharacteristic_congr eC
  unfold CompactSmoothSubsurface.twiceEulerDefect
  rw [hc, hb, hχ]

/-- Any homeomorphism between carriers of two compact smooth subsurfaces that
maps one manifold boundary onto the other preserves `twiceEulerDefect`. -/
public theorem twiceEulerDefect_eq_of_boundary_preserving_homeomorph
    (S₁ : CompactSmoothSubsurface M n) (S₂ : CompactSmoothSubsurface Y n)
    (e : S₁.carrier ≃ₜ S₂.carrier)
    (hB : ∀ p : S₁.carrier, e p ∈ S₂.boundary ↔ p ∈ S₁.boundary) :
    S₁.twiceEulerDefect = S₂.twiceEulerDefect := by
  let eB : S₁.boundary ≃ₜ S₂.boundary :=
    { toFun := fun p ↦ ⟨e p.val, (hB p.val).mpr p.property⟩
      invFun := fun q ↦ ⟨e.symm q.val, (hB (e.symm q.val)).mp (by
        simpa only [Homeomorph.apply_symm_apply] using q.property)⟩
      left_inv := fun p ↦ Subtype.ext (e.symm_apply_apply p.val)
      right_inv := fun q ↦ Subtype.ext (e.apply_symm_apply q.val)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact twiceEulerDefect_eq_of_homeomorph S₁ S₂ e eB

end TopologicalInvariance

section ExhaustionTransfer

universe u

variable {M Y : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  [TopologicalSpace Y] [ChartedSpace Plane Y] {n : ℕ∞ω}

/-- Genus bound from an increasing open exhaustion: if `⋃ i, U i = univ` and every
stage has `materialTwiceCappedGenus n (U i) ≤ (G : ℕ∞)`, then the entire manifold `Y`
satisfies `materialTwiceCappedGenus n (univ : Set Y) ≤ (G : ℕ∞)`. -/
public theorem materialTwiceCappedGenus_le_of_exhaustion
    (U : ℕ → Set Y) (hU : Monotone U) (hOpen : ∀ i, IsOpen (U i))
    (hCover : (⋃ i, U i) = univ) {G : ℕ}
    (hStage : ∀ i, materialTwiceCappedGenus n (U i) ≤ (G : ℕ∞)) :
    materialTwiceCappedGenus n (univ : Set Y) ≤ (G : ℕ∞) := by
  rw [← hCover, materialTwiceCappedGenus_iUnion_of_monotone U hU hOpen]
  exact iSup_le hStage

/-- Exhaustion genus transfer via boundary-preserving homeomorphisms: if `Y` is covered
by an increasing sequence of open sets `U i` and every compact smooth subsurface `S` of `Y`
lying in some stage `U i` is homeomorphic (preserving boundary) to a compact smooth
subsurface `S_M` of `M`, then `materialTwiceCappedGenus n (univ : Set M) ≤ (G : ℕ∞)`
implies `materialTwiceCappedGenus n (univ : Set Y) ≤ (G : ℕ∞)`. -/
public theorem materialTwiceCappedGenus_le_of_exhaustion_homeomorph
    (U : ℕ → Set Y) (hU : Monotone U) (hOpen : ∀ i, IsOpen (U i))
    (hCover : (⋃ i, U i) = univ) {G : ℕ}
    (hM : materialTwiceCappedGenus n (univ : Set M) ≤ (G : ℕ∞))
    (hTransfer : ∀ i, ∀ S : CompactSmoothSubsurface Y n, S.carrier ⊆ U i →
      ∃ (S_M : CompactSmoothSubsurface M n) (e : S.carrier ≃ₜ S_M.carrier),
        ∀ p : S.carrier, e p ∈ S_M.boundary ↔ p ∈ S.boundary) :
    materialTwiceCappedGenus n (univ : Set Y) ≤ (G : ℕ∞) := by
  refine materialTwiceCappedGenus_le_of_exhaustion U hU hOpen hCover fun i ↦ ?_
  rw [materialTwiceCappedGenus_le_nat_iff]
  intro S hSU
  obtain ⟨S_M, e, hB⟩ := hTransfer i S hSU
  rw [twiceEulerDefect_eq_of_boundary_preserving_homeomorph S S_M e hB]
  exact (materialTwiceCappedGenus_le_nat_iff (univ : Set M) G).mp hM S_M (subset_univ _)

/-- General defect-monotonicity genus transfer across an exhaustion: if every compact
smooth subsurface `S` of `Y` contained in some stage `U i` admits a compact smooth
subsurface `S_M` of `M` with `S.twiceEulerDefect ≤ S_M.twiceEulerDefect`, then
`materialTwiceCappedGenus n (univ : Set M) ≤ (G : ℕ∞)` implies
`materialTwiceCappedGenus n (univ : Set Y) ≤ (G : ℕ∞)`. -/
public theorem materialTwiceCappedGenus_le_of_exhaustion_defect_le
    (U : ℕ → Set Y) (hU : Monotone U) (hOpen : ∀ i, IsOpen (U i))
    (hCover : (⋃ i, U i) = univ) {G : ℕ}
    (hM : materialTwiceCappedGenus n (univ : Set M) ≤ (G : ℕ∞))
    (hTransfer : ∀ i, ∀ S : CompactSmoothSubsurface Y n, S.carrier ⊆ U i →
      ∃ S_M : CompactSmoothSubsurface M n, S.twiceEulerDefect ≤ S_M.twiceEulerDefect) :
    materialTwiceCappedGenus n (univ : Set Y) ≤ (G : ℕ∞) := by
  refine materialTwiceCappedGenus_le_of_exhaustion U hU hOpen hCover fun i ↦ ?_
  rw [materialTwiceCappedGenus_le_nat_iff]
  intro S hSU
  obtain ⟨S_M, hle⟩ := hTransfer i S hSU
  exact hle.trans ((materialTwiceCappedGenus_le_nat_iff (univ : Set M) G).mp hM S_M (subset_univ _))

end ExhaustionTransfer

section PunctureFillingGenus

/-- Removing `k` open disks increases the boundary count by `k` and decreases the
Euler characteristic by `k`, leaving `cappedGenusDefect` strictly unchanged. -/
public theorem cappedGenusDefect_puncture_eq (c b k : ℕ) (χ : ℤ) :
    cappedGenusDefect c (b + k) (χ - (k : ℤ)) = cappedGenusDefect c b χ := by
  unfold cappedGenusDefect
  push_cast
  ring

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace Plane Y]
  [TopologicalSpace X] [ChartedSpace Plane X] {n : ℕ∞ω}

/-- Removing `k` disjoint open coordinate disks from a compact smooth subsurface `S`
produces a compact smooth subsurface `S'` with the same component count, `+k` boundary
components, and `-k` Euler characteristic, so `S.twiceEulerDefect = S'.twiceEulerDefect`. -/
public theorem twiceEulerDefect_eq_of_puncture_removal
    (S : CompactSmoothSubsurface X n) (S' : CompactSmoothSubsurface Y n) (k : ℕ)
    (hcomp : Nat.card (ConnectedComponents S'.carrier) =
      Nat.card (ConnectedComponents S.carrier))
    (hbdy : Nat.card (ConnectedComponents S'.boundary) =
      Nat.card (ConnectedComponents S.boundary) + k)
    (heuler : materialEulerCharacteristic S'.carrier =
      materialEulerCharacteristic S.carrier - (k : ℤ)) :
    S.twiceEulerDefect = S'.twiceEulerDefect := by
  unfold CompactSmoothSubsurface.twiceEulerDefect
  rw [hcomp, hbdy, heuler]
  omega

/-- Puncture-filling genus preservation: if `X` is obtained by filling punctured-disk ends
of a smooth 2-manifold `Y`, so that removing tiny disjoint open coordinate disks around the
finitely many punctures inside any compact smooth subsurface `S` of `X` yields a compact
smooth subsurface `S'` of `Y` with identical component count, `+k` boundary components, and
`-k` Euler characteristic, then `materialTwiceCappedGenus n (univ : Set Y) ≤ (G : ℕ∞)`
implies `materialTwiceCappedGenus n (univ : Set X) ≤ (G : ℕ∞)`. -/
public theorem materialTwiceCappedGenus_le_of_puncture_removal {G : ℕ}
    (hY : materialTwiceCappedGenus n (univ : Set Y) ≤ (G : ℕ∞))
    (hPuncture : ∀ S : CompactSmoothSubsurface X n,
      ∃ (S' : CompactSmoothSubsurface Y n) (k : ℕ),
        Nat.card (ConnectedComponents S'.carrier) = Nat.card (ConnectedComponents S.carrier) ∧
        Nat.card (ConnectedComponents S'.boundary) = Nat.card (ConnectedComponents S.boundary) + k ∧
        materialEulerCharacteristic S'.carrier = materialEulerCharacteristic S.carrier - (k : ℤ)) :
    materialTwiceCappedGenus n (univ : Set X) ≤ (G : ℕ∞) := by
  rw [materialTwiceCappedGenus_le_nat_iff]
  intro S _
  obtain ⟨S', k, hc, hb, hχ⟩ := hPuncture S
  rw [twiceEulerDefect_eq_of_puncture_removal S S' k hc hb hχ]
  exact (materialTwiceCappedGenus_le_nat_iff (univ : Set Y) G).mp hY S' (subset_univ _)

/-- Relaxed inequality version of puncture-filling genus preservation: whenever every
compact smooth subsurface `S` of `X` admits a punctured subsurface `S'` of `Y` with
`S.twiceEulerDefect ≤ S'.twiceEulerDefect` (e.g. when a disk removal increases boundary
components by `≥ k` or changes component count by at most `0`), the global genus bound
`≤ (G : ℕ∞)` transfers from `Y` to `X`. -/
public theorem materialTwiceCappedGenus_le_of_defect_le_puncture_removal {G : ℕ}
    (hY : materialTwiceCappedGenus n (univ : Set Y) ≤ (G : ℕ∞))
    (hPuncture : ∀ S : CompactSmoothSubsurface X n,
      ∃ S' : CompactSmoothSubsurface Y n, S.twiceEulerDefect ≤ S'.twiceEulerDefect) :
    materialTwiceCappedGenus n (univ : Set X) ≤ (G : ℕ∞) := by
  rw [materialTwiceCappedGenus_le_nat_iff]
  intro S _
  obtain ⟨S', hle⟩ := hPuncture S
  exact hle.trans ((materialTwiceCappedGenus_le_nat_iff (univ : Set Y) G).mp hY S' (subset_univ _))

end PunctureFillingGenus

section AtlasComposition

variable {E : Type*} {M : Type} {X : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace Plane M]
  [TopologicalSpace X] [ChartedSpace Plane X]

/-- Genus bound transfer from the approximating slices `M` directly to the glued smooth
2-manifold `A.manifold` of an `EmbeddedShrinkerChartAtlas E`. -/
public theorem EmbeddedShrinkerChartAtlas.materialTwiceCappedGenus_le
    (A : EmbeddedShrinkerChartAtlas E)
    (U : ℕ → Set A.manifold) (hU : Monotone U) (hOpen : ∀ i, IsOpen (U i))
    (hCover : (⋃ i, U i) = univ) {G : ℕ}
    (hM : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hTransfer : ∀ i, ∀ S : CompactSmoothSubsurface A.manifold ∞, S.carrier ⊆ U i →
      ∃ (S_M : CompactSmoothSubsurface M ∞) (e : S.carrier ≃ₜ S_M.carrier),
        ∀ p : S.carrier, e p ∈ S_M.boundary ↔ p ∈ S.boundary) :
    materialTwiceCappedGenus ∞ (univ : Set A.manifold) ≤ (G : ℕ∞) :=
  materialTwiceCappedGenus_le_of_exhaustion_homeomorph U hU hOpen hCover hM hTransfer

/-- End-to-end genus bound transfer from `M` through the glued regular 2-manifold
`A.manifold` to its puncture-filled completion `X`. -/
public theorem EmbeddedShrinkerChartAtlas.materialTwiceCappedGenus_puncture_le
    (A : EmbeddedShrinkerChartAtlas E)
    (U : ℕ → Set A.manifold) (hU : Monotone U) (hOpen : ∀ i, IsOpen (U i))
    (hCover : (⋃ i, U i) = univ) {G : ℕ}
    (hM : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hTransfer : ∀ i, ∀ S : CompactSmoothSubsurface A.manifold ∞, S.carrier ⊆ U i →
      ∃ (S_M : CompactSmoothSubsurface M ∞) (e : S.carrier ≃ₜ S_M.carrier),
        ∀ p : S.carrier, e p ∈ S_M.boundary ↔ p ∈ S.boundary)
    (hPuncture : ∀ S : CompactSmoothSubsurface X ∞,
      ∃ (S' : CompactSmoothSubsurface A.manifold ∞) (k : ℕ),
        Nat.card (ConnectedComponents S'.carrier) = Nat.card (ConnectedComponents S.carrier) ∧
        Nat.card (ConnectedComponents S'.boundary) = Nat.card (ConnectedComponents S.boundary) + k ∧
        materialEulerCharacteristic S'.carrier = materialEulerCharacteristic S.carrier - (k : ℤ)) :
    materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞) :=
  materialTwiceCappedGenus_le_of_puncture_removal
    (A.materialTwiceCappedGenus_le U hU hOpen hCover hM hTransfer) hPuncture

end AtlasComposition

end LeanGeometry.Ilmanen1995

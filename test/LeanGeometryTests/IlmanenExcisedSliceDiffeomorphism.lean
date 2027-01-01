module

import LeanGeometry.Ilmanen1995.ExcisedSliceDiffeomorphism
import Mathlib.Util.AssertNoSorry

/-! # One sequence from the selected flow to the punctured regular atlas -/

namespace LeanGeometryTests.IlmanenExcisedSliceDiffeomorphism

open LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open ProperImmersedSurfaceSlice
open scoped Classical ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M : Type} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {θ : E → ℝ} {C L : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}
    {m : ℝ → Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ}

example
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hd : d ≤ L) :
    ∃ Q, ∃ D : UnconditionalShrinkerAtlasData M E S W ν θ Q,
    ∃ j : ℕ → ℕ, StrictMono (D.diag ∘ j) ∧ ∃ cap R r K,
      IsExcisedMaterialSequence Q cap (fun n ↦ (S (D.diag (j n))).position)
        D.atlas.immersion R r K ∧
      ∀ n, OpenPartsDiffeomorphic (D.atlas.immersion ⁻¹' (ball 0 (R n) \ Q))
        ((S (D.diag (j n))).position ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q))) := by
  let _ : W.Regular := h.2.1
  obtain ⟨Q, hQ, D, _, hnested⟩ := h.exists_atlas_with_nested_cuts hsel hd
  obtain ⟨j, hj, cap, R, r, K, _, hseq, hcmp⟩ := D.exists_excised_slice_diffeomorphism
    (X := fun i ↦ (S (D.diag i)).position)
    h hsel hQ hd ⟨branchedConcentrationThreshold_pos L, le_rfl⟩ hnested
    (Diffeomorph.refl IP M ∞) (fun _ ↦ rfl)
    (fun i ↦ (hsel.1.2.2.2.1 (D.diag i)).2.2.2.2.1) (fun i ↦ (S (D.diag i)).proper)
    D.atlas.contMDiff_immersion (fun U ho _ ↦ by
      have hv := ho.preimage D.atlas.continuous_immersion
      refine ⟨hv, hv, ?_⟩
      let V : Opens D.atlas.manifold := ⟨_, hv⟩
      exact ⟨Diffeomorph.refl IP V ∞⟩)
  refine ⟨Q, D, j, D.strictMono_diag.comp hj, cap, R, r, K, hseq, fun n ↦ ?_⟩
  have ha := (hcmp n).symm
  rw [hseq.open_part] at ha
  exact ha

example
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hd : d ≤ L) :
    ∃ Q, ∃ D : UnconditionalShrinkerAtlasData M E S W ν θ Q,
    ∃ j : ℕ → ℕ, StrictMono (D.diag ∘ j) ∧ ∃ cap R r K,
      IsExcisedMaterialSequence Q cap (fun n ↦ (S (D.diag (j n))).position)
        D.atlas.immersion R r K ∧
      ∀ n, let U := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
        OpenPartsDiffeomorphic ((S (D.diag (j n))).position ⁻¹' U) (D.atlas.immersion ⁻¹' U) ∧
        OpenPartsDiffeomorphic (D.atlas.immersion ⁻¹' U)
          (D.atlas.immersion ⁻¹' (ball 0 (R n) \ Q)) := by
  let _ : W.Regular := h.2.1
  obtain ⟨Q, hQ, D, _, hnested⟩ := h.exists_atlas_with_nested_cuts hsel hd
  obtain ⟨j, hj, cap, R, r, K, _, hseq, hcmp⟩ := D.exists_matched_slice_diffeomorphisms
    (X := fun i ↦ (S (D.diag i)).position)
    h hsel hQ hd ⟨branchedConcentrationThreshold_pos L, le_rfl⟩ hnested
    (Diffeomorph.refl IP M ∞) (fun _ ↦ rfl)
    (fun i ↦ (hsel.1.2.2.2.1 (D.diag i)).2.2.2.2.1) (fun i ↦ (S (D.diag i)).proper)
    D.atlas.contMDiff_immersion (fun U ho _ ↦ by
      have hv := ho.preimage D.atlas.continuous_immersion
      refine ⟨hv, hv, ?_⟩
      let V : Opens D.atlas.manifold := ⟨_, hv⟩
      exact ⟨Diffeomorph.refl IP V ∞⟩)
  refine ⟨Q, D, j, D.strictMono_diag.comp hj, cap, R, r, K, hseq, fun n ↦ ?_⟩
  have ha := hcmp n
  rw [hseq.open_part] at ha
  exact ha

example
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hd : d ≤ L) :
    ∃ Q, ∃ D : UnconditionalShrinkerAtlasData M E S W ν θ Q,
    ∀ bound : E → ℝ, (∀ q ∈ Q, 0 < bound q) →
    ∃ j : ℕ → ℕ, StrictMono (D.diag ∘ j) ∧ ∃ cap R r K,
      IsExcisedMaterialSequence Q cap (fun n ↦ (S (D.diag (j n))).position)
        D.atlas.immersion R r K ∧
      (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
        r n q < bound q) ∧
      (∀ n, HasSmallProjectedCut D.atlas (S (D.diag (j n))).position
        (closedBall 0 (R n) \ ⋃ q ∈ Q, ball q (r n q))
        (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)) (1 / R n)) ∧
      ∀ n, let U := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
        OpenPartsDiffeomorphic ((S (D.diag (j n))).position ⁻¹' U) (D.atlas.immersion ⁻¹' U) ∧
        OpenPartsDiffeomorphic (D.atlas.immersion ⁻¹' U)
          (D.atlas.immersion ⁻¹' (ball 0 (R n) \ Q)) := by
  let _ : W.Regular := h.2.1
  obtain ⟨Q, hQ, D, _, hnested⟩ := h.exists_atlas_with_nested_cuts hsel hd
  refine ⟨Q, D, ?_⟩
  intro bound hbound
  obtain ⟨j, hj, cap, R, r, K, _, hseq, hr, hp, hcmp⟩ := D.exists_small_projected_cuts_below
    (X := fun i ↦ (S (D.diag i)).position)
    h hsel hQ hd ⟨branchedConcentrationThreshold_pos L, le_rfl⟩ hnested
    (Diffeomorph.refl IP M ∞) (fun _ ↦ rfl)
    (fun i ↦ (hsel.1.2.2.2.1 (D.diag i)).2.2.2.2.1) (fun i ↦ (S (D.diag i)).proper)
    D.atlas.contMDiff_immersion (fun U ho _ ↦ by
      have hv := ho.preimage D.atlas.continuous_immersion
      refine ⟨hv, hv, ?_⟩
      let V : Opens D.atlas.manifold := ⟨_, hv⟩
      exact ⟨Diffeomorph.refl IP V ∞⟩) bound hbound
  refine ⟨j, D.strictMono_diag.comp hj, cap, R, r, K, hseq, hr, hp, fun n ↦ ?_⟩
  have ha := hcmp n
  rw [hseq.open_part] at ha
  exact ha

assert_no_sorry UnconditionalShrinkerAtlasData.exists_small_projected_cuts_below
assert_no_sorry UnconditionalShrinkerAtlasData.exists_projected_cuts_below
assert_no_sorry UnconditionalShrinkerAtlasData.exists_matched_slice_diffeomorphisms_below
assert_no_sorry UnconditionalShrinkerAtlasData.exists_matched_slice_diffeomorphisms

assert_no_sorry UnconditionalShrinkerAtlasData.eventually_exists_excised_slice_diffeomorphism
assert_no_sorry UnconditionalShrinkerAtlasData.exists_excised_slice_diffeomorphism

end LeanGeometryTests.IlmanenExcisedSliceDiffeomorphism

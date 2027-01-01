module

import LeanGeometry.Ilmanen1995.ExcisedComparisonSequence
import Mathlib.Util.AssertNoSorry

/-! # Compose the material comparison with the end comparison before extraction -/

namespace LeanGeometryTests.IlmanenExcisedComparisonSequence

open LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section PredicateExtraction

variable {M N E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace N] [ChartedSpace Plane N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [IsManifold IP ∞ M] [ProperSpace E]
    {Q : Set E} {cap : E → ℝ} {X : ℕ → M → E} {Y : N → E}

-- Test the full public type, including dependence on the original index.
example (P : ℕ → ℝ → (E → ℝ) → Prop)
    (hfin : ∀ L : ℝ, 0 ≤ L → (Q ∩ closedBall 0 L).Finite)
    (hclosed : IsClosed Q) (hcap : ∀ q ∈ Q, 0 < cap q)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hproper : ∀ j, IsProperMap (X j))
    (hcomp : ∀ Z a b δ, ExcisedSliceBuffer Q cap Z a b δ →
      ∃ᶠ j in atTop, ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
        (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
          IsRegularSeamFreeSphere (X j) Y t c s 0 R ∧
          ∀ q ∈ Z, IsRegularSeamFreeSphere (X j) Y t c s q (r q)) ∧
        P j R r) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ R r K,
      IsExcisedMaterialSequence Q cap (X ∘ j) Y R r K ∧
      ∀ n, P (j n) (R n) (r n) :=
  exists_excisedComparisonSequence_with_predicate (X := X) (Y := Y)
    P hfin hclosed hcap hX hproper hcomp

-- A comparison on both ambient domains survives extraction at the same
-- slice index as the compact material carrier and its open part.
example (Comparison : ℕ → Set E → Set E → Prop)
    (hfin : ∀ L : ℝ, 0 ≤ L → (Q ∩ closedBall 0 L).Finite)
    (hclosed : IsClosed Q) (hcap : ∀ q ∈ Q, 0 < cap q)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hproper : ∀ j, IsProperMap (X j))
    (hcomp : ∀ Z a b δ, ExcisedSliceBuffer Q cap Z a b δ →
      ∃ᶠ j in atTop, ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
        (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
          IsRegularSeamFreeSphere (X j) Y t c s 0 R ∧
          ∀ q ∈ Z, IsRegularSeamFreeSphere (X j) Y t c s q (r q)) ∧
        Comparison j (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q))
          (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q))) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ R r K,
      IsExcisedMaterialSequence Q cap (X ∘ j) Y R r K ∧
      ∀ n,
        let C := closedBall (0 : E) (R n) \ ⋃ q ∈ Q, ball q (r n q)
        let O := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
        Comparison (j n) C O ∧
        (K n).carrier = X (j n) ⁻¹' C ∧
        (K n).carrier \ (K n).ambientBoundary = X (j n) ⁻¹' O := by
  obtain ⟨j, hj, R, r, K, hseq, hcmp⟩ :=
    exists_excisedComparisonSequence_with_predicate (X := X) (Y := Y)
      (fun i R r ↦
        Comparison i (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q))
          (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)))
      hfin hclosed hcap hX hproper hcomp
  refine ⟨j, hj, R, r, K, hseq, ?_⟩
  intro n
  exact ⟨hcmp n, hseq.carrier n, hseq.open_part n⟩

assert_no_sorry exists_excisedComparisonSequence_with_predicate

end PredicateExtraction

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}

-- The input comparisons have positive inner radii on both sides. The limit
-- comparison removes precisely these holes on the original plane atlas.
example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hmat : ∀ cap Z a b δ, ExcisedSliceBuffer Q cap Z a b δ →
      ∃ᶠ j in atTop, ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
        (∃ (ι : Type) (u : Finset ι) (c : ι → E) (s : ι → ℝ),
          IsRegularSeamFreeSphere (S (D.diag j)).position D.atlas.immersion u c s 0 R ∧
          ∀ q ∈ Z, IsRegularSeamFreeSphere (S (D.diag j)).position D.atlas.immersion
            u c s q (r q)) ∧
        OpenPartsDiffeomorphic
          ((S (D.diag j)).position ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)))
          (D.atlas.immersion ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)))) :
    ∃ j : ℕ → ℕ, ∃ cap R r L, StrictMono j ∧ StrictMono (D.diag ∘ j) ∧
      IsExcisedMaterialSequence Q cap (fun n ↦ (S (D.diag (j n))).position) D.atlas.immersion
        R r L ∧
      ∀ n, OpenPartsDiffeomorphic ((L n).carrier \ (L n).ambientBoundary)
        (D.atlas.immersion ⁻¹' (ball 0 (R n) \ Q)) := by
  obtain ⟨cap, hcap, hend⟩ := D.exists_end_comparison h hsel hQ
  obtain ⟨j, hj, R, r, L, hseq, hcmp⟩ := exists_excisedComparisonSequence
    (X := fun j ↦ (S (D.diag j)).position) (Y := D.atlas.immersion)
    (fun R hR ↦ (hQ.2.2.2.2.2.1 R hR).1) hQ.2.2.2.1 hcap
    (fun j ↦ (hsel.1.2.2.2.1 (D.diag j)).2.2.2.2.1)
    (fun j ↦ (S (D.diag j)).proper) (by
      intro Z a b δ H
      apply (hmat cap Z a b δ H).mono
      rintro j ⟨R, hR, r, hr, hreg, hd⟩
      obtain ⟨V, U, hV, hU, e, _⟩ := hend H hR hr
      refine ⟨R, hR, r, hr, hreg, hd.trans ?_⟩
      rw [← hV, ← hU]
      exact ⟨V.isOpen, U.isOpen, ⟨e⟩⟩)
  exact ⟨j, cap, R, r, L, hj, D.strictMono_diag.comp hj, hseq, hcmp⟩

-- Keep the positive holes in the comparison target.
example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hmat : ∀ cap Z a b δ, ExcisedSliceBuffer Q cap Z a b δ →
      ∃ᶠ j in atTop, ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
        (∃ (ι : Type) (u : Finset ι) (c : ι → E) (s : ι → ℝ),
          IsRegularSeamFreeSphere (S (D.diag j)).position D.atlas.immersion u c s 0 R ∧
          ∀ q ∈ Z, IsRegularSeamFreeSphere (S (D.diag j)).position D.atlas.immersion
            u c s q (r q)) ∧
        OpenPartsDiffeomorphic
          ((S (D.diag j)).position ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)))
          (D.atlas.immersion ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)))) :
    ∃ j : ℕ → ℕ, ∃ cap R r L, StrictMono j ∧ StrictMono (D.diag ∘ j) ∧
      IsExcisedMaterialSequence Q cap (fun n ↦ (S (D.diag (j n))).position) D.atlas.immersion
        R r L ∧
      ∀ n, OpenPartsDiffeomorphic ((L n).carrier \ (L n).ambientBoundary)
        (D.atlas.immersion ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q))) := by
  obtain ⟨cap, hcap, _⟩ := D.exists_end_comparison h hsel hQ
  obtain ⟨j, hj, R, r, L, hseq, hcmp⟩ := exists_excisedComparisonSequence_with_target
    (X := fun j ↦ (S (D.diag j)).position) (Y := D.atlas.immersion)
    (fun R r ↦ D.atlas.immersion ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)))
    (fun R hR ↦ (hQ.2.2.2.2.2.1 R hR).1) hQ.2.2.2.1 hcap
    (fun j ↦ (hsel.1.2.2.2.1 (D.diag j)).2.2.2.2.1)
    (fun j ↦ (S (D.diag j)).proper) (hmat cap)
  exact ⟨j, cap, R, r, L, hj, D.strictMono_diag.comp hj, hseq, hcmp⟩

assert_no_sorry exists_excisedComparisonSequence_with_target

assert_no_sorry exists_excisedComparisonSequence

end LeanGeometryTests.IlmanenExcisedComparisonSequence

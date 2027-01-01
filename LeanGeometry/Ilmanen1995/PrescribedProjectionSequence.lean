module

public import LeanGeometry.Ilmanen1995.ProjectionRestriction
public import LeanGeometry.Ilmanen1995.PrescribedDiskAssignment
public import LeanGeometry.Ilmanen1995.ExcisedComparisonSequence
public import LeanGeometry.Ilmanen1995.ExcisedWindowExhaustion

/-! # Exhaustion incorporating a prescribed vanishing family of exceptions

Ilmanen (1995), pp. 24–25. Allow the collection of material exceptions
to vary with the slice. A small sum of image diameters suffices. The same
regular radii are used for the prescribed sets, the enlargement disks,
the comparison of the two interiors and the final adjustment.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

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
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {M' N : Type*} [TopologicalSpace M'] [ChartedSpace Plane M'] [LindelofSpace M']
    [IsManifold IP ∞ M'] [TopologicalSpace N] [ChartedSpace Plane N] [LindelofSpace N]
    [IsManifold IP ∞ N] {X : ℕ → M' → E} {f : N → E}

/-- A diagonal subsequence with monotone exhaustion radii and the full
disk assignment on each cut. At a given index the family can overlap and
its size need not be bounded uniformly in the sequence. -/
public theorem exists_prescribed_projection_sequence
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    (u : Diffeomorph IP IP M M' ∞) (hu : ∀ j, (S (D.diag j)).position = X j ∘ u)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hproper : ∀ j, IsProperMap (X j))
    (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    {cap : E → ℝ} (hcap : ∀ q ∈ Q, 0 < cap q)
    {γ : ℕ → Type} [∀ j, Fintype (γ j)] (E₀ : ∀ j, γ j → Set M')
    (hE : ∀ᶠ j in atTop, ∀ i, IsPreconnected (E₀ j i) ∧ Bornology.IsBounded (X j '' E₀ j i))
    (hdiam : Tendsto (fun j ↦ ∑ i, Metric.diam (X j '' E₀ j i)) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ R r K,
      IsExcisedMaterialSequence Q cap (X ∘ j) f R r K ∧
      ∀ n,
        let C := closedBall (0 : E) (R n) \ ⋃ q ∈ Q, ball q (r n q)
        let O := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
        ∃ (K₃ : Set D.atlas.manifold) (S₀ : D.atlas.ProjectionStarCover K₃)
            (l : ℕ) (W₀ : Fin l → Set D.atlas.manifold) (lab : Fin l → D.atlas.ι) (ξ : ℝ),
          IsCompact K₃ ∧ (∀ i, IsOpen (W₀ i)) ∧ K₃ ⊆ ⋃ i, W₀ i ∧
          (∀ i, W₀ i ⊆ range (D.atlas.ιMap (lab i))) ∧ ξ ∈ Ioc 0 (1 / R n) ∧
          HasPrescribedProjectedCut S₀ (X (j n)) C O ξ ξ W₀
            (fun i ↦ u '' D.compSet (lab i) (j n)) (E₀ (j n)) := by
  apply exists_excisedComparisonSequence_with_predicate (X := X) (Y := f)
    (fun i R r ↦
      let C := closedBall (0 : E) R \ ⋃ q ∈ Q, ball q (r q)
      let O := ball (0 : E) R \ ⋃ q ∈ Q, closedBall q (r q)
      ∃ (K₃ : Set D.atlas.manifold) (S₀ : D.atlas.ProjectionStarCover K₃)
          (l : ℕ) (W₀ : Fin l → Set D.atlas.manifold) (lab : Fin l → D.atlas.ι) (ξ : ℝ),
        IsCompact K₃ ∧ (∀ i, IsOpen (W₀ i)) ∧ K₃ ⊆ ⋃ i, W₀ i ∧
        (∀ i, W₀ i ⊆ range (D.atlas.ιMap (lab i))) ∧ ξ ∈ Ioc 0 (1 / R) ∧
        HasPrescribedProjectedCut S₀ (X i) C O ξ ξ W₀ (fun j ↦ u '' D.compSet (lab j) i) (E₀ i))
    (fun R hR ↦ (hQ.2.2.2.2.2.1 R hR).1) hQ.2.2.2.1 hcap hX hproper
  intro Z a b δ H
  have hb := one_div_pos.mpr (H.a_pos.trans H.lt)
  obtain ⟨K₃, S₀, l, W₀, lab, hK, ho, hc, hl, hcmp⟩ :=
    D.eventually_exists_prescribed_projected_cut h hsel hQ hd hε hnested u hu hX hf H hb
  obtain ⟨τ₀, hτ₀, ht⟩ := hcmp hb
  apply Eventually.frequently
  filter_upwards [ht, hE, hdiam.eventually (gt_mem_nhds hτ₀)] with i hi hset hsum
  obtain ⟨R, hR, r, hr, hreg, hp⟩ := hi (E₀ i) hset hsum
  exact ⟨R, hR, r, hr, hreg, K₃, S₀, l, W₀, lab, 1 / b, hK, ho, hc, hl,
    ⟨hb, one_div_le_one_div_of_le (H.a_pos.trans hR.1) hR.2.le⟩, hp⟩

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

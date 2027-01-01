module

import LeanGeometry.Ilmanen1995.AtlasFilledComparison
import Mathlib.Util.AssertNoSorry

/-! # Both complete preimages occur in the comparison -/

namespace LeanGeometryTests.IlmanenAtlasFilledComparison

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
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

-- The inverse recovers every material point, even inside a filled disk.
example
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ j in atTop,
      let X := S (D.diag j)
      let G := D.atlas.immersion
      ∃ (V : Opens D.atlas.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
        G ⁻¹' K ⊆ V ∧ (∀ x, X.position x ∈ K →
          ∃ y : V, (g y).val = x ∧ dist (X.position x) (G y.val) < ζ) := by
  filter_upwards [D.eventually_exists_filled_atlas_comparison h hsel hQ hd hε hnested
    hK hKQ ⟨half_pos zero_lt_one, le_rfl⟩ hζ hζ] with j hj
  intro X G
  obtain ⟨V, U, g, hV, hU, F, heq, _, hclose, _⟩ := hj
  refine ⟨V, U, g, hV, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := g.surjective ⟨x, hU hx⟩
  refine ⟨y, congrArg Subtype.val hy, ?_⟩
  have hnear := hclose y.val y.property
  have hx' : (g y).val = x := congrArg Subtype.val hy
  rw [heq, hx'] at hnear
  exact hnear

-- A sphere avoiding the obstacles sees only the unchanged normal lift.
example
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ j in atTop,
      let X := S (D.diag j)
      let G := D.atlas.immersion
      ∃ (V : Opens D.atlas.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
        X.position ⁻¹' K ⊆ U ∧
        ∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
          (∀ i ∈ t, 0 ≤ s i) ∧ (∑ i ∈ t, 2 * s i) < ζ ∧
          ∀ x : U, (∀ i ∈ t, X.position x.val ∉ closedBall (c i) (s i)) →
            X.position x.val - G (g.symm x).val ∈ TauCeti.normalSubspace IP G (g.symm x).val := by
  filter_upwards [D.eventually_exists_normal_disk_comparison h hsel hQ hd hε hnested
    hK hKQ ⟨half_pos zero_lt_one, le_rfl⟩ hζ hζ] with j hj
  intro X G
  obtain ⟨V, U, g, _, hU, F, he, _, _, ι, t, c, s, hs, hsum, ⟨T, _, _, ht, hn⟩, _⟩ := hj
  refine ⟨V, U, g, hU, ι, t, c, s, hs, hsum, ?_⟩
  intro x havoid
  have heq : F (g.symm x).val = X.position x.val := by rw [he, g.apply_symm_apply]
  rw [← heq] at havoid ⊢
  apply hn _ (g.symm x).property
  intro i hi
  obtain ⟨hit, hb⟩ := ht i _ hi
  exact havoid i hit (ball_subset_closedBall hb)

-- One compact region contains the labels for all tolerances.
-- The total radius for the actual projected tracks can be prescribed
-- before the number of disks is known.
example
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ K' : Set D.atlas.manifold, IsCompact K' ∧ ∀ᶠ j in atTop,
      ∃ (V : Opens D.atlas.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
        (V : Set D.atlas.manifold) ⊆ K' ∧ (S (D.diag j)).position ⁻¹' K ⊆ U ∧
        ∃ (ι : Type) (_ : Fintype ι) (T : ι → Opens D.atlas.manifold)
            (b : ι → D.atlas.manifold) (r : ι → ℝ) (H : unitInterval × V → D.atlas.manifold),
          (∑ i, r i) < ζ ∧ Continuous H ∧ (∀ y, H (1, y) = y.val) ∧
          (∀ i, b i ∈ K') ∧ (∀ i, ∀ y : V, y.val ∈ T i → ∀ t,
            D.atlas.immersion (H (t, y)) ∈ ball (D.atlas.immersion (b i)) (r i)) ∧
          (∀ y : V, (∀ i, y.val ∉ T i) → ∀ t, H (t, y) = y.val) ∧
          ∀ y : V, dist ((S (D.diag j)).position (g y).val) (D.atlas.immersion y.val) < ζ := by
  obtain ⟨K', _, J, hK', hJ, ht⟩ := D.eventually_exists_covered_disk_comparison
    h hsel hQ hd hε hnested hK hKQ
  refine ⟨K', hK', ?_⟩
  filter_upwards [ht ⟨half_pos zero_lt_one, le_rfl⟩ hζ hζ] with j hj
  obtain ⟨V, U, g, hsub, _, hU, F, he, _, hc, ι, _, _, s, hs, _, hsum,
    T, b, H, _, _, _, _, hP, _⟩ := hj
  refine ⟨V, U, g, hsub, hU, ι, inferInstance, T, b, fun i ↦ J * s i, H, ?_,
    hP.continuous, hP.one, fun i ↦ hsub (hP.sub i (hP.anchor i)), hP.cover, hP.fixed, ?_⟩
  · have hs' : 0 ≤ ∑ i, 2 * s i := Finset.sum_nonneg fun i _ ↦ mul_nonneg zero_le_two (hs i).le
    have hr : 0 ≤ ∑ i, J * s i :=
      Finset.sum_nonneg fun i _ ↦ (mul_pos hJ (hs i)).le
    have hsum' := lt_of_le_of_lt (le_add_of_nonneg_left hs') hsum
    rw [← Finset.mul_sum] at hsum'
    exact (le_mul_of_one_le_left hr one_le_two).trans_lt hsum'
  · intro y
    rw [← he]
    exact hc _ y.property

assert_no_sorry UnconditionalShrinkerAtlasData.eventually_exists_covered_disk_comparison
assert_no_sorry UnconditionalShrinkerAtlasData.eventually_exists_normal_disk_comparison
assert_no_sorry UnconditionalShrinkerAtlasData.eventually_exists_filled_atlas_comparison

end LeanGeometryTests.IlmanenAtlasFilledComparison

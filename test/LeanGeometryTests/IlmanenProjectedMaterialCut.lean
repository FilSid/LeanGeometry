module

import LeanGeometry.Ilmanen1995.ProjectedMaterialCut
import Mathlib.Util.AssertNoSorry

/-! # Actual material cuts with stationary boundary in the first homotopy -/

namespace LeanGeometryTests.IlmanenProjectedMaterialCut

open LeanGeometry.Ilmanen1995 Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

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

example {κ : ℝ} (hκ : 0 < κ)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    (u : Diffeomorph IP IP M M' ∞) (hu : ∀ j, (S (D.diag j)).position = X j ∘ u)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    {Z : Set E} {a b δ : ℝ} {cap : E → ℝ} (H : ExcisedSliceBuffer Q cap Z a b δ) :
    ∀ᶠ j in atTop, ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
      let C := closedBall (0 : E) R \ ⋃ q ∈ Q, ball q (r q)
      let O := ball (0 : E) R \ ⋃ q ∈ Q, closedBall q (r q)
      let B := X j ⁻¹' C
      HasSmallProjectedCut D.atlas (X j) C O κ ∧
      OpenPartsDiffeomorphic (X j ⁻¹' O) (D.atlas.immersion ⁻¹' O) ∧
      ∃ (V : Opens D.atlas.manifold) (U : Opens M') (g : Diffeomorph IP IP V U ∞)
          (hB : B ⊆ U) (H : unitInterval × B → D.atlas.manifold),
        Continuous H ∧ (∀ x : B, H (1, x) = (g.symm ⟨x.val, hB x.property⟩).val) ∧
        (∀ x : B, X j x.val ∉ O → ∀ t, H (t, x) = H (1, x)) ∧
        ∀ x : B, IsLocalMin (fun y ↦ dist (X j x.val) (D.atlas.immersion y)) (H (0, x)) := by
  filter_upwards [D.eventually_exists_small_projected_cut h hsel hQ hd hε hnested u hu hX hf H
    (half_pos hκ)]
    with j hj
  obtain ⟨R, hR, r, hr, _, hp⟩ := hj
  have hs := hp.mono (half_le_self hκ.le)
  have hp := hp.projected
  refine ⟨R, hR, r, hr, hs, hp.openPartsDiffeomorphic (hX j).continuous, ?_⟩
  obtain ⟨_, _, V, U, g, hB, _, ⟨_, _, _, _, ha, hproj⟩, _⟩ := hp
  obtain ⟨H, hc, he, hfix, _, hm⟩ := hproj.exists_relative_homotopy
    (X j ⁻¹' ((closedBall 0 R \ ⋃ q ∈ Q, ball q (r q)) \
      (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)))) (fun _ hx ↦ ha _ hx)
  refine ⟨V, U, g, hB, H, hc, he, fun x hx t ↦ (hfix x ⟨x.property, hx⟩ t).trans (he x).symm, ?_⟩
  intro x
  obtain ⟨W, _, ho, _, _, hw⟩ := hm x
  obtain ⟨_, hy, _, hmin⟩ := hw.self_of_nhds
  filter_upwards [ho.mem_nhds hy] with y hmem
  by_cases hye : y = H (0, x)
  · subst y
    exact le_rfl
  exact (hmin y hmem hye).le

-- The final endpoint hits the whole boundary exactly once per atlas label.
example {A : EmbeddedShrinkerChartAtlas E} {X : M' → E} {C O : Set E}
    (h : HasProjectedCut A X C O) :
    let B := X ⁻¹' C
    ∃ H K : unitInterval × B → A.manifold, Continuous H ∧ Continuous K ∧
      (∀ x, K (0, x) = H (1, x)) ∧
      (∀ x : B, X x.val ∉ O → ∀ t, H (t, x) = H (1, x)) ∧
      BijOn (fun x ↦ K (1, x)) {x : B | X x.val ∉ O} (A.immersion ⁻¹' (C \ O)) := by
  intro B
  obtain ⟨V, U, _, d, hB, H, K, hV, hc, hc', _, hrel, h0, _, hend, hm, _⟩ :=
    h.exists_homotopies
  refine ⟨H, K, hc, hc', h0, hrel, ?_, ?_, ?_⟩
  · intro x hx
    change A.immersion (K (1, x)) ∈ C \ O
    rw [hend]
    exact ⟨(hm _).1.mp x.property, mt (hm _).2.mpr hx⟩
  · intro x _ y _ hxy
    change K (1, x) = K (1, y) at hxy
    rw [hend, hend] at hxy
    exact Subtype.ext (congrArg (Subtype.val : U → M') (d.injective (Subtype.ext hxy)))
  · intro y hy
    let z : V := ⟨y, hV hy.1⟩
    have h := hm (d.symm z)
    rw [d.apply_symm_apply] at h
    refine ⟨⟨(d.symm z).val, h.1.mpr hy.1⟩, mt h.2.mp hy.2, ?_⟩
    simp only [hend, d.apply_symm_apply]
    rfl

assert_no_sorry HasSmallProjectedCut
assert_no_sorry HasSmallProjectedCut.mono
assert_no_sorry HasSmallProjectedCut.projected
assert_no_sorry UnconditionalShrinkerAtlasData.eventually_exists_small_projected_cut
assert_no_sorry HasProjectedCut
assert_no_sorry HasProjectedCut.exists_homotopies
assert_no_sorry HasProjectedCut.openPartsDiffeomorphic
assert_no_sorry UnconditionalShrinkerAtlasData.eventually_exists_projected_cut

end LeanGeometryTests.IlmanenProjectedMaterialCut

module

public import LeanGeometry.Ilmanen1995.AtlasFilledComparison
public import LeanGeometry.Ilmanen1995.ExcisedComparisonSequence
public import LeanGeometry.Ilmanen1995.ExcisedWindowExhaustion
public import LeanGeometry.Ilmanen1995.ProjectedMaterialCut
import Mathlib.Tactic.Linarith

/-! # Comparison of whole material cuts with the punctured limit

Ilmanen (1995), §4, Theorem 1(iii), pp. 20–21 and 24–25. First compare
both surfaces at positive inner radii. Then stretch the punctured ends of
the limit. Transversality is imposed directly on the material surface in
its original universe and on the chosen conformal filling.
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

/-- The same inner radii are removed on both sides of this comparison.
The original material maps are related to the atlas data by a fixed
change of parameters, which may be the identity. -/
public theorem eventually_exists_excised_slice_diffeomorphism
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
      (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
        IsRegularSeamFreeSphere (X j) f t c s 0 R ∧
        ∀ q ∈ Z, IsRegularSeamFreeSphere (X j) f t c s q (r q)) ∧
      OpenPartsDiffeomorphic (X j ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)))
        (D.atlas.immersion ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q))) := by
  filter_upwards [D.eventually_exists_projected_cut h hsel hQ hd hε hnested u hu hX hf H]
    with j hj
  obtain ⟨R, hR, r, hr, hreg, hp⟩ := hj
  exact ⟨R, hR, r, hr, hreg, hp.openPartsDiffeomorphic (hX j).continuous⟩

/-- Control both errors by the reciprocal of the chosen outer radius,
simultaneously with the prescribed bound for each active hole. -/
public theorem exists_small_projected_cuts_below
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    (u : Diffeomorph IP IP M M' ∞) (hu : ∀ j, (S (D.diag j)).position = X j ∘ u)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hproper : ∀ j, IsProperMap (X j))
    (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    (hbridge : ∀ U : Set E, IsOpen U → U ⊆ Qᶜ →
      OpenPartsDiffeomorphic (D.atlas.immersion ⁻¹' U) (f ⁻¹' U))
    (bound : E → ℝ) (hbound : ∀ q ∈ Q, 0 < bound q) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧
      IsExcisedMaterialSequence Q cap (X ∘ j) f R r K ∧
      (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
        r n q < bound q) ∧
      (∀ n, HasSmallProjectedCut D.atlas (X (j n))
        (closedBall 0 (R n) \ ⋃ q ∈ Q, ball q (r n q))
        (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)) (1 / R n)) ∧
      ∀ n, let V := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
        OpenPartsDiffeomorphic ((K n).carrier \ (K n).ambientBoundary) (f ⁻¹' V) ∧
        OpenPartsDiffeomorphic (f ⁻¹' V) (f ⁻¹' (ball 0 (R n) \ Q)) := by
  obtain ⟨cap, hcap, hend⟩ := D.exists_end_comparison h hsel hQ
  have hmin : ∀ q ∈ Q, 0 < min (cap q) (bound q) :=
    fun q hq ↦ lt_min (hcap q hq) (hbound q hq)
  obtain ⟨j, hj, R, r, K, hseq, hdif⟩ := exists_excisedComparisonSequence_with_predicate
    (X := X) (Y := f) (cap := fun q ↦ min (cap q) (bound q))
    (fun i R r ↦ HasSmallProjectedCut D.atlas (X i) (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q))
      (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) (1 / R))
    (fun R hR ↦ (hQ.2.2.2.2.2.1 R hR).1) hQ.2.2.2.1 hmin hX hproper
    (by
      intro Z a b δ H
      apply Eventually.frequently
      filter_upwards [D.eventually_exists_small_projected_cut h hsel hQ hd hε hnested
        u hu hX hf H (one_div_pos.mpr (H.a_pos.trans H.lt))] with j hj
      obtain ⟨R, hR, r, hr, hreg, hp⟩ := hj
      exact ⟨R, hR, r, hr, hreg, hp.mono (one_div_le_one_div_of_le
        (H.a_pos.trans hR.1) hR.2.le)⟩)
  refine ⟨j, hj, _, R, r, K, hmin, hseq, ?_, hdif, ?_⟩
  · intro n q hq hactive
    obtain ⟨a, b, δ, Z, H, hR, hr, _⟩ := hseq.cuts n
    have hsmall : r n q < 4 * δ := by linarith only [H.width_pos, (hr q hq).2]
    have hqZ : q ∈ Z := by
      by_contra hno
      obtain ⟨x, hx, hx'⟩ := hactive
      exact disjoint_left.mp (H.outside q hq hno)
        (closedBall_subset_closedBall hsmall.le hx) (closedBall_subset_closedBall hR.2.le hx')
    exact hsmall.trans (lt_min_iff.mp (H.below q hqZ)).2
  intro n U
  obtain ⟨a, b, δ, Z, H, hR, hr, _⟩ := hseq.cuts n
  have H' : ExcisedSliceBuffer Q cap Z a b δ :=
    { H with below := fun z hz ↦ (lt_min_iff.mp (H.below z hz)).1 }
  obtain ⟨V, V', hV, hV', e, _⟩ := hend H' hR hr
  obtain ⟨ho, _, havoid, _⟩ := hseq.ambient_window_exhaustion
  have hmid := hbridge U (ho n) (havoid n)
  have hc : OpenPartsDiffeomorphic ((K n).carrier \ (K n).ambientBoundary)
      (D.atlas.immersion ⁻¹' U) := by
    rw [hseq.open_part]
    exact (hdif n).projected.openPartsDiffeomorphic (hX (j n)).continuous
  refine ⟨hc.trans hmid, hmid.symm.trans (OpenPartsDiffeomorphic.trans ?_
    (hbridge _ (isOpen_ball.sdiff hQ.2.2.2.1) (fun _ hx ↦ hx.2)))⟩
  unfold U
  rw [← hV, ← hV']
  exact ⟨V.isOpen, V'.isOpen, ⟨e⟩⟩

/-- Prescribe a positive bound at each concentration point. Every hole meeting
the closed outer ball satisfies its own bound, simultaneously with both comparisons
of Theorem 1(iii) on p. 25. -/
public theorem exists_projected_cuts_below
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    (u : Diffeomorph IP IP M M' ∞) (hu : ∀ j, (S (D.diag j)).position = X j ∘ u)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hproper : ∀ j, IsProperMap (X j))
    (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    (hbridge : ∀ U : Set E, IsOpen U → U ⊆ Qᶜ →
      OpenPartsDiffeomorphic (D.atlas.immersion ⁻¹' U) (f ⁻¹' U))
    (bound : E → ℝ) (hbound : ∀ q ∈ Q, 0 < bound q) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧
      IsExcisedMaterialSequence Q cap (X ∘ j) f R r K ∧
      (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
        r n q < bound q) ∧
      (∀ n, HasProjectedCut D.atlas (X (j n))
        (closedBall 0 (R n) \ ⋃ q ∈ Q, ball q (r n q))
        (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q))) ∧
      ∀ n, let V := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
        OpenPartsDiffeomorphic ((K n).carrier \ (K n).ambientBoundary) (f ⁻¹' V) ∧
        OpenPartsDiffeomorphic (f ⁻¹' V) (f ⁻¹' (ball 0 (R n) \ Q)) := by
  obtain ⟨j, hj, cap, R, r, K, hc, hs, hb, hp, hcmp⟩ :=
    D.exists_small_projected_cuts_below h hsel hQ hd hε hnested u hu hX hproper hf hbridge
      bound hbound
  exact ⟨j, hj, cap, R, r, K, hc, hs, hb, fun n ↦ (hp n).projected, hcmp⟩

/-- Keep the two open comparisons and the prescribed bound on every active hole. -/
public theorem exists_matched_slice_diffeomorphisms_below
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    (u : Diffeomorph IP IP M M' ∞) (hu : ∀ j, (S (D.diag j)).position = X j ∘ u)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hproper : ∀ j, IsProperMap (X j))
    (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    (hbridge : ∀ U : Set E, IsOpen U → U ⊆ Qᶜ →
      OpenPartsDiffeomorphic (D.atlas.immersion ⁻¹' U) (f ⁻¹' U))
    (bound : E → ℝ) (hbound : ∀ q ∈ Q, 0 < bound q) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧
      IsExcisedMaterialSequence Q cap (X ∘ j) f R r K ∧
      (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
        r n q < bound q) ∧
      ∀ n, let V := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
        OpenPartsDiffeomorphic ((K n).carrier \ (K n).ambientBoundary) (f ⁻¹' V) ∧
        OpenPartsDiffeomorphic (f ⁻¹' V) (f ⁻¹' (ball 0 (R n) \ Q)) := by
  obtain ⟨j, hj, cap, R, r, K, hcap, hseq, hr, _, hcmp⟩ :=
    D.exists_projected_cuts_below h hsel hQ hd hε hnested u hu hX hproper hf hbridge bound hbound
  exact ⟨j, hj, cap, R, r, K, hcap, hseq, hr, hcmp⟩

/-- Before stretching the ends in Theorem 1(iii), compare both whole
preimages of the same region with positive holes (p. 25). The second
comparison stretches those very ends to the punctures. -/
public theorem exists_matched_slice_diffeomorphisms
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    (u : Diffeomorph IP IP M M' ∞) (hu : ∀ j, (S (D.diag j)).position = X j ∘ u)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hproper : ∀ j, IsProperMap (X j))
    (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    (hbridge : ∀ U : Set E, IsOpen U → U ⊆ Qᶜ →
      OpenPartsDiffeomorphic (D.atlas.immersion ⁻¹' U) (f ⁻¹' U)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧
      IsExcisedMaterialSequence Q cap (X ∘ j) f R r K ∧
      ∀ n, let V := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
        OpenPartsDiffeomorphic ((K n).carrier \ (K n).ambientBoundary) (f ⁻¹' V) ∧
        OpenPartsDiffeomorphic (f ⁻¹' V) (f ⁻¹' (ball 0 (R n) \ Q)) := by
  obtain ⟨j, hj, cap, R, r, K, hcap, hseq, _, hcmp⟩ :=
    D.exists_matched_slice_diffeomorphisms_below h hsel hQ hd hε hnested u hu hX hproper hf
      hbridge (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
  exact ⟨j, hj, cap, R, r, K, hcap, hseq, hcmp⟩

/-- A single strict subsequence with compact material cuts, smooth open
parts and the punctured limit of the same filling on the other side. -/
public theorem exists_excised_slice_diffeomorphism
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    (u : Diffeomorph IP IP M M' ∞) (hu : ∀ j, (S (D.diag j)).position = X j ∘ u)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hproper : ∀ j, IsProperMap (X j))
    (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    (hbridge : ∀ U : Set E, IsOpen U → U ⊆ Qᶜ →
      OpenPartsDiffeomorphic (D.atlas.immersion ⁻¹' U) (f ⁻¹' U)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧
      IsExcisedMaterialSequence Q cap (X ∘ j) f R r K ∧
      ∀ n, OpenPartsDiffeomorphic ((K n).carrier \ (K n).ambientBoundary)
        (f ⁻¹' (ball 0 (R n) \ Q)) := by
  obtain ⟨j, hj, cap, R, r, K, hcap, hseq, hcmp⟩ :=
    D.exists_matched_slice_diffeomorphisms h hsel hQ hd hε hnested u hu hX hproper hf hbridge
  exact ⟨j, hj, cap, R, r, K, hcap, hseq, fun n ↦ (hcmp n).1.trans (hcmp n).2⟩

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

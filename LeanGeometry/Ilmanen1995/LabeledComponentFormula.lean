module

public import LeanGeometry.Ilmanen1995.ProjectedMaterialCut
public import LeanGeometry.Ilmanen1995.LabeledDiskSeams
public import LeanGeometry.Ilmanen1995.StarMaterialLabels
import Mathlib.Tactic.Linarith

/-! # The original component formulas for the comparison on the excised slice

Ilmanen (1995), pp. 23–25, (24). The finite family of normal-lift labels
and the projection formulas are fixed before choosing the interior point
and the small scale. The conclusion applies to every comparison satisfying
the recorded bounds. In particular, the second adjustment and passage to
the filled surface never require selecting a different first slide.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function Metric Set TopologicalSpace MeasureTheory Topology ProperImmersedSurfaceSlice
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {θ : E → ℝ} {C L : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}
    {m : ℝ → Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

/-- The same star projection works on the original labeled material components,
including the parts of these components in the exceptional disks. The labels
and formulas are chosen once. Any finite collection of
connected material sets of small total diameter may be specified before
selecting the regular comparison spheres. -/
public theorem exists_prescribed_component_comparison
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {Z : Set E} {a b δ : ℝ} {cap : E → ℝ} (H : ExcisedSliceBuffer Q cap Z a b δ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (K : Set D.atlas.manifold) (S₀ : D.atlas.ProjectionStarCover K)
        (l : ℕ) (W₀ : Fin l → Set D.atlas.manifold) (lab : Fin l → D.atlas.ι),
      IsCompact K ∧ (∀ i, IsOpen (W₀ i)) ∧ K ⊆ ⋃ i, W₀ i ∧
      (∀ i, W₀ i ⊆ range (D.atlas.ιMap (lab i))) ∧
    ∀ p ∈ (ν (-1)).support \ Q, ∀ ρ > 0,
      ball p ρ ⊆ ball 0 a \ ⋃ q ∈ Q, closedBall q δ →
    let Y := ↥(D.atlas.immersion ⁻¹' {p})
    ∃ (n : ℕ) (i : Y → D.atlas.ι) (c : Y → K), 0 < n ∧ θ p = n ∧
      (∀ q, q.val ∈ range (D.atlas.ιMap (i q)) ∧ c q ∈ S₀.centers ∧
        q.val ∈ S₀.patch (c q) ∧ S₀.formula (c q) p = q.val) ∧
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ ξ ∈ Ioc (0:ℝ) u, ∃ τ₀ > 0, ∀ᶠ j in atTop,
      let X := (S (D.diag j)).position
      ∀ {γ : Type} [Fintype γ] (E₀ : γ → Set M),
      (∀ i, IsPreconnected (E₀ i) ∧ Bornology.IsBounded (X '' E₀ i)) →
      (∑ i, Metric.diam (X '' E₀ i)) < τ₀ →
      (∃ r, (S (D.diag j)).IsCoveringMaterialCut p u r n) ∧
      ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
      (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
        IsRegularSeamFreeSphere X D.atlas.immersion t c s 0 R ∧
        ∀ q ∈ Z, IsRegularSeamFreeSphere X D.atlas.immersion t c s q (r q)) ∧
      let B₁ := closedBall (0 : E) R \ ⋃ q ∈ Q, ball q (r q)
      let B₀ := ball (0 : E) R \ ⋃ q ∈ Q, closedBall q (r q)
      let L₀ := fun v ↦ D.compSet (lab v) j
      ξ ≤ κ ∧ HasPrescribedProjectedCut S₀ X B₁ B₀ κ ξ W₀ L₀ E₀ ∧
      ∀ {V : Opens D.atlas.manifold} {U : Opens M} (g : Diffeomorph IP IP V U ∞)
          (hB : X ⁻¹' B₁ ⊆ U) (π : unitInterval × (X ⁻¹' B₁) → D.atlas.manifold),
        D.atlas.immersion ⁻¹' B₁ ⊆ V →
        (∀ z : V, dist (X (g z).val) (D.atlas.immersion z.val) < ξ) →
        HasLabeledWholeProjectionOn S₀ X B₁ B₀ g hB π ξ W₀ L₀ →
        ∀ s, (S (D.diag j)).IsCoveringMaterialCut p u s n →
          X ⁻¹' closedBall p s ⊆ X ⁻¹' B₁ ∧
          ∃ e : Y ≃ ConnectedComponents ↥(X ⁻¹' closedBall p s),
            ∀ q, materialComponent (e q) = D.compSet (i q) j ∩ X ⁻¹' closedBall p s ∧
              materialComponent (e q) = S₀.materialPatch g (c q) ∩ X ⁻¹' closedBall p s ∧
              ∀ x : X ⁻¹' B₁, x.val ∈ materialComponent (e q) →
                π (0, x) = S₀.formula (c q) (X x.val) := by
  obtain ⟨K, S₀, l, W₀, lab, hK, ho, hc, hl, hcut⟩ :=
    D.eventually_exists_prescribed_projected_cut (X := fun j ↦ (S (D.diag j)).position)
      h hsel hQ hd hε hnested (Diffeomorph.refl IP M ∞) (fun _ ↦ rfl)
      (fun j ↦ (hsel.1.2.2.2.1 (D.diag j)).2.2.2.2.1) D.atlas.contMDiff_immersion H hκ
  refine ⟨K, S₀, l, W₀, lab, hK, ho, hc, hl, ?_⟩
  intro p hp ρ hρ hpin Y
  have hin {R : ℝ} (hR : R ∈ Ioo a b) {r : E → ℝ}
      (hr : ∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) :
      ball p ρ ⊆ closedBall (0 : E) R \ ⋃ q ∈ Q, ball q (r q) :=
    hpin.trans (sdiff_subset_sdiff ((ball_subset_ball hR.1.le).trans ball_subset_closedBall)
      (iUnion₂_mono fun q hq ↦ (ball_subset_ball (hr q hq).2.le).trans ball_subset_closedBall))
  have hL : D.atlas.immersion ⁻¹' {p} ⊆ K := by
    obtain ⟨_, ht, htail⟩ := hcut hκ
    obtain ⟨j, hj⟩ := htail.exists
    obtain ⟨R, hR, r, hr, _, _, _, V, U, g, _, hV, ⟨_, hcmp⟩, _⟩ :=
      hj (fun _ : Empty ↦ ∅) (fun i ↦ nomatch i) (by simpa using ht)
    obtain ⟨_, hs, _⟩ := hcmp.labeled.whole.2.2
    exact (preimage_mono (singleton_subset_iff.mpr (hin hR hr (mem_ball_self hρ)))).trans
      (hV.trans hs.subset)
  obtain ⟨n, hn, hθ, hnest⟩ := hnested p hp
  obtain ⟨i, c, hi, ε₀, hε₀, hh⟩ := D.exists_star_material_labels h hsel hp hθ hnest
    hK hL S₀ hρ W₀ lab ho (hL.trans hc) hl
  refine ⟨n, i, c, hn, hθ, hi, ?_⟩
  filter_upwards [hh, Ioo_mem_nhdsGT (half_pos hρ), Ioo_mem_nhdsGT hκ,
    Ioo_mem_nhdsGT (show 0 < ε₀ / 3 by linarith)] with u hu huρ huκ huε
  intro ξ hξ
  obtain ⟨τ₀, hτ₀, htail⟩ := hcut hξ.1
  refine ⟨τ₀, hτ₀, ?_⟩
  filter_upwards [hu, htail] with j hj hjcut
  intro X γ _ E₀ hE hdiam
  obtain ⟨R, hR, r, hr, hreg, hproj⟩ := hjcut E₀ hE hdiam
  refine ⟨hj.1, R, hR, r, hr, hreg, ?_⟩
  intro B₁ B₀ L₀
  have he : (fun v ↦ (Diffeomorph.refl IP M ∞) '' D.compSet (lab v) j) = L₀ := by
    funext v
    exact image_id _
  rw [he] at hproj
  refine ⟨hξ.2.trans huκ.2.le, hproj, ?_⟩
  intro V U g hB π hV hclose hwhole s hs
  obtain ⟨_, _, T, _, _, _, _, ht⟩ := hwhole
  have hsub : X ⁻¹' closedBall p s ⊆ X ⁻¹' B₁ :=
    preimage_mono ((closedBall_subset_ball (by linarith only [huρ.2, hs.1.2])).trans (hin hR hr))
  obtain ⟨_, _, _, _, _, hpair, _⟩ := ht.charts
  obtain ⟨e, heq⟩ := hj.2 s hs V U g ((preimage_mono (hin hR hr)).trans hV)
    (hsub.trans hB) (fun z ↦ (hclose z).trans_le hξ.2) T hpair
    (fun t x hx y hy ↦ (ht.chart_dist_lt hclose t x hx y hy).trans
      (by linarith only [huε.2, hξ.2]))
    (fun v z hz hz' ↦ ((ht.exterior z hz').self_of_nhds).1 v hz)
  obtain ⟨H', hs', hπ⟩ := ht.stars
  refine ⟨hsub, e, fun q ↦ ⟨(heq q).1, (heq q).2, ?_⟩⟩
  intro x hx
  rw [(heq q).2] at hx
  rw [hπ]
  exact (hs'.on_patch (c q) hx.1).2.1

/-- The same star projection works on the original labeled material components,
including the parts of these components in the exceptional disks. The labels
and formulas are chosen once. The regular comparison spheres may vary. -/
public theorem exists_labeled_component_comparison
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {Z : Set E} {a b δ : ℝ} {cap : E → ℝ} (H : ExcisedSliceBuffer Q cap Z a b δ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (K : Set D.atlas.manifold) (S₀ : D.atlas.ProjectionStarCover K)
        (l : ℕ) (W₀ : Fin l → Set D.atlas.manifold) (lab : Fin l → D.atlas.ι),
      IsCompact K ∧ (∀ i, IsOpen (W₀ i)) ∧ K ⊆ ⋃ i, W₀ i ∧
      (∀ i, W₀ i ⊆ range (D.atlas.ιMap (lab i))) ∧
    ∀ p ∈ (ν (-1)).support \ Q, ∀ ρ > 0,
      ball p ρ ⊆ ball 0 a \ ⋃ q ∈ Q, closedBall q δ →
    let Y := ↥(D.atlas.immersion ⁻¹' {p})
    ∃ (n : ℕ) (i : Y → D.atlas.ι) (c : Y → K), 0 < n ∧ θ p = n ∧
      (∀ q, q.val ∈ range (D.atlas.ιMap (i q)) ∧ c q ∈ S₀.centers ∧
        q.val ∈ S₀.patch (c q) ∧ S₀.formula (c q) p = q.val) ∧
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ ξ ∈ Ioc (0:ℝ) u, ∀ᶠ j in atTop,
      let X := (S (D.diag j)).position
      (∃ r, (S (D.diag j)).IsCoveringMaterialCut p u r n) ∧
      ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
      (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
        IsRegularSeamFreeSphere X D.atlas.immersion t c s 0 R ∧
        ∀ q ∈ Z, IsRegularSeamFreeSphere X D.atlas.immersion t c s q (r q)) ∧
      let B₁ := closedBall (0 : E) R \ ⋃ q ∈ Q, ball q (r q)
      let B₀ := ball (0 : E) R \ ⋃ q ∈ Q, closedBall q (r q)
      let L₀ := fun v ↦ D.compSet (lab v) j
      ξ ≤ κ ∧ HasLabeledProjectedCut S₀ X B₁ B₀ κ ξ W₀ L₀ ∧
      ∀ {V : Opens D.atlas.manifold} {U : Opens M} (g : Diffeomorph IP IP V U ∞)
          (hB : X ⁻¹' B₁ ⊆ U) (π : unitInterval × (X ⁻¹' B₁) → D.atlas.manifold),
        D.atlas.immersion ⁻¹' B₁ ⊆ V →
        (∀ z : V, dist (X (g z).val) (D.atlas.immersion z.val) < ξ) →
        HasLabeledWholeProjectionOn S₀ X B₁ B₀ g hB π ξ W₀ L₀ →
        ∀ s, (S (D.diag j)).IsCoveringMaterialCut p u s n →
          X ⁻¹' closedBall p s ⊆ X ⁻¹' B₁ ∧
          ∃ e : Y ≃ ConnectedComponents ↥(X ⁻¹' closedBall p s),
            ∀ q, materialComponent (e q) = D.compSet (i q) j ∩ X ⁻¹' closedBall p s ∧
              materialComponent (e q) = S₀.materialPatch g (c q) ∩ X ⁻¹' closedBall p s ∧
              ∀ x : X ⁻¹' B₁, x.val ∈ materialComponent (e q) →
                π (0, x) = S₀.formula (c q) (X x.val) := by
  obtain ⟨K, S₀, l, W₀, lab, hK, ho, hc, hl, hh⟩ :=
    D.exists_prescribed_component_comparison h hsel hQ hd hε hnested H hκ
  refine ⟨K, S₀, l, W₀, lab, hK, ho, hc, hl, ?_⟩
  intro p hp ρ hρ hpin Y
  obtain ⟨n, i, c, hn, hθ, hi, hsmall⟩ := hh p hp ρ hρ hpin
  refine ⟨n, i, c, hn, hθ, hi, ?_⟩
  filter_upwards [hsmall] with u hu
  intro ξ hξ
  obtain ⟨τ₀, hτ₀, htail⟩ := hu ξ hξ
  filter_upwards [htail] with j hj
  obtain ⟨hr', R, hR, r, hr, hreg, hle, hp, hrest⟩ :=
    hj (fun _ : Empty ↦ ∅) (fun i ↦ nomatch i) (by simpa using hτ₀)
  exact ⟨hr', R, hR, r, hr, hreg, hle, hp.labeled, hrest⟩

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

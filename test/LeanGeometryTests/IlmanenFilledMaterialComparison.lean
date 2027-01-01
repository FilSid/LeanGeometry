module

import LeanGeometry.Ilmanen1995.FilledMaterialComparison
import LeanGeometry.Ilmanen1995.ControlledAtlasLifts
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

/-! # Passing from the controlled atlas lift to the filled comparison -/

namespace LeanGeometryTests.IlmanenFilledMaterialComparison

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open Filter Function Set MeasureTheory Metric Topology TopologicalSpace
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W₀ : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}

example (D : UnconditionalShrinkerAtlasData M E S W₀ ν θ Q) (k : ℕ)
    {J : Type*} (O : J → Set D.atlas.manifold) (label : J → D.atlas.ι)
    {K K' A : Set E} {ζcov ηcov ζ η ξ ρ : ℝ}
    (hcov : let X := S (D.diag k)
      ∀ (V : Opens D.atlas.manifold) (B : Opens M) (e : Diffeomorph IP IP V B ∞),
        D.atlas.immersion ⁻¹' K' ⊆ V →
        (∀ w : V, dist (X.position (e w).val) (D.atlas.immersion w.val) < ζcov) →
      ∀ {ι : Type} (t : Finset ι) (z : ι → E) (s : ι → ℝ),
        (∀ j ∈ t, 0 ≤ s j) → (∑ j ∈ t, 2 * s j) < ηcov →
        (∀ j, ∀ w : V, w.val ∈ O j → D.atlas.immersion w.val ∈ A →
          D.atlas.immersion w.val ∉ ⋃ v ∈ t, closedBall (z v) (s v) →
          (e w).val ∈ D.compSet (label j) k) →
        X.position ⁻¹' K ⊆ B)
    (hX : ContMDiff IP 𝓘(ℝ, E) ∞ (S (D.diag k)).position)
    (V : Opens D.atlas.manifold) (U : Opens M) (d : Diffeomorph IP IP V U ∞)
    (hV : D.atlas.immersion ⁻¹' K' ⊆ V)
    (W : Set D.atlas.manifold) (Φ : D.atlas.manifold → M)
    (hpos : ∀ y ∈ W, dist ((S (D.diag k)).position (Φ y)) (D.atlas.immersion y) < ξ)
    (hlabel : ∀ i, ∀ y ∈ W ∩ O i, Φ y ∈ D.compSet (label i) k)
    (hvel : let X := S (D.diag k)
      let G := D.atlas.immersion
      ∀ γ : ℝ → D.atlas.manifold, ∀ t, ContMDiffAt IR IP ∞ γ t → γ t ∈ W →
        DifferentiableAt ℝ (X.position ∘ Φ ∘ γ) t ∧
        ‖deriv (X.position ∘ Φ ∘ γ) t - deriv (G ∘ γ) t‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) t‖)
    {ι : Type} [Fintype ι] (T : ι → Opens D.atlas.manifold)
    (p z : ι → E) (a : ι → ℝ)
    (ha : ∀ i, 0 < a i ∧ a i < ξ) (hsum : (∑ i, 4 * a i) < min ηcov η)
    (hTsub : ∀ i, ∀ x ∈ T i, dist (D.atlas.immersion x) (p i) < ξ)
    (hsmall : ∀ i, ∀ x ∈ T i, dist (D.atlas.immersion x) (z i) ≤ a i)
    (hoff : ∀ y : V, (∀ i, y.val ∉ T i) → y.val ∈ W ∧ (d y).val = Φ y.val)
    (hdisk : ∀ i, ∀ y : V, y.val ∈ T i →
      (S (D.diag k)).position (d y).val ∈ ball (p i) (2 * a i))
    (hξ : 0 < ξ) (hξ' : 3 * ξ < min ζcov ζ) :
    let X := S (D.diag k)
    let G := D.atlas.immersion
    X.position ⁻¹' K ⊆ U ∧ ∃ F : D.atlas.manifold → E,
      (∀ y : V, F y.val = X.position (d y).val) ∧ ContMDiffOn IP 𝓘(ℝ, E) ∞ F V ∧
      (∀ y ∈ V, dist (F y) (G y) < ζ) ∧ (∀ i, 0 ≤ 2 * a i) ∧
      (∑ i, 2 * (2 * a i)) < η ∧
      ∀ γ : ℝ → D.atlas.manifold, ∀ t, ContMDiffAt IR IP ∞ γ t → γ t ∈ V →
        (∀ i, F (γ t) ∉ closedBall (p i) (2 * a i)) →
        ‖deriv (F ∘ γ) t - deriv (G ∘ γ) t‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) t‖ :=
  D.filled_material_comparison k O label hcov hX V U d hV W Φ hpos hlabel hvel
    T p z a ha hsum hTsub hsmall hoff hdisk hξ hξ'

local notation "E2" => EuclideanSpace ℝ (Fin 2)

-- Choose the label cover once. The material coverage tolerance then
-- fixes a displacement bound, before the final chart disks are chosen.
example {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] [T2Space M]
    [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] {S : ℕ → ProperImmersedSurfaceSlice M E}
    {F : ℝ × M → E} {μ : ℝ → Measure M} {m : ℝ → Measure E} {y : E} {T : ℝ}
    {Λ : Measure E} [Λ.Regular] {C L ε d : ℝ} {B : ℝ → ℝ} {k₀ t₀ : ℕ → ℝ}
    {A : Set E} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    (D : UnconditionalShrinkerAtlasData M E S W₀ ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W₀ A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k₀ t₀ S W₀ (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K K' Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hK' : IsCompact K') (hK'Q : K' ⊆ Qᶜ) (hΩK' : closure Ω ⊆ interior K')
    {ρ ζ η : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2)) (hζ : 0 < ζ) (hη : 0 < η) :
    ∃ ξ > 0, ∃ δ > 0, ∀ b > 0, ∀ᶠ k in atTop,
      let X := S (D.diag k)
      let G := D.atlas.immersion
      ∃ (W : Set D.atlas.manifold) (Φ : D.atlas.manifold → M),
        IsOpen W ∧ IsLocalDiffeomorphOn IP IP ∞ Φ W ∧ InjOn Φ W ∧
        (∃ (l : ℕ) (e : Fin l → OpenPartialHomeomorph D.atlas.manifold E2)
          (c : Fin l → E2) (r : Fin l → ℝ), (∀ i, 0 < r i) ∧ (∑ i, r i) < b ∧
          G ⁻¹' K' \ (⋃ i, (e i).symm '' closedBall (c i) (r i)) ⊆ W) ∧
        ∀ (V : Opens D.atlas.manifold) (U : Opens M) (d : Diffeomorph IP IP V U ∞),
          G ⁻¹' K' ⊆ V →
        ∀ (l : ℕ) (T : Fin l → Opens D.atlas.manifold) (p z : Fin l → E) (a : Fin l → ℝ),
          (∀ i, 0 < a i ∧ a i < ξ) → (∑ i, 4 * a i) < δ →
          (∀ i, ∀ x ∈ T i, dist (G x) (p i) < ξ) →
          (∀ i, ∀ x ∈ T i, dist (G x) (z i) ≤ a i) →
          (∀ y : V, (∀ i, y.val ∉ T i) → y.val ∈ W ∧ (d y).val = Φ y.val) →
          (∀ i, ∀ y : V, y.val ∈ T i → X.position (d y).val ∈ ball (p i) (2 * a i)) →
          X.position ⁻¹' K ⊆ U ∧ ∃ F : D.atlas.manifold → E,
            (∀ y : V, F y.val = X.position (d y).val) ∧ ContMDiffOn IP 𝓘(ℝ, E) ∞ F V ∧
            (∀ y ∈ V, dist (F y) (G y) < ζ) ∧ (∀ i, 0 ≤ 2 * a i) ∧
            (∑ i, 2 * (2 * a i)) < η ∧
            ∀ γ : ℝ → D.atlas.manifold, ∀ t, ContMDiffAt IR IP ∞ γ t → γ t ∈ V →
              (∀ i, F (γ t) ∉ closedBall (p i) (2 * a i)) →
              ‖deriv (F ∘ γ) t - deriv (G ∘ γ) t‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) t‖ := by
  obtain ⟨_, O, label, _, _, ho, hc, hsub, _, _, hlift⟩ :=
    D.exists_controlled_atlas_lifts hsel hQ hε hK' hK'Q hρ
  have hΩK : Ω ⊆ K' := subset_closure.trans (hΩK'.trans interior_subset)
  obtain ⟨ζcov, hζcov, ηcov, hηcov, hcover⟩ :=
    D.exists_material_image_cover h hsel hnested hK hΩ hKΩ hK' hK'Q hΩK' O label ho
      ((preimage_mono hΩK).trans hc) hsub
  let ξ := min ζcov ζ / 4
  have hmin := lt_min hζcov hζ
  have hξ : 0 < ξ := by unfold ξ; linarith
  refine ⟨ξ, hξ, min ηcov η, lt_min hηcov hη, ?_⟩
  intro b hb
  filter_upwards [hcover, hlift hξ hb] with k hcov hk
  intro X G
  obtain ⟨W, Φ, hW, hΦ, hi, hpos, hlabel, hvel, l, e, c, r, _, _, hr, hsum, _, hmiss, _⟩ := hk
  refine ⟨W, Φ, hW, hΦ, hi, ⟨l, e, c, r, fun i ↦ (hr i).1, hsum, hmiss⟩, ?_⟩
  intro V U d hV n T p z a ha hbudget hTsub hsmall hoff hdisk
  exact D.filled_material_comparison k O label hcov (hsel.1.2.2.2.1 (D.diag k)).2.2.2.2.1
    V U d hV W Φ hpos hlabel hvel T p z a ha hbudget hTsub hsmall hoff hdisk hξ
    (by unfold ξ; linarith)

assert_no_sorry UnconditionalShrinkerAtlasData.filled_material_comparison

end LeanGeometryTests.IlmanenFilledMaterialComparison

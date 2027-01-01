module

import LeanGeometry.Ilmanen1995.ControlledAtlasLifts
import LeanGeometry.Ilmanen1995.NormalLiftVelocity
import Mathlib.Util.AssertNoSorry

/-! # The controlled lift has positive radial derivative along transverse paths -/

namespace LeanGeometryTests.IlmanenControlledAtlasLifts

open LeanGeometry.Ilmanen1995 Filter Function MeasureTheory Metric Set
open scoped ContDiff Manifold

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

example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ)
    {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2))
    {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 < η) :
    ∀ᶠ j in atTop,
      let G := D.atlas.immersion
      let X := (S (D.diag j)).position
      ∃ (V : Set D.atlas.manifold) (Φ : D.atlas.manifold → M),
        IsLocalDiffeomorphOn IP IP ∞ Φ V ∧ InjOn Φ V ∧
        (∀ y ∈ V, X (Φ y) - G y ∈ TauCeti.normalSubspace IP G y) ∧
        (∃ (m : ℕ) (f : Fin m → EuclideanSpace ℝ (Fin 2) → D.atlas.manifold)
          (c : Fin m → EuclideanSpace ℝ (Fin 2)) (r : Fin m → ℝ),
          (∀ i, 0 < r i) ∧ (∑ i, r i) < η ∧ G ⁻¹' K \ ⋃ i, f i '' closedBall (c i) (r i) ⊆ V) ∧
        ∀ γ : ℝ → D.atlas.manifold, ∀ u, ContMDiffAt IR IP ∞ γ u → γ u ∈ V →
          ∀ (q : E) (R A : ℝ), ‖G (γ u) - q‖ ≤ R → ‖deriv (G ∘ γ) u‖ ≤ A →
            4 * (ζ + R * ρ) * A < 1 → deriv (fun s ↦ dist (G (γ s)) q ^ 2) u = 1 →
            0 < deriv (fun s ↦ dist (X (Φ (γ s))) q ^ 2) u := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, htail⟩ :=
    D.exists_controlled_atlas_lifts_with_normals hsel hQ hε hK hKQ hρ
  filter_upwards [htail hζ hη] with j hj
  intro G X
  obtain ⟨V, Φ, _, hloc, hi, hp, hn, _, hv, m, e, c, r, _, _, hr, hsum, _, hmiss, _⟩ := hj
  refine ⟨V, Φ, hloc, hi, hn, ⟨m, fun i ↦ (e i).symm, c, r, fun i ↦ (hr i).1, hsum, hmiss⟩, ?_⟩
  intro γ u hc hu q R A hR hA hsmall hone
  obtain ⟨hg, hvel⟩ := hv γ u hc hu
  have hf : DifferentiableAt ℝ (G ∘ γ) u :=
    ((D.atlas.contMDiff_immersion.contMDiffAt.comp u hc).contDiffAt).differentiableAt (by simp)
  exact deriv_dist_sq_pos_of_velocity_error hf hg hR hA (hp _ hu) hvel hρ.1.le hρ.2 hsmall hone

assert_no_sorry UnconditionalShrinkerAtlasData.exists_controlled_subsurface_lifts
assert_no_sorry UnconditionalShrinkerAtlasData.exists_controlled_atlas_lifts
assert_no_sorry UnconditionalShrinkerAtlasData.exists_controlled_atlas_lifts_with_normals
assert_no_sorry dist_le_of_controlled_atlas_lift

end LeanGeometryTests.IlmanenControlledAtlasLifts

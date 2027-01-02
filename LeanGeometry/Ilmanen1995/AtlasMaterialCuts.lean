module

public import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
public import LeanGeometry.Ilmanen1995.ConcentrationThreshold

/-! # Common regular atlas and simultaneous material cuts

Ilmanen (1995), §4, pp. 22–24. At the counting threshold we retain the material
selection and nested cuts along the *same* diagonal as the overlap atlas. The
finite-center statement below allows the center set to change between stages.
The small scale is chosen after the set of centers and before the slice index.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold Topology
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {θ : E → ℝ} {N Q : Set E}

/-- Obtain the two nested cuts for every center on one and the same late slice.
The component bijection is induced by inclusion in the material manifold.
The multiplicity can vary with the center. -/
public theorem eventually_simultaneous_nested_cuts
    (hcuts : ∀ p ∈ N \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧ HasNestedMaterialCuts S p m)
    {Z : Set E} (hZ : Z.Finite) (hsub : Z ⊆ N \ Q) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ b ∈ Ioc (0 : ℝ) (a / 2), ∀ᶠ j in atTop,
      ∀ p ∈ Z, ∃ (m : ℕ) (r s : ℝ), 0 < m ∧ θ p = m ∧
        (S j).IsCoveringMaterialCut p a r m ∧ (S j).IsCoveringMaterialCut p b s m ∧
        ∃ i : (S j).position ⁻¹' Metric.closedBall p s ⊆ (S j).position ⁻¹' Metric.closedBall p r,
          Bijective (continuous_inclusion i).connectedComponentsMap := by
  have hall : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ p ∈ Z,
      ∃ m : ℕ, 0 < m ∧ θ p = m ∧
      ∀ b ∈ Ioc (0 : ℝ) (a / 2), ∀ᶠ j in atTop,
        ∃ r s, (S j).IsCoveringMaterialCut p a r m ∧ (S j).IsCoveringMaterialCut p b s m ∧
          ∃ i : (S j).position ⁻¹' Metric.closedBall p s ⊆ (S j).position ⁻¹' Metric.closedBall p r,
            Bijective (continuous_inclusion i).connectedComponentsMap := by
    refine (eventually_all_finite hZ).mpr ?_
    intro p hp
    obtain ⟨m, hm, hθ, h⟩ := hcuts p (hsub hp)
    filter_upwards [h] with a ha
    refine ⟨m, hm, hθ, ?_⟩
    intro b hb
    filter_upwards [ha.2.2 b hb] with j hj
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩, hpair⟩ := hj
    exact ⟨r, s, hr, hs, hpair r s hr hs⟩
  filter_upwards [hall] with a ha
  intro b hb
  refine (eventually_all_finite hZ).mpr ?_
  intro p hp
  obtain ⟨m, hm, hθ, h⟩ := ha p hp
  filter_upwards [h b hb] with j hj
  obtain ⟨r, s, hr, hs, hi⟩ := hj
  exact ⟨m, r, s, hm, hθ, hr, hs, hi⟩

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M]
    [Nonempty M] [BorelSpace E]
    {F : ℝ × M → E} {μ ν : ℝ → Measure E} {σ : ℝ → Measure M} {y : E} {T : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ} {k t : ℕ → ℝ}
    {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}

/-- One regular atlas at the threshold determined by the initial area bound.
The material selection on the common diagonal keeps the prescribed weak limit,
the chosen concentration measure and the covering cuts with their exact counts. -/
public theorem HasIntegralGaussianBlowup.exists_atlas_with_nested_cuts
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    {D : ℝ} (hd : d ≤ D) :
    ∃ Q, HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold D) B ∧
      ∃ L : UnconditionalShrinkerAtlasData M E S W ν θ Q,
        HasGaussianBlowupSelection F σ y T (k ∘ L.diag) (t ∘ L.diag) (S ∘ L.diag)
          W (ν (-1)) Λ C B ∧
        ∀ p ∈ (ν (-1)).support \ Q,
          ∃ m : ℕ, 0 < m ∧ θ p = m ∧ HasNestedMaterialCuts (S ∘ L.diag) p m := by
  obtain ⟨Q, hQ, hcuts⟩ := h.nested_material_cuts_at_threshold hsel hd
    (branchedConcentrationThreshold_pos D) le_rfl
  obtain ⟨L⟩ := exists_unconditional_shrinker_chart_atlas h hsel hQ hcuts
  refine ⟨Q, hQ, L, hsel.comp_strictMono L.strictMono_diag, ?_⟩
  intro p hp
  obtain ⟨m, hm, hθ, hn⟩ := hcuts p hp
  exact ⟨m, hm, hθ, HasNestedMaterialCuts.comp_strictMono hn L.strictMono_diag⟩

end LeanGeometry.Ilmanen1995

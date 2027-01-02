module

public import LeanGeometry.Ilmanen1995.AtlasAnnularEnds
public import LeanGeometry.Ilmanen1995.AtlasOpenMultiplicity
public import LeanGeometry.Ilmanen1995.AnnularMassSum

/-! # Actual annular ends and the mass they carry

Ilmanen (1995), proof of Theorem 1, p. 25, Step 4. On every sufficiently
small punctured ball the regular atlas is a finite disjoint union of annuli.
Their images can overlap. The measure of each end counts precisely the fibers
of its radial parametrization. This local statement gives neither the uniform
radius nor the branch-index error estimate of Lemma 12.
-/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

private theorem card_comp_fiber {A B E : Type*} (f : B → E) {u : A → B}
    (hu : Injective u) (z : E) :
    Nat.card ↥((f ∘ u) ⁻¹' {z}) = Nat.card ↥(range u ∩ f ⁻¹' {z}) := by
  have h : BijOn u ((f ∘ u) ⁻¹' {z}) (range u ∩ f ⁻¹' {z}) := by
    refine ⟨fun a ha ↦ ⟨mem_range_self _, ha⟩, hu.injOn, ?_⟩
    rintro _ ⟨⟨a, rfl⟩, ha⟩
    exact ⟨a, ha, rfl⟩
  exact Nat.card_congr (h.equiv u)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}

/-- The annuli actually cover the punctured preimage. Each end is proper
over the punctured ball and its own fiber count gives its share of the mass. -/
public theorem UnconditionalShrinkerAtlasData.exists_annular_ends_with_mass
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B) (q : E) (hq : q ∈ Q) :
    ∃ δ > 0, ball q δ ∩ Q ⊆ {q} ∧ ∀ r ∈ Ioc 0 δ,
      ∃ (n : ℕ) (ψ : Fin n → 𝔻* → D.atlas.manifold), 0 < n ∧
        (∀ i, IsOpenEmbedding (ψ i)) ∧
        (∀ i z, ‖D.atlas.immersion (ψ i z) - q‖ = r * ‖(z : ℂ)‖) ∧
        Pairwise (fun i j ↦ Disjoint (range (ψ i)) (range (ψ j))) ∧
        D.atlas.immersion ⁻¹' (ball q r \ {q}) = ⋃ i, range (ψ i) ∧
        (∀ i, ∀ K : Set E, IsCompact K → K ⊆ ball q r \ {q} →
          IsCompact ((D.atlas.immersion ∘ ψ i) ⁻¹' K)) ∧
        (∀ i, Measurable (fun z ↦
          (Nat.card ↥((D.atlas.immersion ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞))) ∧
        (ν (-1)).restrict (ball q r \ {q}) =
          ∑ i, (μHE[2] : Measure E).withDensity
            (fun z ↦ (Nat.card ↥((D.atlas.immersion ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞)) := by
  obtain ⟨δ, hδ, hiso, hends⟩ := D.exists_annular_ends h hsel hQ q hq
  refine ⟨δ, hδ, hiso, ?_⟩
  intro r hr
  obtain ⟨n, ψ, hn, he, hrad, hp, hc⟩ := hends r hr
  let U (i : Fin n) := range (ψ i)
  have ho (i : Fin n) : IsOpen (U i) := (he i).isOpen_range
  have hm (i : Fin n) := D.measurable_card_open_fiber (U i) (ho i)
  have hcard (i : Fin n) : (fun z ↦ (Nat.card ↥((D.atlas.immersion ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞)) =
      fun z ↦ (Nat.card ↥(U i ∩ D.atlas.immersion ⁻¹' {z}) : ℝ≥0∞) :=
    funext fun z ↦ congrArg Nat.cast (card_comp_fiber _ (he i).injective z)
  refine ⟨n, ψ, hn, he, hrad, hp, hc, ?_, fun i ↦ (hcard i).symm ▸ hm i, ?_⟩
  · intro i K hK hsub
    have ha : K ⊆ Qᶜ := fun x hx hxQ ↦
      (hsub hx).2 (hiso ⟨ball_subset_ball hr.2 (hsub hx).1, hxQ⟩)
    have htot := D.isCompact_preimage K hK ha
    let L := ⋃ j, ⋃ (_ : j ≠ i), U j
    have hl : IsOpen L := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ ho j
    have hImage : ψ i '' ((D.atlas.immersion ∘ ψ i) ⁻¹' K) =
        D.atlas.immersion ⁻¹' K \ L := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨hz, fun hmem ↦ ?_⟩
        obtain ⟨j, hji, hj⟩ := mem_iUnion₂.mp hmem
        exact disjoint_left.mp (hp hji) hj (mem_range_self z)
      · rintro ⟨hx, hnL⟩
        have hcov : x ∈ ⋃ j, range (ψ j) := hc ▸ preimage_mono hsub hx
        obtain ⟨j, hj⟩ := mem_iUnion.mp hcov
        have heq : j = i := by
          by_contra hne
          exact hnL (mem_iUnion₂.mpr ⟨j, hne, hj⟩)
        subst j
        obtain ⟨z, rfl⟩ := hj
        exact ⟨z, hx, rfl⟩
    rw [(he i).isEmbedding.isCompact_iff, hImage]
    exact htot.diff hl
  · rw [D.mass_eq_withDensity_card_fiber h hQ.2.2.2.2.1]
    refine (sum_withDensity_card_restrict _ _ U
      (measurableSet_ball.diff (measurableSet_singleton _)) hp hc D.finite_fiber hm).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (μHE[2] : Measure E).withDensity (hcard i).symm

end LeanGeometry.Ilmanen1995

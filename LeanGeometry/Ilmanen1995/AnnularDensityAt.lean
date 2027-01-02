module

public import LeanGeometry.Ilmanen1995.ConformalPunctureFilling
public import LeanGeometry.Ilmanen1995.AtlasAnnularMass

/-! # Individual and total densities of the radial ends

Ilmanen (1995), §4, Step 4 and Lemma 12. The annular parametrizations used
for the material mass decomposition also determine the positive indices.
The sum gives the density of the full measure at the concentration point.
The puncture filling leaves all these multiplicity counts unchanged.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ENNReal

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- The actual annuli and their individual contribution to the density. -/
@[expose] public def HasAnnularDensityAt {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (f : X → E) (q : E) (r : ℝ) : Prop :=
  ∃ (n : ℕ) (ψ : Fin n → 𝔻* → X), 0 < n ∧
    (∀ i, IsOpenEmbedding (ψ i)) ∧
    (∀ i z, ‖f (ψ i z) - q‖ = r * ‖(z : ℂ)‖) ∧
    Pairwise (fun i j ↦ Disjoint (range (ψ i)) (range (ψ j))) ∧
    f ⁻¹' (ball q r \ {q}) = ⋃ i, range (ψ i) ∧
    (∀ i, ∀ K : Set E, IsCompact K → K ⊆ ball q r \ {q} →
      IsCompact ((f ∘ ψ i) ⁻¹' K)) ∧
    (∀ i, Measurable (fun z ↦
      (Nat.card ↥((f ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞))) ∧
    μ.restrict (ball q r \ {q}) =
      ∑ i, (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ↥((f ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞)) ∧
    ∃ κ : Fin n → ℕ, (∀ i, 0 < κ i) ∧
      (∀ i, Tendsto (fun s ↦
        ((μHE[2] : Measure E).withDensity
          (fun z ↦ (Nat.card ↥((f ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞))).real (ball q s) /
          (Real.pi * s^2)) (𝓝[>] 0) (𝓝 (κ i : ℝ))) ∧
      Tendsto (fun s ↦ μ.real (ball q s) / (Real.pi * s^2))
        (𝓝[>] 0) (𝓝 ((∑ i, κ i : ℕ) : ℝ))

/-- Filling in the end points preserves the very same annular measures
and both the individual and total density limits. -/
public theorem HasAnnularDensityAt.punctureFilling {Y ι E : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {g : Y → E} {q : E} {r : ℝ} {Q : Set E}
    {φ : ι → 𝔻* → Y} {c : ι → E} (hends : HasAnnularDensityAt μ g q r)
    (hemb : ∀ i, IsOpenEmbedding (φ i)) (hc : ∀ i, c i ∈ Q) (hiso : ball q r ∩ Q ⊆ {q}) :
    HasAnnularDensityAt μ (PunctureFilling.extend (φ := φ) g c) q r := by
  let f : PunctureFilling φ → E := PunctureFilling.extend g c
  change HasAnnularDensityAt μ f q r
  let u := PunctureFilling.incl φ
  have hu := PunctureFilling.isOpenEmbedding_incl (φ := φ) (fun i ↦ (hemb i).continuous)
  obtain ⟨n, ψ, hn, he, hrad, hp, hcov, hK, hm, hmass, hdensity⟩ := hends
  refine ⟨n, fun i ↦ u ∘ ψ i, hn, fun i ↦ hu.comp (he i), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i z
    change ‖PunctureFilling.extend g c (PunctureFilling.incl φ (ψ i z)) - q‖ = _
    rw [PunctureFilling.extend_incl]
    exact hrad i z
  · intro i j hij
    rw [range_comp, range_comp]
    exact Set.disjoint_image_of_injective hu.injective (hp hij)
  · ext x
    induction x using PunctureFilling.induction with
    | incl y =>
      simp only [mem_preimage, f, PunctureFilling.extend_incl]
      change y ∈ g ⁻¹' (ball q r \ {q}) ↔ _
      rw [hcov]
      simp only [range_comp, ← image_iUnion, u]
      exact ⟨fun h ↦ mem_image_of_mem _ h, fun ⟨z, hz, e⟩ ↦ hu.injective e ▸ hz⟩
    | center i =>
      have hx : c i ∉ ball q r \ {q} := fun hz ↦ hz.2 (hiso ⟨hz.1, hc i⟩)
      simp only [mem_preimage, f, PunctureFilling.extend_center, hx, false_iff]
      rintro hmem
      obtain ⟨j, z, hz⟩ := mem_iUnion.mp hmem
      exact PunctureFilling.incl_ne_center _ _ hz

  all_goals
    have hh (i : Fin n) : f ∘ (u ∘ ψ i) = g ∘ ψ i :=
      funext fun z ↦ PunctureFilling.extend_incl _ _ _
    simp only [hh]
    assumption

end LeanGeometry.Ilmanen1995

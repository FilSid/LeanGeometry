module

public import LeanGeometry.Ilmanen1995.BlowupAtlasUnconditionalEnds
import LeanGeometry.Ilmanen1995.BranchedEndLemma12
import LeanGeometry.Ilmanen1995.RadialEndCap
import LeanGeometry.Ilmanen1995.ScaledPuncturedCharts
import Mathlib.Tactic.Choose

/-! # Annular ends of the regular limit atlas

Ilmanen (1995), Theorem 1, p. 25, step 4. Around each concentration point,
the preimage of every sufficiently small punctured ball splits into finitely
many open annuli. Rescaling the punctured charts preserves the radial formula.
Disjointness is on the parametrizing surface, so coincident images in the
ambient space are allowed.
-/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

private theorem exists_radial_annulus
    {Y ι E : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [NormedAddCommGroup E]
    {f : Y → E} {φ : ι → 𝔻* → Y} {q : E} {r w : ℝ}
    (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hat : ∀ i, PunctureFilling.puncturedDiscChart (hφ i) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ Y)
    (i : ι) (hrad : ∀ z : 𝔻*, ‖f (φ i z) - q‖ = w * ‖(z : ℂ)‖)
    (hr : 0 < r) (hrw : r < w) :
    ∃ ψ : 𝔻* → Y, IsOpenEmbedding ψ ∧ (∀ z, ‖f (ψ z) - q‖ = r * ‖(z : ℂ)‖) ∧
      range ψ = range (φ i) ∩ f ⁻¹' (ball q r \ {q}) := by
  have hw := hr.trans hrw
  have hl := div_pos hr hw
  obtain ⟨e, ht, hs, _, _, he⟩ := exists_scaledPuncturedCharts (l := fun _ ↦ r / w)
    hφ hat (fun _ ↦ hl) (fun _ ↦ (div_lt_one hw).mpr hrw)
  let d := (e i).toHomeomorphSourceTarget.trans (Homeomorph.setCongr (ht i))
  let ψ : 𝔻* → Y := Subtype.val ∘ d.symm
  obtain ⟨hψ, hrange⟩ := isOpenEmbedding_of_homeomorph_open (e i).open_source d
  have hnorm (z : 𝔻*) : ‖f (ψ z) - q‖ = r * ‖(z : ℂ)‖ := by
    have hx : ψ z ∈ (e i).source := (d.symm z).property
    have hz : e i (ψ z) = (z : ℂ) := congrArg Subtype.val (d.apply_symm_apply z)
    rw [norm_sub_eq_scaledPuncturedChart (hs i) (he i) hl hrad _ hx, hz,
      mul_div_cancel₀ _ hw.ne']
  refine ⟨ψ, hψ, hnorm, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have hx : ψ z ∈ (e i).source := (d.symm z).property
      rw [hs i] at hx
      exact image_subset_range _ _ hx
    · rw [mem_ball, dist_eq_norm, hnorm]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp z.property.1)
    · exact sub_ne_zero.mp (norm_pos_iff.mp ((hnorm z).symm ▸
        mul_pos hr (norm_pos_iff.mpr (show (z : ℂ) ≠ 0 from z.property.2))))
  · rintro _ ⟨⟨z, rfl⟩, hz, _⟩
    change φ i z ∈ range (Subtype.val ∘ d.symm)
    rw [hrange, hs i]
    refine ⟨z, ?_, rfl⟩
    rw [mem_ball, dist_eq_norm, hrad] at hz
    exact (lt_div_iff₀' hw).mpr hz

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}

/-- Over a small punctured ball at a concentration point, the regular atlas consists
of finitely many disjoint annuli parametrized by the punctured unit disc. -/
public theorem UnconditionalShrinkerAtlasData.exists_annular_ends
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B) (q : E) (hq : q ∈ Q) :
    ∃ δ > 0, ball q δ ∩ Q ⊆ {q} ∧ ∀ r ∈ Ioc 0 δ,
      ∃ (n : ℕ) (ψ : Fin n → 𝔻* → D.atlas.manifold), 0 < n ∧
        (∀ i, IsOpenEmbedding (ψ i)) ∧
        (∀ i z, ‖D.atlas.immersion (ψ i z) - q‖ = r * ‖(z : ℂ)‖) ∧
        Pairwise (fun i j ↦ Disjoint (range (ψ i)) (range (ψ j))) ∧
        D.atlas.immersion ⁻¹' (ball q r \ {q}) = ⋃ i, range (ψ i) := by
  let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
  obtain ⟨ι, φ, c, w, hφ, hw, hrad, _, hc, hfin, hat, hT2, _, _, hcont, _, hpre,
    _, _, hcompact, _⟩ := unconditional_theorem1_punctureFilling h hsel hQ D
  obtain ⟨s, hs, hbelow, hcover⟩ :=
    exists_radialEndCap hφ hw hrad hfin hT2 hcont hpre hcompact q hq
  obtain ⟨U, hU, hUq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hQ.2.2.2.2.1 q hq
  have hqU : q ∈ U := (show q ∈ U ∩ Q by rw [hUq]; exact mem_singleton _).1
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU q hqU
  refine ⟨min s ρ, lt_min hs hρ, ?_, ?_⟩
  · rw [← hUq]
    exact inter_subset_inter_left Q ((ball_subset_ball (min_le_right _ _)).trans hρU)
  intro r hr
  have hrs := hr.2.trans (min_le_left s ρ)
  let J := ↥{i | c i = q}
  let _ : Finite J := (hfin q hq).to_subtype
  obtain ⟨j, hj⟩ := hc hq
  let _ : Nonempty J := ⟨⟨j, hj⟩⟩
  let a := (Finite.equivFin J).symm
  have ha (i : Fin (Nat.card J)) : c (a i).val = q := (a i).property
  have hcharts (i : Fin (Nat.card J)) :
      ∃ ψ : 𝔻* → D.atlas.manifold, IsOpenEmbedding ψ ∧
        (∀ z, ‖D.atlas.immersion (ψ z) - q‖ = r * ‖(z : ℂ)‖) ∧
        range ψ = range (φ (a i).val) ∩ D.atlas.immersion ⁻¹' (ball q r \ {q}) := by
    apply exists_radial_annulus hφ hat (a i).val _ hr.1 (hrs.trans_lt (hbelow _ (ha i)))
    intro z
    rw [← hrad, ha i]
  choose ψ he hψ hrange using hcharts
  refine ⟨Nat.card J, ψ, Nat.card_pos, he, hψ, ?_, ?_⟩
  · intro i j hij
    rw [hrange, hrange]
    refine disjoint_left.mpr fun y hi hj ↦ ?_
    have huniq := hcover y (ball_subset_ball hrs hi.2.1)
    exact hij (a.injective (Subtype.ext (huniq.unique ⟨ha i, hi.1⟩ ⟨ha j, hj.1⟩)))
  · refine Subset.antisymm ?_ (iUnion_subset fun i ↦ ?_)
    · intro y hy
      obtain ⟨k, ⟨hk, hyk⟩, _⟩ := hcover y (ball_subset_ball hrs hy.1)
      obtain ⟨i, hi⟩ := a.surjective (⟨k, hk⟩ : J)
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [hrange, hi]
      exact ⟨hyk, hy⟩
    · rw [hrange]
      exact inter_subset_right

end LeanGeometry.Ilmanen1995

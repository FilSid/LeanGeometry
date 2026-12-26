module

public import LeanGeometry.Ilmanen1995.BlowupAtlasEndFlatness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional Punctured-Disc Compatibility & Puncture-Filled Branched Self-Shrinker
(Ilmanen 1995, Theorem 1, Step 4)

Building on `BlowupAtlasEndFlatness.lean` and `BlowupAtlasLemma12.lean`, this module delivers:

1. `unconditional_lemma12_double_isolating_annuli`:
   Constructs double-isolating radii `r_iso : E → ℝ` around every `q ∈ Q` below any threshold
   `ε₃ > 0` together with compactness of every closed punctured-annulus preimage
   `D.atlas.immersion ⁻¹' (closedBall q b \ ball q a)` (`0 < a` and `b < 2 * r_iso q`).
2. `unconditional_atlas_puncturedDiscChart_mem_maximalAtlas`:
   Constructs the sigma-indexed punctured-disc end family `(φ, c, κ)` directly from
   `exists_branched_puncturedDisc_end` and `Lemma12EndData D.atlas Q`, and proves
   `hφ_atlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ D.atlas.manifold`
   whenever `π_{L q h}` is injective on the tangent space at every point of `A_end q h`.
3. `unconditional_atlas_punctureFilling_shrinker`:
   Constructs the smooth puncture-filled 2-manifold `X := TauCeti.PunctureFilling φ` carrying
   both `IsManifold 𝓘(ℝ, ℂ) ∞ X` and `IsManifold 𝓘(ℝ, Plane) ∞ X`, continuous proper extended
   immersion `θ_map := PunctureFilling.extend D.atlas.immersion c` with exact range
   `(ν (-1)).support`, branch locus `θ_map ⁻¹' Q = range (PunctureFilling.center φ)`, exact
   branch-order normal form `z ↦ δ * z ^ (κ i)` (`κ i ≥ 1`) around every branch point,
   and smooth classical self-shrinker PDE (5) at every regular point `incl φ y ∈ X \ θ_map ⁻¹' Q`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

section DoubleIsolatingAnnuli

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Double-isolating radii and proper closed annuli on `D.atlas`**:
From `hQ_disc : IsDiscrete Q`, locally finite curvature measure `Λ`, and any threshold `ε₃ > 0`,
constructs `r_iso : E → ℝ` around every `q ∈ Q` with `0 < r_iso q`,
`ball q (2 * r_iso q) ∩ Q = {q}`, `(‖q‖ + 2 * r_iso q) * (2 * r_iso q) < 1`,
`Λ (ball q (2 * r_iso q) \ {q}) < ENNReal.ofReal (ε₃ ^ 2)`, and compactness of
`D.atlas.immersion ⁻¹' (closedBall q b \ ball q a)` for all `0 < a` and `b < 2 * r_iso q`. -/
public theorem unconditional_lemma12_double_isolating_annuli
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hQ_disc : IsDiscrete Q)
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ]
    {ε₃ : ℝ} (hε₃ : 0 < ε₃) :
    ∃ r_iso : E → ℝ, ∀ q ∈ Q,
      0 < r_iso q ∧
      Metric.ball q (2 * r_iso q) ∩ Q = {q} ∧
      (‖q‖ + 2 * r_iso q) * (2 * r_iso q) < 1 ∧
      Λ (Metric.ball q (2 * r_iso q) \ {q}) < ENNReal.ofReal (ε₃ ^ 2) ∧
      ∀ {a b : ℝ}, 0 < a → b < 2 * r_iso q →
        IsCompact (D.atlas.immersion ⁻¹' (Metric.closedBall q b \ Metric.ball q a)) := by
  obtain ⟨r_iso, hr⟩ := exists_double_isolating_radii hQ_disc Λ hε₃
  refine ⟨r_iso, fun q hq ↦ ?_⟩
  obtain ⟨hpos, hiso, hrad, hcurv⟩ := hr q hq
  exact ⟨hpos, hiso, hrad, hcurv, fun ha hb ↦
    isCompact_preimage_closedAnnulus D hiso ha hb⟩

end DoubleIsolatingAnnuli

section SmoothEndCompatibility

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Unconditional branched ends + smooth `hφ_atlas` compatibility on `D.atlas`**:
Constructs the sigma-indexed punctured-disc end family `(φ, c, κ)` directly from
`exists_branched_puncturedDisc_end` and `Lemma12EndData D.atlas Q`, proving both the exact
branch-order projection normal form and that every
`PunctureFilling.puncturedDiscChart (hφ_emb i)` lies in
`IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ D.atlas.manifold` whenever the limiting-plane
projection `L q h` is injective on the tangent space at every point of `A_end q h`. -/
public theorem unconditional_atlas_puncturedDiscChart_mem_maximalAtlas
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hQ_sub : Q ⊆ (ν (-1)).support)
    (hq_null : ∀ q ∈ Q, (ν (-1)) {q} = 0)
    (L12 : Lemma12EndData D.atlas Q)
    (hproj_inj : ∀ (q : ↥Q) (h : Fin (L12.s q)) (y : D.atlas.manifold),
      y ∈ L12.A_end q h →
      let j := D.atlas.chosenIdx y
      let a := D.atlas.sheetChart j y
      Injective (((L12.L q h).orthogonalProjectionOnto).comp (fderiv ℝ (D.atlas.G j) a))) :
    let ι := Σ q : ↥Q, Fin (L12.s q)
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    ∃ (φ : ι → 𝔻* → D.atlas.manifold) (c : ι → E) (κ : ι → ℕ)
      (hφ_emb : ∀ i, IsOpenEmbedding (φ i)),
      (∀ i, 1 ≤ κ i) ∧
      (∀ i, Continuous (φ i)) ∧
      (∀ i, ∀ z : 𝔻*, φ i z ∈ L12.A_end i.1 i.2) ∧
      (∀ i, c i ∈ Q) ∧
      (Q ⊆ range c) ∧
      (∀ i, Tendsto (D.atlas.immersion ∘ φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 (c i))) ∧
      (∀ q ∈ Q, {i : ι | c i = q}.Finite) ∧
      (∀ q ∈ Q, ∃ r_q : ℝ, 0 < r_q ∧
        ∃ ρ : ι → ℝ, (∀ i, c i = q → 0 < ρ i ∧ ρ i < 1) ∧
          ∀ y : D.atlas.manifold, D.atlas.immersion y ∈ Metric.ball q r_q \ {q} →
            ∃ i : ι, c i = q ∧ ∃ w : 𝔻*, ‖(w : ℂ)‖ ≤ ρ i ∧ φ i w = y) ∧
      (∀ i : ι, ∀ z : 𝔻*,
        L12.iso i.1 i.2 ((L12.L i.1 i.2).orthogonalProjectionOnto (D.atlas.immersion (φ i z) - c i)) =
          (L12.δ i.1 i.2 : ℂ) * (z : ℂ) ^ (κ i)) ∧
      (∀ i : ι,
        PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
          IsManifold.maximalAtlas IC ∞ D.atlas.manifold) := by
  intro ι
  let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
  have hex : ∀ i : ι, ∃ (κi : ℕ) (_hκ : κi ≠ 0) (φi : 𝔻* → D.atlas.manifold)
      (hmem : ∀ z, φi z ∈ L12.A_end i.1 i.2),
      IsOpenEmbedding φi ∧
      range φi = L12.A_end i.1 i.2 ∧
      (∀ z : 𝔻*, (L12.p i.1 i.2 ⟨φi z, hmem z⟩ : ℂ) =
        L12.c₀ i.1 i.2 + (L12.δ i.1 i.2 : ℂ) * (z : ℂ) ^ κi) ∧
      Tendsto (D.atlas.immersion ∘ φi) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 i.1.val) := by
    intro ⟨q, h⟩
    let _ : ConnectedSpace ↥(L12.A_end q h) := L12.hA_conn q h
    obtain ⟨κi, hκ, φi, hmem, hemb, hrng, _, hnorm, hlim⟩ :=
      exists_branched_puncturedDisc_end D.atlas (L12.hA_open q h) (L12.hδ_pos q h)
        (L12.hloc q h) (L12.hprop q h) (L12.hsurj q h) (L12.w₀ q h)
    have hbd : ∀ z : 𝔻*, dist (D.atlas.immersion (φi z)) q.val ≤ (2 * L12.δ q h) * ‖(z : ℂ)‖ ^ κi := by
      intro z
      have h1 := L12.hcone q h ⟨φi z, hmem z⟩
      have h2 : (L12.p q h ⟨φi z, hmem z⟩ : ℂ) - L12.c₀ q h =
          (L12.δ q h : ℂ) * (z : ℂ) ^ κi := by
        rw [hnorm z, add_sub_cancel_left]
      rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (L12.hδ_pos q h).le, norm_pow] at h1
      linarith
    exact ⟨κi, hκ, φi, hmem, hemb, hrng, hnorm, hlim hbd⟩
  choose κ hκ φ hmem hφ_emb hφ_range hφ_norm hφ_lim using hex
  let c : ι → E := fun i ↦ i.1.val
  refine ⟨φ, c, κ, hφ_emb,
    fun i ↦ Nat.pos_of_ne_zero (hκ i),
    fun i ↦ (hφ_emb i).continuous,
    hmem,
    fun i ↦ i.1.property,
    ?_,
    hφ_lim,
    ?_,
    ?_,
    ?_,
    ?_⟩
  · -- `Q ⊆ range c`
    intro q hq
    have hs_pos : 1 ≤ L12.s ⟨q, hq⟩ :=
      nonempty_ends_of_double_isolating hq (hQ_sub hq) (hq_null q hq) D.range_eq
        (L12.hQ_iso2 q hq) (L12.hr_pos q hq) (L12.hcover ⟨q, hq⟩)
    exact ⟨⟨⟨q, hq⟩, ⟨0, hs_pos⟩⟩, rfl⟩
  · -- `hc_fin`
    intro q hq
    let f : Fin (L12.s ⟨q, hq⟩) → ι := fun h ↦ ⟨⟨q, hq⟩, h⟩
    have hsub : {i : ι | c i = q} ⊆ range f := by
      rintro ⟨⟨q', hq'⟩, h⟩ heq
      have hqq : q' = q := heq
      subst hqq
      exact ⟨h, rfl⟩
    exact (finite_range f).subset hsub
  · -- `hend_cover`
    intro q hq
    obtain ⟨r_q, hrq_pos, hrq_le, hρ_all⟩ := L12.hinner ⟨q, hq⟩
    choose ρ_h hρ_pos hρ_lt hρ_cov using hρ_all
    classical
    let ρ : ι → ℝ := fun i ↦
      if h : i.1.val = q then
        ρ_h (Fin.cast (by congr 1; exact Subtype.ext h) i.2)
      else 1 / 2
    refine ⟨r_q, hrq_pos, ρ, ?_, ?_⟩
    · intro i hi
      change i.1.val = q at hi
      dsimp only [ρ]
      rw [dite_eq_left hi]
      exact ⟨hρ_pos _, hρ_lt _⟩
    · intro y hy
      have hy_iso : y ∈ D.atlas.immersion ⁻¹' (Metric.ball q (L12.r_iso q) \ {q}) :=
        ⟨Metric.ball_subset_ball hrq_le hy.1, hy.2⟩
      rw [L12.hcover ⟨q, hq⟩] at hy_iso
      obtain ⟨h, hyh⟩ := mem_iUnion.mp hy_iso
      let i : ι := ⟨⟨q, hq⟩, h⟩
      obtain ⟨w, hwρ, hφw⟩ := hρ_cov h (φ i) (hφ_range i) y hyh hy
      refine ⟨i, rfl, w, ?_, hφw⟩
      have hρ_eq : ρ i = ρ_h h := by simp [ρ, i]
      rwa [hρ_eq]
  · -- Exact branch-order projection normal form (centered at `c i`)
    intro i z
    have hp := hφ_norm i z
    rw [L12.hp_eq i.1 i.2 ⟨φ i z, hmem i z⟩, L12.hc₀_eq i.1 i.2] at hp
    have hsub : L12.iso i.1 i.2
        ((L12.L i.1 i.2).orthogonalProjectionOnto (D.atlas.immersion (φ i z) - c i)) =
        L12.iso i.1 i.2 ((L12.L i.1 i.2).orthogonalProjectionOnto (D.atlas.immersion (φ i z))) -
        L12.iso i.1 i.2 ((L12.L i.1 i.2).orthogonalProjectionOnto i.1.val) := by
      simp only [c, map_sub]
    rw [hsub, hp, add_sub_cancel_left]
  · -- Smooth compatibility `hφ_atlas`
    intro i
    have hnorm_abs : ∀ z : 𝔻*,
        L12.iso i.1 i.2 ((L12.L i.1 i.2).orthogonalProjectionOnto (D.atlas.immersion (φ i z))) =
          L12.c₀ i.1 i.2 + (L12.δ i.1 i.2 : ℂ) * (z : ℂ) ^ (κ i) := by
      intro z
      have hp := hφ_norm i z
      rwa [L12.hp_eq i.1 i.2 ⟨φ i z, hmem i z⟩] at hp
    exact puncturedDiscChart_mem_maximalAtlas_of_normalForm D.atlas (hφ_emb i) (L12.iso i.1 i.2)
      (L12.hδ_pos i.1 i.2) (Nat.pos_of_ne_zero (hκ i)) hnorm_abs
      (fun z ↦ hproj_inj i.1 i.2 (φ i z) (hmem i z))

/-- **Unconditional puncture-filled branched self-shrinker on `D.atlas`**:
From `D : UnconditionalShrinkerAtlasData M E S W ν θ Q`, `L12 : Lemma12EndData D.atlas Q`,
and tangent-plane projection injectivity `hproj_inj` on each end, constructs the smooth
2-manifold `X := TauCeti.PunctureFilling φ` carrying both `IsManifold 𝓘(ℝ, ℂ) ∞ X` and
`IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ X`, together with the continuous proper extended immersion
`θ_map := PunctureFilling.extend D.atlas.immersion c : X → E` satisfying:
- exact range `(ν (-1)).support`,
- branch locus `θ_map ⁻¹' Q = range (PunctureFilling.center φ)`,
- exact branch-order normal form `z ↦ δ * z ^ (κ i)` (`κ i ≥ 1`) around every branch point,
- smooth classical self-shrinker chart solving Eq. (5) at every regular point
  `x = PunctureFilling.incl φ y ∈ X \ θ_map ⁻¹' Q`. -/
public theorem unconditional_atlas_punctureFilling_shrinker
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hQ_fin : ∀ K : Set E, IsCompact K → (Q ∩ K).Finite)
    (hQ_sub : Q ⊆ (ν (-1)).support)
    (hq_null : ∀ q ∈ Q, (ν (-1)) {q} = 0)
    (L12 : Lemma12EndData D.atlas Q)
    (hproj_inj : ∀ (q : ↥Q) (h : Fin (L12.s q)) (y : D.atlas.manifold),
      y ∈ L12.A_end q h →
      let j := D.atlas.chosenIdx y
      let a := D.atlas.sheetChart j y
      Injective (((L12.L q h).orthogonalProjectionOnto).comp (fderiv ℝ (D.atlas.G j) a))) :
    let ι := Σ q : ↥Q, Fin (L12.s q)
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    ∃ (φ : ι → 𝔻* → D.atlas.manifold) (c : ι → E) (κ : ι → ℕ)
      (hφ_emb : ∀ i, IsOpenEmbedding (φ i)),
      let X := PunctureFilling φ
      let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
      let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
      let θ_map : X → E := PunctureFilling.extend D.atlas.immersion c
      @IsManifold ℝ _ ℂ _ _ ℂ _ IC ∞ X _ cX ∧
      @IsManifold ℝ _ Plane _ _ Plane _ IP ∞ X _ pX ∧
      Continuous θ_map ∧
      range θ_map = (ν (-1)).support ∧
      θ_map ⁻¹' Q = range (PunctureFilling.center φ) ∧
      (∀ K' : Set E, IsCompact K' → IsCompact (θ_map ⁻¹' K')) ∧
      (∀ i, 1 ≤ κ i) ∧
      (∀ i : ι, ∀ z : 𝔻*,
        L12.iso i.1 i.2
          ((L12.L i.1 i.2).orthogonalProjectionOnto
            (θ_map (PunctureFilling.disc φ i ⟨z.1, z.2.1⟩) - c i)) =
          (L12.δ i.1 i.2 : ℂ) * (z : ℂ) ^ (κ i)) ∧
      (∀ y : D.atlas.manifold, ∃ (j : D.atlas.ι) (a : ↥(D.atlas.V j)),
        D.atlas.ιMap j a = y ∧
        θ_map (PunctureFilling.incl φ y) = D.atlas.G j a.val ∧
        ContDiffOn ℝ ∞ (D.atlas.G j) (D.atlas.V j) ∧
        chartMeanCurvatureVector (D.atlas.G j) frame a.val +
          (1 / 2 : ℝ) • chartNormalPosition (D.atlas.G j) frame 0 a.val = 0) := by
  intro ι
  let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
  have _ : IsManifold IC ∞ D.atlas.manifold := atlasIsManifoldComplex D.atlas
  obtain ⟨φ, c, κ, hφ_emb, hκ, hφ_cont, _, hc_mem, hc_surj, hc_lim, hc_fin, hend_cov,
    hnorm, hφ_atlas⟩ :=
    unconditional_atlas_puncturedDiscChart_mem_maximalAtlas D hQ_sub hq_null L12 hproj_inj
  refine ⟨φ, c, κ, hφ_emb, ?_⟩
  let X := PunctureFilling φ
  let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
  let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
  let θ_map : X → E := PunctureFilling.extend D.atlas.immersion c
  have hθ_cont : Continuous θ_map :=
    continuous_extend_branched D.atlas.continuous_immersion hφ_cont hc_lim
  have hθ_range : range θ_map = (ν (-1)).support := by
    rw [range_extend_branched, D.range_eq]
    ext x
    constructor
    · rintro (⟨hxN, _⟩ | ⟨i, rfl⟩)
      · exact hxN
      · exact hQ_sub (hc_mem i)
    · intro hxN
      by_cases hxQ : x ∈ Q
      · exact Or.inr (hc_surj hxQ)
      · exact Or.inl ⟨hxN, hxQ⟩
  have hA_notQ : ∀ y : D.atlas.manifold, D.atlas.immersion y ∉ Q := fun y hy ↦ by
    have : D.atlas.immersion y ∈ (ν (-1)).support \ Q := D.range_eq ▸ mem_range_self y
    exact this.2 hy
  have hpre_Q : θ_map ⁻¹' Q = range (PunctureFilling.center φ) :=
    (preimage_Q_eq_range_center hA_notQ hc_mem).1
  have hprop : ∀ K' : Set E, IsCompact K' → IsCompact (θ_map ⁻¹' K') := fun K' hK' ↦
    isCompact_preimage_branched hQ_fin hA_notQ hc_mem hθ_cont D.isCompact_preimage hc_fin hend_cov hK'
  have hM_C : @IsManifold ℝ _ ℂ _ _ ℂ _ IC ∞ X _ cX :=
    PunctureFilling.isManifold hφ_emb hφ_atlas
  have hM_P : @IsManifold ℝ _ Plane _ _ Plane _ IP ∞ X _ pX :=
    isManifold_punctureFilling_plane hφ_emb hφ_atlas
  refine ⟨hM_C, hM_P, hθ_cont, hθ_range, hpre_Q, hprop, hκ, ?_, ?_⟩
  · intro i z
    have hdisc : PunctureFilling.extend D.atlas.immersion c (PunctureFilling.disc φ i ⟨z.1, z.2.1⟩) =
        D.atlas.immersion (φ i z) := by
      have heq : (⟨z.1, z.2.1⟩ : Set.Elem (Metric.ball (0 : ℂ) 1)) = inclusion sdiff_subset z := rfl
      rw [heq, PunctureFilling.disc_inclusion i z, PunctureFilling.extend_incl]
    rw [hdisc]
    exact hnorm i z
  · intro y
    obtain ⟨j, a, hmap, himm, hsm, hsh⟩ := atlas_regular_shrinker_chart_at D.atlas y
    have hincl : θ_map (PunctureFilling.incl φ y) = D.atlas.immersion y :=
      PunctureFilling.extend_incl D.atlas.immersion c y
    exact ⟨j, a, hmap, hincl.trans himm, hsm, hsh⟩

end SmoothEndCompatibility

end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
public import LeanGeometry.Ilmanen1995.BranchedEndLemma12
public import LeanGeometry.Ilmanen1995.BranchedEndConstruction
public import LeanGeometry.Ilmanen1995.BranchedEndInstance
public import LeanGeometry.Ilmanen1995.ConformalBranchedShrinker
public import LeanGeometry.Ilmanen1995.AnnularEndDecomposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Concrete Lemma 12 branched ends and conformal shrinker PDE on `UnconditionalShrinkerAtlasData.atlas`
(Ilmanen 1995, Theorem 1, Step 4)

This module connects `UnconditionalShrinkerAtlasData.atlas` (`BlowupChartAtlasOverlap.lean`)
with the Step 4 branched-end and conformal-PDE infrastructure (`BranchedEndLemma12.lean`,
`BranchedEndConstruction.lean`, `BranchedEndInstance.lean`, `ConformalBranchedShrinker.lean`):

1. **Complex manifold transport on `A.manifold`**:
   `atlasChartedSpaceComplex` and `atlasIsManifoldComplex` equip `A.manifold` with
   `ChartedSpace ℂ A.manifold` and `IsManifold 𝓘(ℝ, ℂ) ∞ A.manifold` transported from
   `ChartedSpace (ℝ × ℝ) A.manifold` via `complexToPlaneCLE.symm`.
2. **Double-isolating radii below an arbitrary small-curvature threshold**:
   `exists_double_isolating_radii` and `exists_eps_and_double_isolating_radii` construct
   `ε₃ > 0` below any Lemma 12 threshold `ε_lemma12 > 0` and isolating radii `r_iso : E → ℝ`
   around every `q ∈ Q` (`ball q (2 * r_iso q) ∩ Q = {q}`, `(‖q‖ + 2 * r_iso q) * (2 * r_iso q) < 1`,
   `Λ (ball q (2 * r_iso q) \ {q}) < ENNReal.ofReal (ε₃ ^ 2)`).
3. **Lemma 12 punctured-disc ends on `D.atlas`**:
   `Lemma12EndData` packages the local analytic Lemma 12 inputs around every `q ∈ Q`
   (finitely many approaching open connected ends `A_end q h`, unique limiting tangent planes
   `L q h ≃ₗᵢ[ℝ] ℂ`, proper surjective local homeomorphisms `p q h` onto
   `ball (c₀ q h) (δ q h) \ {c₀ q h}`, and linear cone bound `dist (A.immersion y) q ≤ 2 * ‖p y - c₀‖`).
   `unconditional_atlas_branched_ends` applies `exists_branched_ends_of_lemma12` directly to
   `D.atlas` and also exposes the exact branch-order normal form and
   `puncturedDiscChart_mem_maximalAtlas_of_atlas`.
4. **Local conformal / isothermal parametrizations solving Eq. (5) on `D.atlas`**:
   `atlas_regular_shrinker_chart_at` extracts from `D.atlas` at every regular point `y : A.manifold`
   a smooth chart `G i` solving `chartMeanCurvatureVector (G i) frame a + (1/2) • chartNormalPosition (G i) frame 0 a = 0`;
   `exists_atlas_isothermal_chart_at_zero` wraps Beltrami isothermal coordinates at `0`;
   `isConformalParamAt_of_atlas_isothermal` bridges any conformal parametrization solving Eq. (5)
   to `IsConformalParamAt (∂₁ f z) (∂₂ f z) (Δ f z) (f_perp z)`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

section ComplexManifoldTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Transported `ChartedSpace ℂ` structure on `A.manifold` via `complexToPlaneCLE.symm`. -/
@[expose, instance_reducible]
public noncomputable def atlasChartedSpaceComplex
    (A : EmbeddedShrinkerChartAtlas E) : ChartedSpace ℂ A.manifold :=
  chartedSpaceComplexOfPlane A.manifold

/-- Transported `IsManifold 𝓘(ℝ, ℂ) ∞` structure on `A.manifold` matching
`atlasChartedSpaceComplex A`. -/
public theorem atlasIsManifoldComplex (A : EmbeddedShrinkerChartAtlas E) :
    @IsManifold ℝ _ ℂ _ _ ℂ _ IC ∞ A.manifold _ (atlasChartedSpaceComplex A) :=
  isManifoldComplexOfPlane A.manifold

/-- A punctured-disc open embedding `φ i : 𝔻* → A.manifold` whose `puncturedDiscChart` is `C^∞`
in both directions belongs to the maximal atlas of `(A.manifold, atlasChartedSpaceComplex A)`. -/
public theorem puncturedDiscChart_mem_maximalAtlas_of_atlas
    (A : EmbeddedShrinkerChartAtlas E)
    {ι : Type*} {φ : ι → 𝔻* → A.manifold} {i : ι} (hφ_emb : IsOpenEmbedding (φ i))
    (hfwd :
      letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
      ContMDiffOn IC IC ∞ (PunctureFilling.puncturedDiscChart hφ_emb)
        (PunctureFilling.puncturedDiscChart hφ_emb).source)
    (hinv :
      letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
      ContMDiffOn IC IC ∞ (PunctureFilling.puncturedDiscChart hφ_emb).symm
        (PunctureFilling.puncturedDiscChart hφ_emb).target) :
    letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
    PunctureFilling.puncturedDiscChart hφ_emb ∈ IsManifold.maximalAtlas IC ∞ A.manifold := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have : IsManifold IC ∞ A.manifold := atlasIsManifoldComplex A
  exact puncturedDiscChart_mem_maximalAtlas_of_contMDiff hφ_emb hfwd hinv

end ComplexManifoldTransport

section IsolatingRadii

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Construct double-isolating radii `r_iso : E → ℝ` around every `q ∈ Q` below any positive
small-curvature threshold `ε₃ > 0`. -/
public theorem exists_double_isolating_radii
    {Q : Set E} (hQ_disc : IsDiscrete Q)
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ]
    {ε₃ : ℝ} (hε₃ : 0 < ε₃) :
    ∃ r_iso : E → ℝ, ∀ q ∈ Q,
      0 < r_iso q ∧
      Metric.ball q (2 * r_iso q) ∩ Q = {q} ∧
      (‖q‖ + 2 * r_iso q) * (2 * r_iso q) < 1 ∧
      Λ (Metric.ball q (2 * r_iso q) \ {q}) < ENNReal.ofReal (ε₃ ^ 2) := by
  classical
  have hex : ∀ q : E, q ∈ Q → ∃ r_q : ℝ, 0 < r_q ∧
      Metric.ball q (2 * r_q) ∩ Q = {q} ∧
      (‖q‖ + 2 * r_q) * (2 * r_q) < 1 ∧
      Λ (Metric.ball q (2 * r_q) \ {q}) < ENNReal.ofReal (ε₃ ^ 2) :=
    fun _ hq ↦ exists_isolating_radius_at hQ_disc Λ hq hε₃
  let r_iso : E → ℝ := fun q ↦ if hq : q ∈ Q then Classical.choose (hex q hq) else 1
  refine ⟨r_iso, fun q hq ↦ ?_⟩
  dsimp only [r_iso]
  rw [dite_eq_left hq]
  exact Classical.choose_spec (hex q hq)

/-- Simultaneously select `ε₃ > 0` satisfying both an eventual small-`ε` property `P` (e.g.
from `HasIntegralGaussianBlowup.unit_component_smooth_graphs`) and `ε₃ < ε_lemma12`, together
with double-isolating radii `r_iso : E → ℝ` at every `q ∈ Q`. -/
public theorem exists_eps_and_double_isolating_radii
    {P : ℝ → Prop} (hP : ∀ᶠ ε : ℝ in 𝓝[>] 0, P ε)
    {ε_lemma12 : ℝ} (hε_l12 : 0 < ε_lemma12)
    {Q : Set E} (hQ_disc : IsDiscrete Q)
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ] :
    ∃ (ε₃ : ℝ) (r_iso : E → ℝ),
      0 < ε₃ ∧ ε₃ < ε_lemma12 ∧ P ε₃ ∧
      ∀ q ∈ Q,
        0 < r_iso q ∧
        Metric.ball q (2 * r_iso q) ∩ Q = {q} ∧
        (‖q‖ + 2 * r_iso q) * (2 * r_iso q) < 1 ∧
        Λ (Metric.ball q (2 * r_iso q) \ {q}) < ENNReal.ofReal (ε₃ ^ 2) := by
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 ε_lemma12 := Ioo_mem_nhdsGT hε_l12
  obtain ⟨ε₃, ⟨hε₃_pos, hε₃_lt⟩, hPε₃⟩ := (hmem.and hP).exists
  obtain ⟨r_iso, hr_iso⟩ := exists_double_isolating_radii hQ_disc Λ hε₃_pos
  exact ⟨ε₃, r_iso, hε₃_pos, hε₃_lt, hPε₃, hr_iso⟩

end IsolatingRadii

section Lemma12EndsOnAtlas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Local analytic Lemma 12 end data on an `EmbeddedShrinkerChartAtlas E` around every
singular point `q ∈ Q`, with unique limiting tangent planes `L q h ≃ₗᵢ[ℝ] ℂ`, proper surjective
local homeomorphisms `p q h : ↥(A_end q h) → ball (c₀ q h) (δ q h) \ {c₀ q h}`, and the linear
cone bound `dist (A.immersion y) q ≤ 2 * ‖(p q h y : ℂ) - c₀ q h‖`. -/
public structure Lemma12EndData
    (A : EmbeddedShrinkerChartAtlas E) (Q : Set E) where
  /-- Pairwise-disjoint double-isolating radius at each `q ∈ Q`. -/
  r_iso : E → ℝ
  /-- Positivity of isolating radii on `Q`. -/
  hr_pos : ∀ q ∈ Q, 0 < r_iso q
  /-- Double isolation: `ball q (2 * r_iso q) ∩ Q = {q}`. -/
  hQ_iso2 : ∀ q ∈ Q, Metric.ball q (2 * r_iso q) ∩ Q = {q}
  /-- Number of approaching ends at each `q ∈ Q`. -/
  s : ↥Q → ℕ
  /-- Approaching open connected ends around each `q ∈ Q`. -/
  A_end : ∀ q : ↥Q, Fin (s q) → Set A.manifold
  /-- Openness of each approaching end. -/
  hA_open : ∀ q h, IsOpen (A_end q h)
  /-- Connectedness of each approaching end. -/
  hA_conn : ∀ q h, ConnectedSpace ↥(A_end q h)
  /-- Each punctured isolating ball pulls back to the union of approaching ends. -/
  hcover : ∀ q : ↥Q, A.immersion ⁻¹' (Metric.ball q.val (r_iso q.val) \ {q.val}) =
    ⋃ h : Fin (s q), A_end q h
  /-- Limiting 2D tangent plane of each approaching end. -/
  L : ∀ q : ↥Q, Fin (s q) → Submodule ℝ E
  /-- Each limiting tangent plane has real dimension 2. -/
  hL_dim : ∀ q h, Module.finrank ℝ (L q h) = 2
  /-- Linear isometry identifying each limiting tangent plane with `ℂ`. -/
  iso : ∀ q h, ↥(L q h) ≃ₗᵢ[ℝ] ℂ
  /-- Projected center `c₀ q h = iso q h (π_{L q h} q)`. -/
  c₀ : ∀ q : ↥Q, Fin (s q) → ℂ
  /-- Projected disc radius for each approaching end. -/
  δ : ∀ q : ↥Q, Fin (s q) → ℝ
  /-- Positivity of projected disc radii. -/
  hδ_pos : ∀ q h, 0 < δ q h
  /-- Orthogonal projection map onto `ball (c₀ q h) (δ q h) \ {c₀ q h}`. -/
  p : ∀ (q : ↥Q) (h : Fin (s q)),
    ↥(A_end q h) → Set.Elem (Metric.ball (c₀ q h) (δ q h) \ {c₀ q h})
  /-- `p q h` agrees with `iso q h ∘ π_{L q h} ∘ A.immersion`. -/
  hp_eq : ∀ q h (y : ↥(A_end q h)),
    (p q h y : ℂ) = iso q h ((L q h).orthogonalProjectionOnto (A.immersion y.val))
  /-- Center compatibility: `c₀ q h = iso q h (π_{L q h} q)`. -/
  hc₀_eq : ∀ q h, c₀ q h = iso q h ((L q h).orthogonalProjectionOnto q.val)
  /-- `p q h` is a local homeomorphism (from tangent plane within `< 1 / 2` of `L q h`). -/
  hloc : ∀ q h, IsLocalHomeomorph (p q h)
  /-- `p q h` is proper. -/
  hprop : ∀ q h, IsProperMap (p q h)
  /-- `p q h` is surjective. -/
  hsurj : ∀ q h, Surjective (p q h)
  /-- Basepoint in the punctured target disc. -/
  w₀ : ∀ (q : ↥Q) (h : Fin (s q)),
    Set.Elem (Metric.ball (c₀ q h) (δ q h) \ {c₀ q h})
  /-- Linear cone bound on each approaching end: `dist (A.immersion y) q ≤ 2 * ‖p y - c₀‖`. -/
  hcone : ∀ q h (y : ↥(A_end q h)),
    dist (A.immersion y.val) q.val ≤ 2 * ‖(p q h y : ℂ) - c₀ q h‖
  /-- Inner radius shrinking covering `ball q r_q \ {q}` inside closed subdiscs `‖w‖ ≤ ρ`. -/
  hinner : ∀ q : ↥Q, ∃ r_q : ℝ, 0 < r_q ∧ r_q ≤ r_iso q.val ∧
    ∀ h : Fin (s q), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (φ : 𝔻* → A.manifold), range φ = A_end q h →
        ∀ y ∈ A_end q h, A.immersion y ∈ Metric.ball q.val r_q \ {q.val} →
          ∃ w : 𝔻*, ‖(w : ℂ)‖ ≤ ρ ∧ φ w = y

omit [BorelSpace E] in
/-- **Branch-order normal form and full end assembly from `Lemma12EndData`**:
Produces the sigma-indexed punctured-disc end family `φ : ι → 𝔻* → A.manifold`, centers `c : ι → E`,
and branch orders `κ : ι → ℕ` satisfying all hypotheses of `theorem1_branched_shrinker_of_atlas_and_ends`
plus the exact branch-order projection normal form. -/
public theorem Lemma12EndData.exists_branched_ends
    {ν : ℝ → Measure E} {Q : Set E}
    (hQ_sub : Q ⊆ (ν (-1)).support)
    (hq_null : ∀ q ∈ Q, (ν (-1)) {q} = 0)
    (A : EmbeddedShrinkerChartAtlas E)
    (hA_range : range A.immersion = (ν (-1)).support \ Q)
    (L12 : Lemma12EndData A Q) :
    let ι := Σ q : ↥Q, Fin (L12.s q)
    ∃ (φ : ι → 𝔻* → A.manifold) (c : ι → E) (κ : ι → ℕ),
      (∀ i, 1 ≤ κ i) ∧
      (∀ i, Continuous (φ i)) ∧
      (∀ i, IsOpenEmbedding (φ i)) ∧
      (∀ i, c i ∈ Q) ∧
      (Q ⊆ range c) ∧
      (∀ i, Tendsto (A.immersion ∘ φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 (c i))) ∧
      (∀ q ∈ Q, {i : ι | c i = q}.Finite) ∧
      (∀ q ∈ Q, ∃ r_q : ℝ, 0 < r_q ∧
        ∃ ρ : ι → ℝ, (∀ i, c i = q → 0 < ρ i ∧ ρ i < 1) ∧
          ∀ y : A.manifold, A.immersion y ∈ Metric.ball q r_q \ {q} →
            ∃ i : ι, c i = q ∧ ∃ w : 𝔻*, ‖(w : ℂ)‖ ≤ ρ i ∧ φ i w = y) ∧
      (∀ i : ι, ∀ z : 𝔻*,
        L12.iso i.1 i.2 ((L12.L i.1 i.2).orthogonalProjectionOnto (A.immersion (φ i z) - c i)) =
          (L12.δ i.1 i.2 : ℂ) * (z : ℂ) ^ (κ i)) := by
  intro ι
  have hex : ∀ i : ι, ∃ (κi : ℕ) (_hκ : κi ≠ 0) (φi : 𝔻* → A.manifold)
      (hmem : ∀ z, φi z ∈ L12.A_end i.1 i.2),
      IsOpenEmbedding φi ∧
      range φi = L12.A_end i.1 i.2 ∧
      (∀ z : 𝔻*, (L12.p i.1 i.2 ⟨φi z, hmem z⟩ : ℂ) =
        L12.c₀ i.1 i.2 + (L12.δ i.1 i.2 : ℂ) * (z : ℂ) ^ κi) ∧
      Tendsto (A.immersion ∘ φi) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 i.1.val) := by
    intro ⟨q, h⟩
    let _ : ConnectedSpace ↥(L12.A_end q h) := L12.hA_conn q h
    obtain ⟨κi, hκ, φi, hmem, hemb, hrng, _, hnorm, hlim⟩ :=
      exists_branched_puncturedDisc_end A (L12.hA_open q h) (L12.hδ_pos q h)
        (L12.hloc q h) (L12.hprop q h) (L12.hsurj q h) (L12.w₀ q h)
    have hbd : ∀ z : 𝔻*, dist (A.immersion (φi z)) q.val ≤ (2 * L12.δ q h) * ‖(z : ℂ)‖ ^ κi := by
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
  refine ⟨φ, c, κ,
    fun i ↦ Nat.pos_of_ne_zero (hκ i),
    fun i ↦ (hφ_emb i).continuous,
    hφ_emb,
    fun i ↦ i.1.property,
    ?_,
    hφ_lim,
    ?_,
    ?_,
    ?_⟩
  · -- `hc_surj : Q ⊆ range c` via `nonempty_ends_of_double_isolating`
    intro q hq
    have hs_pos : 1 ≤ L12.s ⟨q, hq⟩ :=
      nonempty_ends_of_double_isolating hq (hQ_sub hq) (hq_null q hq) hA_range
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
      have hy_iso : y ∈ A.immersion ⁻¹' (Metric.ball q (L12.r_iso q) \ {q}) :=
        ⟨Metric.ball_subset_ball hrq_le hy.1, hy.2⟩
      rw [L12.hcover ⟨q, hq⟩] at hy_iso
      obtain ⟨h, hyh⟩ := mem_iUnion.mp hy_iso
      let i : ι := ⟨⟨q, hq⟩, h⟩
      obtain ⟨w, hwρ, hφw⟩ := hρ_cov h (φ i) (hφ_range i) y hyh hy
      refine ⟨i, rfl, w, ?_, hφw⟩
      have hρ_eq : ρ i = ρ_h h := by simp [ρ, i]
      rwa [hρ_eq]
  · -- Exact branch-order projection normal form
    intro i z
    have hp := hφ_norm i z
    rw [L12.hp_eq i.1 i.2 ⟨φ i z, hmem i z⟩, L12.hc₀_eq i.1 i.2] at hp
    have hsub : L12.iso i.1 i.2
        ((L12.L i.1 i.2).orthogonalProjectionOnto (A.immersion (φ i z) - c i)) =
        L12.iso i.1 i.2 ((L12.L i.1 i.2).orthogonalProjectionOnto (A.immersion (φ i z))) -
        L12.iso i.1 i.2 ((L12.L i.1 i.2).orthogonalProjectionOnto i.1.val) := by
      simp only [c, map_sub]
    rw [hsub, hp, add_sub_cancel_left]

/-- **Unconditional Lemma 12 branched-end assembly specialized to `D.atlas`**:
Directly supplies `D.range_eq` from `D : UnconditionalShrinkerAtlasData M E S W ν θ Q`. -/
public theorem unconditional_atlas_branched_ends
    {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hQ_sub : Q ⊆ (ν (-1)).support)
    (hq_null : ∀ q ∈ Q, (ν (-1)) {q} = 0)
    (L12 : Lemma12EndData D.atlas Q) :
    let ι := Σ q : ↥Q, Fin (L12.s q)
    ∃ (φ : ι → 𝔻* → D.atlas.manifold) (c : ι → E) (κ : ι → ℕ),
      (∀ i, 1 ≤ κ i) ∧
      (∀ i, Continuous (φ i)) ∧
      (∀ i, IsOpenEmbedding (φ i)) ∧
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
          (L12.δ i.1 i.2 : ℂ) * (z : ℂ) ^ (κ i)) :=
  L12.exists_branched_ends hQ_sub hq_null D.atlas D.range_eq

end Lemma12EndsOnAtlas

section ConformalIsothermalPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Every regular point of `A.manifold` admits a smooth chart solving Eq. (5)**:
Returns `i : A.ι` and `a ∈ A.V i` mapping to `y`, with `ContDiffOn ℝ ∞ (A.G i) (A.V i)` and
`chartMeanCurvatureVector (A.G i) frame a + (1 / 2 : ℝ) • chartNormalPosition (A.G i) frame 0 a = 0`. -/
public theorem atlas_regular_shrinker_chart_at
    (A : EmbeddedShrinkerChartAtlas E) (y : A.manifold) :
    ∃ (i : A.ι) (a : ↥(A.V i)),
      A.ιMap i a = y ∧
      A.immersion y = A.G i a.val ∧
      ContDiffOn ℝ ∞ (A.G i) (A.V i) ∧
      chartMeanCurvatureVector (A.G i) frame a.val +
        (1 / 2 : ℝ) • chartNormalPosition (A.G i) frame 0 a.val = 0 := by
  obtain ⟨⟨i, a⟩, hy⟩ := Quotient.exists_rep y
  have hmap : A.ιMap i a = y := hy
  have himm : A.immersion y = A.G i a.val := by
    rw [← hmap]; rfl
  have hsh := A.shrinker i a.val a.property
  refine ⟨i, a, hmap, himm, A.smooth i, ?_⟩
  simpa [chartShrinkerResidual] using hsh

/-- **Beltrami isothermal chart at `0` for any regular chart pullback**:
Direct specialization of `exists_isothermal_chart_at_zero` (`BranchedEndConstruction.lean`)
producing a normalized `C¹` isothermal chart `e : OpenPartialHomeomorph ℂ ℂ` with `e 0 = 0` whose
differential is complex linear from the pullback almost complex structure `J` to `i`. -/
public theorem exists_atlas_isothermal_chart_at_zero {α : ℝ≥0} {r : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    ∃ δ > 0, ∀ (J : ℂ → AlmostComplexStructure ℂ)
      (hJ : ∀ z ∈ Metric.closedBall (0 : ℂ) r, stdComplexSymplecticForm.Tames (J z)),
      ∀ μ ∈ supportedHolderSubmodule (Y := ℂ) α (Metric.closedBall (0 : ℂ) r),
      (∀ z (hz : z ∈ Metric.closedBall (0 : ℂ) r),
        μ z = (Beltrami.coefficientEquiv ⟨J z, hJ z hz⟩).val) →
      ‖μ‖ < δ →
      ∃ (e : OpenPartialHomeomorph ℂ ℂ),
        e 0 = 0 ∧ (0 : ℂ) ∈ e.source ∧ e.source ⊆ Metric.ball (0 : ℂ) r ∧
        ContDiffOn ℝ 1 (⇑e) (Metric.ball (0 : ℂ) (r + 1)) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) r,
          IsComplexLinear (J z).toLinearMap
            (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
            (fderiv ℝ (⇑e) z).toLinearMap) :=
  exists_isothermal_chart_at_zero hα hα1 hr

/-- **Conformal self-shrinker PDE (Eq. 5) on an atlas isothermal parametrization**:
For any local parametrization `ψ : V₀ → A.manifold` (`f := A.immersion ∘ ψ`) that is conformal
(`‖d₁ z‖ = ‖d₂ z‖ > 0`, `⟪d₁ z, d₂ z⟫_ℝ = 0`) and satisfies `lap z = ‖d₁ z‖² • H z` together
with the self-shrinker equation `H z + (1 / 2) • f_perp z = 0`, we obtain
`IsConformalParamAt (d₁ z) (d₂ z) (lap z) (f_perp z)` and the normalized mean curvature form
`(‖d₁ z‖²)⁻¹ • lap z + (1 / 2) • f_perp z = 0` everywhere on `V₀`. -/
public theorem isConformalParamAt_of_atlas_isothermal
    (A : EmbeddedShrinkerChartAtlas E)
    {V₀ : Set Plane} {ψ : Plane → A.manifold}
    {d₁ d₂ lap H f_perp : Plane → E}
    (hnorm : ∀ z ∈ V₀, ‖d₁ z‖ = ‖d₂ z‖)
    (hpos : ∀ z ∈ V₀, 0 < ‖d₁ z‖)
    (horth : ∀ z ∈ V₀, ⟪d₁ z, d₂ z⟫_ℝ = 0)
    (hlap : ∀ z ∈ V₀, lap z = (‖d₁ z‖ ^ 2 : ℝ) • H z)
    (hshrink : ∀ z ∈ V₀, H z + (1 / 2 : ℝ) • f_perp z = 0) :
    ∀ z ∈ V₀,
      IsConformalParamAt (d₁ z) (d₂ z) (lap z) (f_perp z) ∧
        (‖d₁ z‖ ^ 2)⁻¹ • lap z + (1 / 2 : ℝ) • f_perp z = 0 := by
  let _ := A; let _ := ψ
  intro z hz
  exact isConformalParamAt_of_shrinker_pde (hnorm z hz) (hpos z hz) (horth z hz)
    (hlap z hz) (hshrink z hz)

end ConformalIsothermalPDE

end LeanGeometry.Ilmanen1995

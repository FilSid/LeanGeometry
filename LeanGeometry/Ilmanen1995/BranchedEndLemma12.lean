module

public import LeanGeometry.Ilmanen1995.BranchedEndInstance
public import LeanGeometry.Ilmanen1995.BranchedEndGluing
public import LeanGeometry.Ilmanen1995.BranchedEndConstruction
public import LeanGeometry.Ilmanen1995.ConformalBranchedShrinker
public import LeanGeometry.Ilmanen1995.AnnularEndDecomposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional Lemma 12 branch-cover ends and conformal shrinker PDE bridge
(Ilmanen 1995, Theorem 1, Step 4)

This module constructs the sigma-indexed punctured-disc end family `φ : ι → 𝔻* → A.manifold`
and conformal shrinker PDE consequences on `A.manifold`:

1. `isOpenEmbedding_of_homeomorph_open`: any homeomorphism `h : ↥U ≃ₜ 𝔻*` from an open subset
   `U ⊆ Y` gives an open embedding `φ := Subtype.val ∘ h.symm : 𝔻* → Y` with `range φ = U`.
2. `puncturedDiscChart_mem_maximalAtlas_of_contMDiff`: a punctured-disc open embedding `φ` whose
   chart `PunctureFilling.puncturedDiscChart hφ_emb` is `C^∞` in both directions lies in
   `IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ Y`.
3. `exists_branched_puncturedDisc_end`: wraps `branch_cover_over_scaled_puncturedDisc` to
   produce `κ ≥ 1`, `φ : 𝔻* → A.manifold` with `IsOpenEmbedding φ`, `range φ = A_end`, exact
   branch normal form `(p (φ z) : ℂ) = c₀ + δ * z ^ κ`, and automatic puncture convergence
   `Tendsto (A.immersion ∘ φ) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 q)`.
4. `isConformalParamAt_of_shrinker_pde`: bridges the conformal Laplacian identity
   `Δ f = ‖∂₁ f‖² • H` and self-shrinker equation (5) `H + (1/2) • f⊥ = 0` to
   `IsConformalParamAt (∂₁ f) (∂₂ f) (Δ f) f⊥`.
5. `exists_branched_ends_of_lemma12`: assembles the full sigma-indexed end family
   `ι := Σ q : ↥Q, Fin (s q)` with all hypotheses required by
   `theorem1_branched_shrinker_of_atlas_and_ends`:
   `hφ_cont`, `hφ_emb`, `hc_mem`, `hc_surj` (via `nonempty_ends_of_double_isolating`),
   `hc_lim`, `hc_fin`, `hend_cover`, and the exact branch order `κ i ≥ 1` normal form.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

section SmoothPuncturedDiscChart

/-- Any homeomorphism `h : ↥U ≃ₜ 𝔻*` from an open subset `U ⊆ Y` yields an open embedding
`φ := Subtype.val ∘ h.symm : 𝔻* → Y` with `range φ = U`. -/
public theorem isOpenEmbedding_of_homeomorph_open
    {Y : Type*} [TopologicalSpace Y] {U : Set Y} (hU : IsOpen U) (h : ↥U ≃ₜ 𝔻*) :
    IsOpenEmbedding ((Subtype.val : ↥U → Y) ∘ h.symm) ∧
      range ((Subtype.val : ↥U → Y) ∘ h.symm) = U := by
  refine ⟨hU.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding, ?_⟩
  rw [range_comp, h.symm.surjective.range_eq, image_univ, Subtype.range_coe]

/-- If an open embedding `φ : 𝔻* → Y` into a smooth `ℂ`-modeled real 2-manifold has a
`C^∞` `puncturedDiscChart` in both directions, then `puncturedDiscChart hφ_emb` belongs to
the `C^∞` maximal atlas `IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ Y`. -/
public theorem puncturedDiscChart_mem_maximalAtlas_of_contMDiff
    {Y ι : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold IC ∞ Y]
    {φ : ι → 𝔻* → Y} {i : ι} (hφ_emb : IsOpenEmbedding (φ i))
    (hfwd : ContMDiffOn IC IC ∞ (PunctureFilling.puncturedDiscChart hφ_emb)
      (PunctureFilling.puncturedDiscChart hφ_emb).source)
    (hinv : ContMDiffOn IC IC ∞ (PunctureFilling.puncturedDiscChart hφ_emb).symm
      (PunctureFilling.puncturedDiscChart hφ_emb).target) :
    PunctureFilling.puncturedDiscChart hφ_emb ∈ IsManifold.maximalAtlas IC ∞ Y := by
  let c := PunctureFilling.puncturedDiscChart hφ_emb
  dsimp only [IsManifold.maximalAtlas, StructureGroupoid.maximalAtlas, mem_ofPred_eq]
  intro e he
  have h1 : ContMDiffOn IC IC ∞ (e ∘ c.symm) (c.symm ≫ₕ e).source :=
    (contMDiffOn_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ he)).comp
      (hinv.mono inter_subset_left) (fun _ hz ↦ hz.2)
  have h2 : ContMDiffOn IC IC ∞ (c ∘ e.symm) (e.symm ≫ₕ c).source :=
    hfwd.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas
        (StructureGroupoid.subset_maximalAtlas _ he)).mono inter_subset_left)
      (fun _ hz ↦ hz.2)
  have hc1 : ContDiffOn ℝ ∞ (c.symm ≫ₕ e) (c.symm ≫ₕ e).source := by
    simpa [contMDiffOn_iff_contDiffOn] using h1
  have hc2 : ContDiffOn ℝ ∞ (e.symm ≫ₕ c) (e.symm ≫ₕ c).source := by
    simpa [contMDiffOn_iff_contDiffOn] using h2
  have hmem_pair : ∀ {f g : OpenPartialHomeomorph Y ℂ},
      ContDiffOn ℝ ∞ (f.symm ≫ₕ g) (f.symm ≫ₕ g).source →
      ContDiffOn ℝ ∞ (g.symm ≫ₕ f) (g.symm ≫ₕ f).source →
      f.symm ≫ₕ g ∈ contDiffGroupoid ∞ IC := by
    intro f g hfg hgf
    refine ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid] using hfg
    · simpa [contDiffPregroupoid, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using hgf
  exact ⟨hmem_pair hc1 hc2, hmem_pair hc2 hc1⟩

/-- **Branch-cover punctured-disc end on `A.manifold`**:
Given a connected open end `A_end ⊆ A.manifold` and a proper surjective local homeomorphism
`p : ↥A_end → ball c₀ δ \ {c₀}` (`δ > 0`), produces branch order `κ ≥ 1` and an open embedding
`φ : 𝔻* → A.manifold` onto `A_end` with exact normal form `(p ⟨φ z, _⟩ : ℂ) = c₀ + δ * z ^ κ`.
If additionally `dist (A.immersion (φ z)) q ≤ C_bd * ‖(z : ℂ)‖ ^ κ`, then `A.immersion ∘ φ → q`. -/
public theorem exists_branched_puncturedDisc_end
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E)
    {A_end : Set A.manifold} (hA_open : IsOpen A_end) [ConnectedSpace ↥A_end]
    {c₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    {p : ↥A_end → Set.Elem (Metric.ball c₀ δ \ {c₀})}
    (hloc : IsLocalHomeomorph p) (hprop : IsProperMap p) (hsurj : Surjective p)
    (w₀ : Set.Elem (Metric.ball c₀ δ \ {c₀})) :
    ∃ (κ : ℕ) (_hκ : κ ≠ 0) (φ : 𝔻* → A.manifold) (hφ_mem : ∀ z, φ z ∈ A_end),
      IsOpenEmbedding φ ∧
      range φ = A_end ∧
      Nat.card (p ⁻¹' {w₀}) = κ ∧
      (∀ z : 𝔻*, (p ⟨φ z, hφ_mem z⟩ : ℂ) = c₀ + (δ : ℂ) * (z : ℂ) ^ κ) ∧
      (∀ {q : E} {C_bd : ℝ},
        (∀ z : 𝔻*, dist (A.immersion (φ z)) q ≤ C_bd * ‖(z : ℂ)‖ ^ κ) →
        Tendsto (A.immersion ∘ φ) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 q)) := by
  obtain ⟨κ, hκ, h, hcard, hnorm⟩ :=
    branch_cover_over_scaled_puncturedDisc hδ hloc hprop hsurj w₀
  let φ : 𝔻* → A.manifold := (Subtype.val : ↥A_end → A.manifold) ∘ h.symm
  have hφ_mem : ∀ z, φ z ∈ A_end := fun z ↦ (h.symm z).2
  obtain ⟨hφ_emb, hφ_range⟩ := isOpenEmbedding_of_homeomorph_open hA_open h
  refine ⟨κ, hκ, φ, hφ_mem, hφ_emb, hφ_range, hcard, fun z ↦ hnorm z, ?_⟩
  intro q C_bd hbd
  exact tendsto_center_of_power_bound hκ hbd

end SmoothPuncturedDiscChart

section ConformalShrinkerBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Conformal self-shrinker PDE bridge (Ilmanen Eq. (5))**:
For a conformal immersion (`‖d₁‖ = ‖d₂‖ > 0`, `⟪d₁, d₂⟫_ℝ = 0`) whose Laplacian equals
`‖d₁‖² • H` and whose mean curvature satisfies `H + (1 / 2) • f_perp = 0`, we obtain
`IsConformalParamAt d₁ d₂ lap f_perp` and the equivalent normalized form
`(‖d₁‖²)⁻¹ • lap + (1 / 2) • f_perp = 0`. -/
public theorem isConformalParamAt_of_shrinker_pde
    {d₁ d₂ lap H f_perp : E}
    (hnorm : ‖d₁‖ = ‖d₂‖) (hpos : 0 < ‖d₁‖) (horth : ⟪d₁, d₂⟫_ℝ = 0)
    (hlap : lap = (‖d₁‖ ^ 2 : ℝ) • H)
    (hshrink : H + (1 / 2 : ℝ) • f_perp = 0) :
    IsConformalParamAt d₁ d₂ lap f_perp ∧
      (‖d₁‖ ^ 2)⁻¹ • lap + (1 / 2 : ℝ) • f_perp = 0 := by
  have hH : H = -(1 / 2 : ℝ) • f_perp := by
    rw [eq_neg_of_add_eq_zero_left hshrink, neg_smul]
  have hlap_eq : lap = -(‖d₁‖ ^ 2 / 2 : ℝ) • f_perp := by
    rw [hlap, hH, smul_smul]
    congr 1
    ring
  exact ⟨⟨hnorm, horth, hlap_eq⟩, (conformal_mean_curvature_eq_iff hpos).mp hlap_eq⟩

end ConformalShrinkerBridge

section Lemma12EndAssembly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- **Sigma-indexed assembly of Lemma 12 branched ends on `A.manifold`**:
Given a regular `EmbeddedShrinkerChartAtlas E` with `range A.immersion = (ν (-1)).support \ Q`,
pairwise-disjoint isolating radii `r_q > 0` around each `q ∈ Q`, and on each `q ∈ Q` a finite
family of `s q` connected open approaching ends `A_end q h` covering
`A.immersion ⁻¹' (ball q r_q \ {q})` with proper surjective local homeomorphisms
`p q h : ↥(A_end q h) → ball (c₀ q h) (δ q h) \ {c₀ q h}` and power decay toward `q`,
constructs the global end family `φ : ι → 𝔻* → A.manifold`, `c : ι → E`, and branch orders
`κ : ι → ℕ` satisfying every end hypothesis of `theorem1_branched_shrinker_of_atlas_and_ends`
(including `hc_surj` via `nonempty_ends_of_double_isolating`, `hc_fin`, and `hend_cover`). -/
public theorem exists_branched_ends_of_lemma12
    {ν : ℝ → Measure E} {Q : Set E}
    (hQ_sub : Q ⊆ (ν (-1)).support)
    (hq_null : ∀ q ∈ Q, (ν (-1)) {q} = 0)
    (A : EmbeddedShrinkerChartAtlas E)
    (hA_range : range A.immersion = (ν (-1)).support \ Q)
    (r_iso : E → ℝ)
    (hr_pos : ∀ q ∈ Q, 0 < r_iso q)
    (hQ_iso2 : ∀ q ∈ Q, Metric.ball q (2 * r_iso q) ∩ Q = {q})
    (s : ↥Q → ℕ)
    (A_end : ∀ q : ↥Q, Fin (s q) → Set A.manifold)
    (hA_open : ∀ q h, IsOpen (A_end q h))
    (hA_conn : ∀ q h, ConnectedSpace ↥(A_end q h))
    (hcover : ∀ q : ↥Q, A.immersion ⁻¹' (Metric.ball q.val (r_iso q.val) \ {q.val}) =
      ⋃ h : Fin (s q), A_end q h)
    (c₀ : ∀ q : ↥Q, Fin (s q) → ℂ)
    (δ : ∀ q : ↥Q, Fin (s q) → ℝ)
    (hδ_pos : ∀ q h, 0 < δ q h)
    (p : ∀ (q : ↥Q) (h : Fin (s q)),
      ↥(A_end q h) → Set.Elem (Metric.ball (c₀ q h) (δ q h) \ {c₀ q h}))
    (hloc : ∀ q h, IsLocalHomeomorph (p q h))
    (hprop : ∀ q h, IsProperMap (p q h))
    (hsurj : ∀ q h, Surjective (p q h))
    (w₀ : ∀ (q : ↥Q) (h : Fin (s q)),
      Set.Elem (Metric.ball (c₀ q h) (δ q h) \ {c₀ q h}))
    (hbd : ∀ q h (κ : ℕ) (_hκ : κ ≠ 0) (φ : 𝔻* → A.manifold) (hmem : ∀ z, φ z ∈ A_end q h),
      (∀ z : 𝔻*, (p q h ⟨φ z, hmem z⟩ : ℂ) = c₀ q h + (δ q h : ℂ) * (z : ℂ) ^ κ) →
      ∃ C_bd : ℝ, ∀ z : 𝔻*, dist (A.immersion (φ z)) q.val ≤ C_bd * ‖(z : ℂ)‖ ^ κ)
    (hinner : ∀ q : ↥Q, ∃ r_q : ℝ, 0 < r_q ∧ r_q ≤ r_iso q.val ∧
      ∀ h : Fin (s q), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        ∀ (φ : 𝔻* → A.manifold), range φ = A_end q h →
          ∀ y ∈ A_end q h, A.immersion y ∈ Metric.ball q.val r_q \ {q.val} →
            ∃ w : 𝔻*, ‖(w : ℂ)‖ ≤ ρ ∧ φ w = y) :
    let ι := Σ q : ↥Q, Fin (s q)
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
            ∃ i : ι, c i = q ∧ ∃ w : 𝔻*, ‖(w : ℂ)‖ ≤ ρ i ∧ φ i w = y) := by
  intro ι
  have hex : ∀ i : ι, ∃ (κi : ℕ) (_hκ : κi ≠ 0) (φi : 𝔻* → A.manifold)
      (hmem : ∀ z, φi z ∈ A_end i.1 i.2),
      IsOpenEmbedding φi ∧
      range φi = A_end i.1 i.2 ∧
      (∀ z : 𝔻*, (p i.1 i.2 ⟨φi z, hmem z⟩ : ℂ) =
        c₀ i.1 i.2 + (δ i.1 i.2 : ℂ) * (z : ℂ) ^ κi) ∧
      Tendsto (A.immersion ∘ φi) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 i.1.val) := by
    intro ⟨q, h⟩
    let _ : ConnectedSpace ↥(A_end q h) := hA_conn q h
    obtain ⟨κi, hκ, φi, hmem, hemb, hrng, _, hnorm, hlim⟩ :=
      exists_branched_puncturedDisc_end A (hA_open q h) (hδ_pos q h)
        (hloc q h) (hprop q h) (hsurj q h) (w₀ q h)
    obtain ⟨C_bd, hC_bd⟩ := hbd q h κi hκ φi hmem hnorm
    exact ⟨κi, hκ, φi, hmem, hemb, hrng, hnorm, hlim hC_bd⟩
  choose κ hκ φ _ hφ_emb hφ_range _ hφ_lim using hex
  let c : ι → E := fun i ↦ i.1.val
  refine ⟨φ, c, κ,
    fun i ↦ Nat.pos_of_ne_zero (hκ i),
    fun i ↦ (hφ_emb i).continuous,
    hφ_emb,
    fun i ↦ i.1.property,
    ?_,
    hφ_lim,
    ?_,
    ?_⟩
  · -- `hc_surj : Q ⊆ range c` via `nonempty_ends_of_double_isolating`
    intro q hq
    have hs_pos : 1 ≤ s ⟨q, hq⟩ :=
      nonempty_ends_of_double_isolating hq (hQ_sub hq) (hq_null q hq) hA_range
        (hQ_iso2 q hq) (hr_pos q hq) (hcover ⟨q, hq⟩)
    exact ⟨⟨⟨q, hq⟩, ⟨0, hs_pos⟩⟩, rfl⟩
  · -- `hc_fin : ∀ q ∈ Q, {i : ι | c i = q}.Finite`
    intro q hq
    have hfin : Finite (Fin (s ⟨q, hq⟩)) := inferInstance
    let f : Fin (s ⟨q, hq⟩) → ι := fun h ↦ ⟨⟨q, hq⟩, h⟩
    have hsub : {i : ι | c i = q} ⊆ range f := by
      rintro ⟨⟨q', hq'⟩, h⟩ heq
      have hqq : q' = q := heq
      subst hqq
      exact ⟨h, rfl⟩
    exact (finite_range f).subset hsub
  · -- `hend_cover`
    intro q hq
    obtain ⟨r_q, hrq_pos, hrq_le, hρ_all⟩ := hinner ⟨q, hq⟩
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
      have hy_iso : y ∈ A.immersion ⁻¹' (Metric.ball q (r_iso q) \ {q}) :=
        ⟨Metric.ball_subset_ball hrq_le hy.1, hy.2⟩
      rw [hcover ⟨q, hq⟩] at hy_iso
      obtain ⟨h, hyh⟩ := mem_iUnion.mp hy_iso
      let i : ι := ⟨⟨q, hq⟩, h⟩
      obtain ⟨w, hwρ, hφw⟩ := hρ_cov h (φ i) (hφ_range i) y hyh hy
      refine ⟨i, rfl, w, ?_, hφw⟩
      have hρ_eq : ρ i = ρ_h h := by
        simp [ρ, i]
      rwa [hρ_eq]

end Lemma12EndAssembly

end LeanGeometry.Ilmanen1995

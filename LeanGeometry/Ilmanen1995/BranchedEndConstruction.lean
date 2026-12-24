module

public import LeanGeometry.Ilmanen1995.AnnularEndDecomposition
public import LeanGeometry.Ilmanen1995.ConformalBranchedShrinker
public import TauCeti.Analysis.Complex.Beltrami.Chart
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Branched end isolation, real↔complex chart transport, and conformal charts
(Ilmanen 1995, Theorem 1, Step 4)

This module provides the unconditional building blocks for Step 4:

1. `exists_isolating_radius_at`: for every point `q ∈ Q` of a closed discrete set `Q` and
   every `ε₄ > 0`, constructs an isolating radius `r_q > 0` satisfying:
   - `Metric.ball q (2 * r_q) ∩ Q = {q}`,
   - `(‖q‖ + 2 * r_q) * (2 * r_q) < 1`,
   - `Λ (Metric.ball q (2 * r_q) \ {q}) < ENNReal.ofReal (ε₄ ^ 2)`.
2. `nonempty_ends_of_mem_support`: if `q ∈ Q ⊆ (ν (-1)).support`, `(ν (-1)) {q} = 0`, and
   `range θ_Y = (ν (-1)).support \ Q`, then any Lemma 12 annular end decomposition around `q`
   has at least one approaching end (`1 ≤ s`).
3. `chartedSpaceComplexOfPlane`, `isManifoldComplexOfPlane`,
   `chartedSpacePlaneOfComplex`, `isManifoldPlaneOfComplex`: exact `C^∞` transport of
   `ChartedSpace` and `IsManifold 𝓘(ℝ, _) ∞` between `ℝ × ℝ` and `ℂ` via
   `Complex.equivRealProdCLM`, giving a genuine `ChartedSpace (ℝ × ℝ)` and
   `IsManifold 𝓘(ℝ, ℝ × ℝ) ∞` structure on `TauCeti.PunctureFilling φ`.
4. `exists_isothermal_chart_at_zero`: direct specialization of
   `TauCeti.Beltrami.exists_isComplexLinear_chart` to a centered disc `closedBall (0 : ℂ) r`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

section EndIsolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Isolating radius at a point `q ∈ Q`**:
Given a discrete set `Q ⊆ E`, a locally finite Borel measure `Λ` on `E`, and `ε₄ > 0`,
every `q ∈ Q` admits `r_q > 0` such that `ball q (2 * r_q) ∩ Q = {q}`,
`(‖q‖ + 2 * r_q) * (2 * r_q) < 1`, and `Λ (ball q (2 * r_q) \ {q}) < ENNReal.ofReal (ε₄ ^ 2)`. -/
public theorem exists_isolating_radius_at
    {Q : Set E} (hQ_disc : IsDiscrete Q)
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ]
    {q : E} (hq : q ∈ Q) {ε₄ : ℝ} (hε₄ : 0 < ε₄) :
    ∃ r_q : ℝ, 0 < r_q ∧
      Metric.ball q (2 * r_q) ∩ Q = {q} ∧
      (‖q‖ + 2 * r_q) * (2 * r_q) < 1 ∧
      Λ (Metric.ball q (2 * r_q) \ {q}) < ENNReal.ofReal (ε₄ ^ 2) := by
  -- 1. Isolation of `q` in `Q` from `IsDiscrete Q`
  have hnhds : {q} ∈ 𝓝[Q] q := by
    rw [isDiscrete_iff_nhdsWithin] at hQ_disc
    have hq_eq : 𝓝[Q] q = pure q := hQ_disc q hq
    rw [hq_eq]
    exact mem_pure.mpr rfl
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hnhds
  -- 2. Small `Λ`-measure on punctured ball
  have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε₄ ^ 2) :=
    ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε₄)
  have hΛ_ev : ∀ᶠ r : ℝ in 𝓝[>] 0, Λ (Metric.ball q r \ {q}) < ENNReal.ofReal (ε₄ ^ 2) :=
    (tendsto_measure_puncturedBall_zero Λ q).eventually (gt_mem_nhds hε_pos)
  -- 3. Small barrier radius `(‖q‖ + r) * r < 1`
  let r₂ : ℝ := 1 / (‖q‖ + 2)
  have hr₂_pos : 0 < r₂ := by positivity
  have hr₂_lt : ∀ r : ℝ, 0 < r → r ≤ r₂ → (‖q‖ + r) * r < 1 := by
    intro r hr hle
    have hr_le1 : r ≤ 1 := hle.trans (by
      rw [div_le_one (by positivity)]; linarith [norm_nonneg q])
    calc (‖q‖ + r) * r ≤ (‖q‖ + 1) * r₂ :=
          mul_le_mul (by linarith) hle hr.le (by linarith [norm_nonneg q])
      _ = (‖q‖ + 1) / (‖q‖ + 2) := by dsimp [r₂]; ring
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith
  -- Choose `ρ = 2 * r_q` satisfying all three conditions simultaneously
  have hbound : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ ∈ Ioo 0 (min r₁ r₂) :=
    Ioo_mem_nhdsGT (lt_min hr₁_pos hr₂_pos)
  obtain ⟨ρ, hρ_Λ, hρ_pos, hρ_lt⟩ := (hΛ_ev.and hbound).exists
  refine ⟨ρ / 2, by linarith, ?_, ?_, ?_⟩
  · have h2 : 2 * (ρ / 2) = ρ := by ring
    rw [h2]
    ext x
    constructor
    · rintro ⟨hxB, hxQ⟩
      have : x ∈ Metric.ball q r₁ ∩ Q :=
        ⟨Metric.ball_subset_ball (hρ_lt.le.trans (min_le_left _ _)) hxB, hxQ⟩
      exact hr₁_sub this
    · rintro rfl
      exact ⟨Metric.mem_ball_self hρ_pos, hq⟩
  · have h2 : 2 * (ρ / 2) = ρ := by ring
    rw [h2]
    exact hr₂_lt ρ hρ_pos (hρ_lt.le.trans (min_le_right _ _))
  · have h2 : 2 * (ρ / 2) = ρ := by ring
    rwa [h2]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **At least one approaching end at every point `q ∈ Q`**:
If `q ∈ Q ⊆ (ν (-1)).support`, `(ν (-1)) {q} = 0`, `range θ_Y = (ν (-1)).support \ Q`,
and `HasAnnularEndDecomposition θ_Y q r₀ β C_err` holds with `s` ends, then `1 ≤ s`. -/
public theorem nonempty_ends_of_mem_support [HereditarilyLindelofSpace E]
    {Y : Type*} [TopologicalSpace Y] {ν : Measure E} {θ_Y : Y → E} {Q : Set E}
    {q : E} {r₀ : ℝ}
    (hq_mem : q ∈ Q) (hq_supp : q ∈ ν.support) (hq_null : ν {q} = 0)
    (hrange : range θ_Y = ν.support \ Q)
    (hQ_iso : Metric.ball q r₀ ∩ Q = {q})
    {s : ℕ} {A_set : Fin s → Set Y}
    (hr₀_pos : 0 < r₀)
    (hcover : θ_Y ⁻¹' (Metric.ball q r₀ \ {q}) = ⋃ h : Fin s, A_set h) :
    1 ≤ s := by
  have hpos : 0 < ν (Metric.ball q r₀) := by
    rw [Measure.mem_support_iff] at hq_supp
    have hmem : Metric.ball q r₀ ∈ 𝓝 q := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos)
    have hfreq := hq_supp.and_eventually (Filter.eventually_smallSets.mpr ⟨_, hmem, fun _ h ↦ h⟩)
    obtain ⟨u, hu_pos, hu_sub⟩ := hfreq.exists
    exact hu_pos.trans_le (measure_mono hu_sub)
  have hpunc_pos : 0 < ν (Metric.ball q r₀ \ {q}) := by
    have hunion : Metric.ball q r₀ = (Metric.ball q r₀ \ {q}) ∪ {q} := by
      ext x
      by_cases hx : x = q
      · subst hx; simp [Metric.mem_ball_self hr₀_pos]
      · simp [hx]
    have hle : ν (Metric.ball q r₀) ≤ ν (Metric.ball q r₀ \ {q}) + ν {q} := by
      calc ν (Metric.ball q r₀) = ν ((Metric.ball q r₀ \ {q}) ∪ {q}) := by rw [← hunion]
        _ ≤ ν (Metric.ball q r₀ \ {q}) + ν {q} := measure_union_le _ _
    rw [hq_null, add_zero] at hle
    exact hpos.trans_le hle
  have hsupp_ne : (ν.support ∩ (Metric.ball q r₀ \ {q})).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : Metric.ball q r₀ \ {q} ⊆ ν.supportᶜ := fun x hx hxS ↦ by
      have : x ∈ ν.support ∩ (Metric.ball q r₀ \ {q}) := ⟨hxS, hx⟩
      rw [hemp] at this; exact this.elim
    have hzero : ν (Metric.ball q r₀ \ {q}) = 0 :=
      measure_mono_null hsub (Measure.measure_compl_support (μ := ν))
    exact hpunc_pos.ne' hzero
  obtain ⟨z, hzS, hzB, hzne⟩ := hsupp_ne
  have hz_notQ : z ∉ Q := fun hzQ ↦ by
    have : z ∈ Metric.ball q r₀ ∩ Q := ⟨hzB, hzQ⟩
    rw [hQ_iso] at this; exact hzne this
  have hz_range : z ∈ range θ_Y := hrange.symm ▸ ⟨hzS, hz_notQ⟩
  obtain ⟨y, hy⟩ := hz_range
  have hy_pre : y ∈ θ_Y ⁻¹' (Metric.ball q r₀ \ {q}) := by rw [mem_preimage, hy]; exact ⟨hzB, hzne⟩
  rw [hcover] at hy_pre
  obtain ⟨h, _⟩ := mem_iUnion.mp hy_pre
  exact h.pos

end EndIsolation

section ChartTransport

/-- The smooth real-linear homeomorphism `ℂ ≃ₜ ℝ × ℝ` induced by `Complex.equivRealProdCLM`. -/
@[expose] public noncomputable def complexToPlaneCLE : ℂ ≃L[ℝ] Plane :=
  Complex.equivRealProdCLM

/-- Transport a `ChartedSpace (ℝ × ℝ) Y` to a `ChartedSpace ℂ Y` via `Complex.equivRealProdCLM`. -/
@[expose, instance_reducible]
public noncomputable def chartedSpaceComplexOfPlane (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace Plane Y] : ChartedSpace ℂ Y where
  atlas := (fun e : OpenPartialHomeomorph Y Plane ↦
    e.trans complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph) '' atlas Plane Y
  chartAt y := (chartAt Plane y).trans complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source y := by
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
    exact mem_chart_source Plane y
  chart_mem_atlas y := ⟨chartAt Plane y, chart_mem_atlas Plane y, rfl⟩

/-- Transport `IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ Y` to `IsManifold 𝓘(ℝ, ℂ) ∞ Y` via
`Complex.equivRealProdCLM`. -/
public theorem isManifoldComplexOfPlane (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace Plane Y] [IsManifold IP ∞ Y] :
    @IsManifold ℝ _ ℂ _ _ ℂ _ IC ∞ Y _ (chartedSpaceComplexOfPlane Y) := by
  let _ : ChartedSpace ℂ Y := chartedSpaceComplexOfPlane Y
  refine @isManifold_of_contDiffOn ℝ _ ℂ _ _ ℂ _ IC ∞ Y _ _ ?_
  intro e e' he he'
  obtain ⟨f, hf, rfl⟩ := he
  obtain ⟨f', hf', rfl⟩ := he'
  have hmem : f.symm ≫ₕ f' ∈ contDiffGroupoid ∞ IP :=
    StructureGroupoid.compatible (contDiffGroupoid ∞ IP) hf hf'
  have htrans : ContDiffOn ℝ ∞ (f.symm ≫ₕ f') (f.symm ≫ₕ f').source := by
    simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] using hmem.1
  have heq_src :
      ((f.trans complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
        (f'.trans complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph)).source =
      complexToPlaneCLE ⁻¹' (f.symm ≫ₕ f').source := by
    ext z
    simp [Homeomorph.toOpenPartialHomeomorph_apply, complexToPlaneCLE]
  have heq_fun :
      ⇑((f.trans complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
        (f'.trans complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph)) =
      complexToPlaneCLE.symm ∘ (f.symm ≫ₕ f') ∘ complexToPlaneCLE := by
    ext z
    simp [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.symm_symm,
      Homeomorph.toOpenPartialHomeomorph_apply, complexToPlaneCLE]
  change ContDiffOn ℝ ∞ _ _
  rw [heq_src, heq_fun]
  exact complexToPlaneCLE.symm.contDiff.comp_contDiffOn
    (htrans.comp complexToPlaneCLE.contDiff.contDiffOn fun _ hz ↦ hz.1)

/-- Transport a `ChartedSpace ℂ X` to a `ChartedSpace (ℝ × ℝ) X` via `Complex.equivRealProdCLM`. -/
@[expose, instance_reducible]
public noncomputable def chartedSpacePlaneOfComplex (X : Type*) [TopologicalSpace X]
    [ChartedSpace ℂ X] : ChartedSpace Plane X where
  atlas := (fun e : OpenPartialHomeomorph X ℂ ↦
    e.trans complexToPlaneCLE.toHomeomorph.toOpenPartialHomeomorph) '' atlas ℂ X
  chartAt x := (chartAt ℂ x).trans complexToPlaneCLE.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
    exact mem_chart_source ℂ x
  chart_mem_atlas x := ⟨chartAt ℂ x, chart_mem_atlas ℂ x, rfl⟩

/-- Transport `IsManifold 𝓘(ℝ, ℂ) ∞ X` to `IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ X` via
`Complex.equivRealProdCLM`. -/
public theorem isManifoldPlaneOfComplex (X : Type*) [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold IC ∞ X] :
    @IsManifold ℝ _ Plane _ _ Plane _ IP ∞ X _ (chartedSpacePlaneOfComplex X) := by
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  refine @isManifold_of_contDiffOn ℝ _ Plane _ _ Plane _ IP ∞ X _ _ ?_
  intro e e' he he'
  obtain ⟨f, hf, rfl⟩ := he
  obtain ⟨f', hf', rfl⟩ := he'
  have hmem : f.symm ≫ₕ f' ∈ contDiffGroupoid ∞ IC :=
    StructureGroupoid.compatible (contDiffGroupoid ∞ IC) hf hf'
  have htrans : ContDiffOn ℝ ∞ (f.symm ≫ₕ f') (f.symm ≫ₕ f').source := by
    simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] using hmem.1
  have heq_src :
      ((f.trans complexToPlaneCLE.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
        (f'.trans complexToPlaneCLE.toHomeomorph.toOpenPartialHomeomorph)).source =
      complexToPlaneCLE.symm ⁻¹' (f.symm ≫ₕ f').source := by
    ext p
    simp [complexToPlaneCLE]
  have heq_fun :
      ⇑((f.trans complexToPlaneCLE.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
        (f'.trans complexToPlaneCLE.toHomeomorph.toOpenPartialHomeomorph)) =
      complexToPlaneCLE ∘ (f.symm ≫ₕ f') ∘ complexToPlaneCLE.symm := by
    ext p <;> simp [OpenPartialHomeomorph.trans_apply, complexToPlaneCLE]
  change ContDiffOn ℝ ∞ _ _
  rw [heq_src, heq_fun]
  exact complexToPlaneCLE.contDiff.comp_contDiffOn
    (htrans.comp complexToPlaneCLE.symm.contDiff.contDiffOn fun _ hp ↦ hp.1)

/-- **Smooth `ℝ × ℝ` manifold structure on a puncture filling**:
If `Y` is a smooth 2-manifold over `ℂ` and `φ : ι → 𝔻* → Y` are smooth open embeddings
compatible with the `C^∞` atlas, then `TauCeti.PunctureFilling φ` inherits a smooth
`ChartedSpace (ℝ × ℝ)` and `IsManifold 𝓘(ℝ, ℝ × ℝ) ∞` structure. -/
public theorem isManifold_punctureFilling_plane
    {Y ι : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold IC ∞ Y]
    {φ : ι → 𝔻* → Y} (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
      IsManifold.maximalAtlas IC ∞ Y) :
    let _ : ChartedSpace ℂ (PunctureFilling φ) := PunctureFilling.chartedSpace hφ_emb
    @IsManifold ℝ _ Plane _ _ Plane _ IP ∞ (PunctureFilling φ) _
      (chartedSpacePlaneOfComplex (PunctureFilling φ)) := by
  let _ : ChartedSpace ℂ (PunctureFilling φ) := PunctureFilling.chartedSpace hφ_emb
  let _ : IsManifold IC ∞ (PunctureFilling φ) := PunctureFilling.isManifold hφ_emb hφ_atlas
  exact isManifoldPlaneOfComplex (PunctureFilling φ)

end ChartTransport

section ConformalBeltrami

/-- **Centered isothermal coordinate chart via Beltrami**:
Direct wrapper around `TauCeti.Beltrami.exists_isComplexLinear_chart` at `c = 0`, producing
a normalized `C¹` isothermal chart `e : OpenPartialHomeomorph ℂ ℂ` sending `0 ↦ 0` whose
differential is complex linear from the pullback almost complex structure `J` to `i`. -/
public theorem exists_isothermal_chart_at_zero {α : ℝ≥0} {r : ℝ}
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
            (fderiv ℝ (⇑e) z).toLinearMap) := by
  obtain ⟨δ, hδ, _, hC⟩ := Beltrami.exists_isComplexLinear_chart hα hα1 (0 : ℂ) hr
  refine ⟨δ, hδ, fun J hJ μ hμ hμ_eq hμ_lt ↦ ?_⟩
  obtain ⟨h, _, _, _, _, _, _, _, _, hcont, hzero, _, hclin, e, he_eq, h0_src, hsrc_sub⟩ :=
    hC J hJ μ hμ hμ_eq hμ_lt
  refine ⟨e, ?_, h0_src, hsrc_sub, he_eq ▸ hcont, he_eq ▸ hclin⟩
  rw [he_eq]; exact hzero

end ConformalBeltrami

end LeanGeometry.Ilmanen1995

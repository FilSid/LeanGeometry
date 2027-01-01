module

public import LeanGeometry.Ilmanen1995.BallHypersurfaceSeparation
public import LeanGeometry.Ilmanen1995.EmbeddedHypersurfaceSeparation
public import LeanGeometry.Ilmanen1995.EmbeddedSheetContact
public import LeanGeometry.Ilmanen1995.ProjectionDiskGraphs
public import LeanGeometry.Ilmanen1995.QuantitativeComponentGraphs
public import LeanGeometry.Ilmanen1995.UnitComponentSmoothGraphs
public import LeanGeometry.Ilmanen1995.ShrinkerChartClassical
import Mathlib.Tactic.Linarith

/-! # Regular locus single-sheet smoothness for embedded blow-up limits

For Ilmanen (1995), Theorem 2 (Step 1): at any point `p ∈ (ν (-1)).support \ Q`
outside the curvature concentration set, a Gaussian blow-up of embedded mean
curvature flow slices in 3D decomposes locally into `m` unit-density smooth
self-shrinker component limits `V j` (`UnitComponentSmoothGraphs`).

This module exposes the shared public predicates required by downstream
regularity theorems:
* `IsSmoothEmbeddedShrinkerAt W p`: `spt ‖W‖` is locally a smooth (`C^∞`)
  embedded 2-dimensional self-shrinker at `p` with unit-density local
  varifold witness `V_p`.
* `IsMultiplicitySmoothEmbeddedShrinkerAt W θ p`: quantitative multiplicity
  refinement giving `0 < m`, `W.restrict (Prod.fst ⁻¹' U₀) = m • V_p.restrict (Prod.fst ⁻¹' U₀)`,
  and `θ z = m` on `spt ‖W‖ ∩ U₀`.

It also proves:
* `injective_position_of_flow_injective`: derives `∀ j, Injective (S j).position`
  from time-slice injectivity of the underlying flow `F`.
* `HasLocalUnitComponents.multiplicity_smooth_of_pairwise_support_eq`: collapses
  all `m` unit-density smooth shrinker components `V j` onto `V 0` on a shared
  open neighborhood `U₀` of `p` whenever their supports coincide locally. -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section PublicPredicates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Predicate asserting that the support `N = spt ‖W‖` is locally a smooth
(`C^∞`) embedded 2-dimensional self-shrinker at `p` (with unit-density local
varifold witness `V_p`). -/
@[expose] public def IsSmoothEmbeddedShrinkerAt
    (W : Measure (SurfaceVarifoldPoint E)) (p : E) : Prop :=
  ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
    IsOpen U₀ ∧ p ∈ U₀ ∧
    (surfaceVarifoldMass W).support ∩ U₀ = (surfaceVarifoldMass V_p).support ∩ U₀ ∧
    HasUnitSmoothShrinkerGraphAt V_p U₀ p

/-- Quantitative multiplicity refinement of `IsSmoothEmbeddedShrinkerAt`: near
`p`, the limit varifold `W` is an integer multiple `m • V_p` of a single
unit-density smooth embedded self-shrinker `V_p` and the density `θ` equals `m`
everywhere on `spt ‖W‖ ∩ U₀`. -/
@[expose] public def IsMultiplicitySmoothEmbeddedShrinkerAt
    (W : Measure (SurfaceVarifoldPoint E)) (θ : E → ℝ) (p : E) : Prop :=
  ∃ (m : ℕ) (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
    0 < m ∧ IsOpen U₀ ∧ p ∈ U₀ ∧
    (surfaceVarifoldMass W).support ∩ U₀ = (surfaceVarifoldMass V_p).support ∩ U₀ ∧
    W.restrict (Prod.fst ⁻¹' U₀) = (m : ℝ≥0∞) • V_p.restrict (Prod.fst ⁻¹' U₀) ∧
    (∀ z ∈ (surfaceVarifoldMass W).support ∩ U₀, θ z = (m : ℝ)) ∧
    HasUnitSmoothShrinkerGraphAt V_p U₀ p

omit [BorelSpace E] in
/-- Forget the integer multiplicity data from
`IsMultiplicitySmoothEmbeddedShrinkerAt`. -/
public theorem IsMultiplicitySmoothEmbeddedShrinkerAt.isSmoothEmbeddedShrinkerAt
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {p : E}
    (h : IsMultiplicitySmoothEmbeddedShrinkerAt W θ p) :
    IsSmoothEmbeddedShrinkerAt W p := by
  obtain ⟨_, U₀, V_p, _, hUo, hpU, hsup, _, _, hgr⟩ := h
  exact ⟨U₀, V_p, hUo, hpU, hsup, hgr⟩

omit [BorelSpace E] in
/-- Convenience lemma deriving per-slice position injectivity
`∀ j, Injective (S j).position` from injectivity of each time slice of the
original mean curvature flow `F` on `Ico 0 T`. -/
public theorem injective_position_of_flow_injective
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    {F : ℝ × M → E} {σ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν Λ : Measure E} {C : ℝ} {B : ℝ → ℝ}
    (hsel : HasGaussianBlowupSelection F σ y T k t S W ν Λ C B)
    (hF : ∀ s ∈ Ico 0 T, Injective (fun x ↦ F (s, x))) :
    ∀ j, Injective (S j).position := by
  intro j x₁ x₂ hx
  obtain ⟨hk, _, _, hphys, _, _, _, _, _⟩ := hsel.1
  obtain ⟨_, ht_mem, hpos, _⟩ := hphys j
  have hk_pos : 0 < k j := hk j
  have hscaled : (k j)⁻¹ • (F (T + (k j) ^ 2 * t j, x₁) - y) =
      (k j)⁻¹ • (F (T + (k j) ^ 2 * t j, x₂) - y) := by
    simpa [hpos, parabolicMaterialPosition] using hx
  have hsub : F (T + (k j) ^ 2 * t j, x₁) - y = F (T + (k j) ^ 2 * t j, x₂) - y :=
    smul_right_injective E (inv_ne_zero hk_pos.ne') hscaled
  exact hF (T + (k j) ^ 2 * t j) (Ioo_subset_Ico_self ht_mem) (sub_left_injective hsub)

end PublicPredicates

section LocalCollapse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- If `W` decomposes locally on `ball p s` into `m > 0` unit-density smooth
self-shrinker components `V j` whose supports all coincide with
`(surfaceVarifoldMass (V 0)).support` on a smaller open neighborhood
`U₀ ⊆ ball p s` of `p`, then `W` is a multiplicity-`m` smooth embedded
self-shrinker at `p` (with witness `V 0`). -/
public theorem HasLocalUnitComponents.multiplicity_smooth_of_pairwise_support_eq
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {p : E} {s : ℝ} {m : ℕ}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hm : 0 < m)
    (hL : HasLocalUnitComponents W θ p s V)
    (hcount : ∀ z ∈ Metric.ball p s, θ z =
      (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ))
    (hU₀o : ∀ j, ∃ U₀ : Set E, IsOpen U₀ ∧ p ∈ U₀ ∧ U₀ ⊆ Metric.ball p s ∧
      (surfaceVarifoldMass (V j)).support ∩ U₀ =
        (surfaceVarifoldMass (V ⟨0, hm⟩)).support ∩ U₀)
    (hmark_eq : ∀ {U₀ : Set E}, IsOpen U₀ → p ∈ U₀ → U₀ ⊆ Metric.ball p s →
      (∀ j, (surfaceVarifoldMass (V j)).support ∩ U₀ =
        (surfaceVarifoldMass (V ⟨0, hm⟩)).support ∩ U₀) →
      ∀ j, (V j).restrict (Prod.fst ⁻¹' U₀) = (V ⟨0, hm⟩).restrict (Prod.fst ⁻¹' U₀))
    (hgr₀ : ∀ {U₀ : Set E}, IsOpen U₀ → p ∈ U₀ → U₀ ⊆ Metric.ball p s →
      HasUnitSmoothShrinkerGraphAt (V ⟨0, hm⟩) U₀ p) :
    IsMultiplicitySmoothEmbeddedShrinkerAt W θ p ∧ IsSmoothEmbeddedShrinkerAt W p := by
  let j₀ : Fin m := ⟨0, hm⟩
  choose U hUo hpU hUsub hUsup using hU₀o
  let U₀ : Set E := ⋂ j : Fin m, U j
  have hU₀_open : IsOpen U₀ := isOpen_iInter_of_finite hUo
  have hpU₀ : p ∈ U₀ := mem_iInter.mpr hpU
  have hU₀_sub : U₀ ⊆ Metric.ball p s := (iInter_subset U j₀).trans (hUsub j₀)
  have hsup_j : ∀ j, (surfaceVarifoldMass (V j)).support ∩ U₀ =
      (surfaceVarifoldMass (V j₀)).support ∩ U₀ := by
    intro j
    ext z
    constructor
    · rintro ⟨hz, hzU₀⟩
      have hzU : z ∈ U j := mem_iInter.mp hzU₀ j
      exact ⟨((Set.ext_iff.mp (hUsup j) z).mp ⟨hz, hzU⟩).1, hzU₀⟩
    · rintro ⟨hz, hzU₀⟩
      have hzU : z ∈ U j := mem_iInter.mp hzU₀ j
      exact ⟨((Set.ext_iff.mp (hUsup j) z).mpr ⟨hz, hzU⟩).1, hzU₀⟩
  have hsup_W : (surfaceVarifoldMass W).support ∩ U₀ =
      (surfaceVarifoldMass (V j₀)).support ∩ U₀ := by
    have hball : (surfaceVarifoldMass W).support ∩ Metric.ball p s =
        ⋃ j, (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s := hL.support_inter_ball
    ext z
    constructor
    · rintro ⟨hzW, hzU₀⟩
      have hzb : z ∈ Metric.ball p s := hU₀_sub hzU₀
      have hzU : z ∈ ⋃ j, (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s := by
        rw [← hball]; exact ⟨hzW, hzb⟩
      obtain ⟨j, hzj, _⟩ := mem_iUnion.mp hzU
      have hmem : z ∈ (surfaceVarifoldMass (V j)).support ∩ U₀ := ⟨hzj, hzU₀⟩
      rwa [hsup_j j] at hmem
    · rintro ⟨hz0, hzU₀⟩
      have hzb : z ∈ Metric.ball p s := hU₀_sub hzU₀
      have hzU : z ∈ ⋃ j, (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s :=
        mem_iUnion.mpr ⟨j₀, hz0, hzb⟩
      rw [← hball] at hzU
      exact ⟨hzU.1, hzU₀⟩
  have hW_restr : W.restrict (Prod.fst ⁻¹' U₀) =
      (m : ℝ≥0∞) • (V j₀).restrict (Prod.fst ⁻¹' U₀) := by
    ext A hA
    have hpre : MeasurableSet (Prod.fst ⁻¹' U₀ : Set (SurfaceVarifoldPoint E)) :=
      hU₀_open.measurableSet.preimage measurable_fst
    have hsub : A ∩ Prod.fst ⁻¹' U₀ ⊆ Prod.fst ⁻¹' Metric.ball p s :=
      inter_subset_right.trans (preimage_mono hU₀_sub)
    obtain ⟨_, R, _, hsum, hR0⟩ := hL.2.1
    rw [Measure.restrict_apply hA, ← hsum, add_apply, measure_mono_null hsub hR0,
      add_zero, sum_apply]
    have hcongr : ∀ j : Fin m, (V j) (A ∩ Prod.fst ⁻¹' U₀) = (V j₀) (A ∩ Prod.fst ⁻¹' U₀) := by
      intro j
      have h := congrArg (fun ν : Measure (SurfaceVarifoldPoint E) ↦ ν A)
        (hmark_eq hU₀_open hpU₀ hU₀_sub hsup_j j)
      simpa [Measure.restrict_apply hA] using h
    rw [Finset.sum_congr rfl fun j _ ↦ hcongr j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  have hθ_eq : ∀ z ∈ (surfaceVarifoldMass W).support ∩ U₀, θ z = (m : ℝ) := by
    intro z hz
    have hzb : z ∈ Metric.ball p s := hU₀_sub hz.2
    have hz0 : z ∈ (surfaceVarifoldMass (V j₀)).support := by
      rw [hsup_W] at hz; exact hz.1
    rw [hcount z hzb]
    have hall : ∀ j : Fin m, z ∈ (surfaceVarifoldMass (V j)).support := fun j ↦ by
      have : z ∈ (surfaceVarifoldMass (V j₀)).support ∩ U₀ := ⟨hz0, hz.2⟩
      rw [← hsup_j j] at this; exact this.1
    have hcard : Nat.card {j : Fin m // z ∈ (surfaceVarifoldMass (V j)).support} = m := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
      simp
    exact_mod_cast hcard
  have hmult : IsMultiplicitySmoothEmbeddedShrinkerAt W θ p :=
    ⟨m, U₀, V j₀, hm, hU₀_open, hpU₀, hsup_W, hW_restr, hθ_eq, hgr₀ hU₀_open hpU₀ hU₀_sub⟩
  exact ⟨hmult, hmult.isSmoothEmbeddedShrinkerAt⟩

end LocalCollapse

section RegularLocusClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Shrink the ambient open window of `HasUnitSmoothShrinkerGraphAt` to any
smaller open neighborhood `U₁ ⊆ U₀` of `x`. -/
public theorem HasUnitSmoothShrinkerGraphAt.shrink
    {Z : Measure (SurfaceVarifoldPoint E)} {U₀ U₁ : Set E} {x : E}
    (hx : HasUnitSmoothShrinkerGraphAt Z U₀ x)
    (hU₁o : IsOpen U₁) (hxU₁ : x ∈ U₁) (hU₁sub : U₁ ⊆ U₀) :
    HasUnitSmoothShrinkerGraphAt Z U₁ x := by
  obtain ⟨U, p, V, G, K, hc, hx', hUsub, hK, hLip, hweak, hsm, hres, htan, hMass, hMark⟩ := hx
  let U' : Set E := U ∩ U₁
  let V' : Set Plane := V ∩ G ⁻¹' U₁
  have hU'o : IsOpen U' := hc.1.inter hU₁o
  have hV'o : IsOpen V' :=
    hc.2.2.2.2.continuousOn.isOpen_inter_preimage hc.2.1 hU₁o
  have hV'sub : V' ⊆ V := inter_subset_left
  have _ : U₁ ⊆ U₀ := hU₁sub
  have _ : U ⊆ U₀ := hUsub
  have himg' : G '' V' = (surfaceVarifoldMass Z).support ∩ U' := by
    ext z
    constructor
    · rintro ⟨a, ⟨haV, haU₁⟩, rfl⟩
      have hG := hc.2.2.1
      have hmem : G a ∈ (surfaceVarifoldMass Z).support ∩ U := hG ▸ mem_image_of_mem G haV
      exact ⟨hmem.1, hmem.2, haU₁⟩
    · rintro ⟨hzS, hzU, hzU₁⟩
      have hmem : z ∈ G '' V := hc.2.2.1.symm ▸ ⟨hzS, hzU⟩
      obtain ⟨a, haV, rfl⟩ := hmem
      exact ⟨a, ⟨haV, hzU₁⟩, rfl⟩
  have hc' : IsProjectedSurfaceChart (surfaceVarifoldMass Z).support U' p V' G :=
    ⟨hU'o, hV'o, himg', fun a ha ↦ hc.2.2.2.1 a ha.1, hc.2.2.2.2.mono hV'sub⟩
  have hdens : coareaAreaDensity G V' =ᵐ[volume.restrict V'] coareaAreaDensity G V := by
    filter_upwards [ae_restrict_mem hV'o.measurableSet] with a ha
    have h1 : a ∈ V' := ha
    have h2 : a ∈ V := hV'sub ha
    simp [coareaAreaDensity, h1, h2]
  have hMark' : Z.restrict (Prod.fst ⁻¹' U') =
      ((volume.withDensity (coareaAreaDensity G V')).comap (Subtype.val : V' → Plane)).map
        hc'.marked := by
    have hU'eq : Z.restrict (Prod.fst ⁻¹' U') =
        (Z.restrict (Prod.fst ⁻¹' U)).restrict (Prod.fst ⁻¹' U₁) := by
      rw [Measure.restrict_restrict (hU₁o.measurableSet.preimage measurable_fst),
        ← preimage_inter, inter_comm]
    rw [hU'eq, hMark]
    have hcont : Continuous hc.marked := hc.continuous_marked
    have hcont' : Continuous hc'.marked := hc'.continuous_marked
    have hpre_meas : MeasurableSet (Prod.fst ⁻¹' U₁ : Set (SurfaceVarifoldPoint E)) :=
      hU₁o.measurableSet.preimage measurable_fst
    have hV_emb := MeasurableEmbedding.subtype_coe hc.2.1.measurableSet
    have hV'_emb := MeasurableEmbedding.subtype_coe hV'o.measurableSet
    ext B hB
    rw [Measure.restrict_apply hB, Measure.map_apply hcont.measurable (hB.inter hpre_meas),
      Measure.map_apply hcont'.measurable hB, hV_emb.comap_apply, hV'_emb.comap_apply]
    have hset : Subtype.val '' (hc.marked ⁻¹' (B ∩ Prod.fst ⁻¹' U₁)) =
        Subtype.val '' (hc'.marked ⁻¹' B) := by
      ext a
      constructor
      · rintro ⟨⟨a, haV⟩, ⟨haB, haU₁⟩, rfl⟩
        exact ⟨⟨a, haV, haU₁⟩, haB, rfl⟩
      · rintro ⟨⟨a, haV, haU₁⟩, haB, rfl⟩
        exact ⟨⟨a, haV⟩, ⟨haB, haU₁⟩, rfl⟩
    rw [hset]
    have hsub_V' : Subtype.val '' (hc'.marked ⁻¹' B) ⊆ V' := by
      rintro _ ⟨⟨a, haV'⟩, _, rfl⟩; exact haV'
    rw [withDensity_apply _ (hV'_emb.measurableSet_image.mpr (hcont'.measurable hB)),
      withDensity_apply _ (hV'_emb.measurableSet_image.mpr (hcont'.measurable hB))]
    exact setLIntegral_congr_fun (hV'_emb.measurableSet_image.mpr (hcont'.measurable hB))
      (fun a ha ↦ by
        have h1 : a ∈ V' := hsub_V' ha
        have h2 : a ∈ V := hV'sub h1
        simp [coareaAreaDensity, h1, h2])
  have hMass' : (surfaceVarifoldMass Z).restrict U' =
      ((volume.withDensity (coareaAreaDensity G V')).restrict V').map G := by
    have h1 : (surfaceVarifoldMass Z).restrict U' = (Z.restrict (Prod.fst ⁻¹' U')).map Prod.fst :=
      Measure.restrict_map measurable_fst hU'o.measurableSet
    rw [h1, hMark', Measure.map_map measurable_fst hc'.continuous_marked.measurable]
    have hV'_emb := MeasurableEmbedding.subtype_coe hV'o.measurableSet
    ext B hB
    rw [Measure.map_apply (measurable_fst.comp hc'.continuous_marked.measurable) hB,
      hV'_emb.comap_apply,
      Measure.map_apply_of_aemeasurable
        ((hc'.2.2.2.2.continuousOn.aemeasurable hV'o.measurableSet).mono_ac
          ((withDensity_absolutelyContinuous _ _).restrict V')) hB]
    have hpre_eq : Subtype.val '' ((Prod.fst ∘ hc'.marked) ⁻¹' B) = G ⁻¹' B ∩ V' := by
      ext a
      constructor
      · rintro ⟨⟨a, haV'⟩, haB, rfl⟩; exact ⟨haB, haV'⟩
      · rintro ⟨haB, haV'⟩; exact ⟨⟨a, haV'⟩, haB, rfl⟩
    rw [hpre_eq, Measure.restrict_apply' hV'o.measurableSet]
  have hweak' : IsWeakShrinkerChartOn V' G := by
    intro Z' hZ' hZc hZts
    have hZtsV : tsupport Z' ⊆ V := hZts.trans hV'sub
    obtain ⟨hi1, hi2, heq⟩ := hweak Z' hZ' hZc hZtsV
    have hset_eq : (volume.withDensity (coareaAreaDensity G V')).restrict V' =
        (volume.withDensity (coareaAreaDensity G V)).restrict V' := by
      rw [restrict_withDensity hV'o.measurableSet, restrict_withDensity hV'o.measurableSet,
        withDensity_congr_ae hdens]
    have hind : ∀ (g : Plane → ℝ), (∀ z, z ∉ V' → g z = 0) →
        (Integrable g (volume.withDensity (coareaAreaDensity G V)) ↔
          Integrable g (volume.withDensity (coareaAreaDensity G V'))) ∧
        ∫ z, g z ∂(volume.withDensity (coareaAreaDensity G V)) =
          ∫ z, g z ∂(volume.withDensity (coareaAreaDensity G V')) := by
      intro g hg0
      have he : g = V'.indicator g := (Set.indicator_eq_self.mpr fun z hz ↦ by
        by_contra hnot; exact hz (hg0 z hnot)).symm
      constructor
      · rw [he, integrable_indicator_iff hV'o.measurableSet,
          integrable_indicator_iff hV'o.measurableSet]
        simp only [IntegrableOn, hset_eq]
      · rw [he, integral_indicator hV'o.measurableSet, integral_indicator hV'o.measurableSet,
          hset_eq]
    have hg1 : ∀ z, z ∉ V' → chartTangentDivergence G ![(1, 0), (0, 1)] Z' z = 0 := fun z hz ↦ by
      have hz' : z ∉ tsupport Z' := fun h ↦ hz (hZts h)
      have hf0 : fderiv ℝ Z' z = 0 := by
        have hzero : Z' =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz'
        rw [hzero.fderiv_eq]; simp
      simp [chartTangentDivergence, hf0]
    have hg2 : ∀ z, z ∉ V' → ⟪chartNormalPosition G ![(1, 0), (0, 1)] 0 z, Z' z⟫_ℝ = 0 :=
      fun z hz ↦ by
        have hz' : z ∉ tsupport Z' := fun h ↦ hz (hZts h)
        have hZ0 : Z' z = 0 := image_eq_zero_of_notMem_tsupport hz'
        simp [hZ0]
    exact ⟨(hind _ hg1).1.mp hi1, (hind _ hg2).1.mp hi2,
      by rw [← (hind _ hg1).2, ← (hind _ hg2).2]; exact heq⟩
  exact ⟨U', p, V', G, K, hc', ⟨hx'.1, hx'.2, hxU₁⟩, inter_subset_right, hK,
    fun a ha b hb ↦ hLip a ha.1 b hb.1,
    hweak', hsm.mono hV'sub,
    fun a ha ↦ hres a ha.1,
    fun a ha Q ↦ htan a ha.1 Q,
    hMass', hMark'⟩

/-- Two unit-density component limits with equal mass supports on an open
subset `U₀ ⊆ Metric.ball p s` have equal marked varifold restrictions on `U₀`. -/
public theorem HasLocalUnitComponents.marked_eq_of_support_eq
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ}
    {τ : A → SurfacePlane E} {p : E} {s : ℝ} {m : ℕ}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hL : HasLocalUnitComponents W θ p s V)
    (hg : HasSurfaceTangentGraph W A θ τ)
    {U₀ : Set E} (hU₀o : IsOpen U₀) (hU₀sub : U₀ ⊆ Metric.ball p s)
    (j₁ j₂ : Fin m)
    (hsup : (surfaceVarifoldMass (V j₁)).support ∩ U₀ =
      (surfaceVarifoldMass (V j₂)).support ∩ U₀) :
    (V j₁).restrict (Prod.fst ⁻¹' U₀) = (V j₂).restrict (Prod.fst ⁻¹' U₀) := by
  let f : A → SurfaceVarifoldPoint E := fun y ↦ (y.val, τ y)
  have hf_meas : Measurable f := measurable_subtype_coe.prodMk hg.2.2.2.1
  have hpre : MeasurableSet (Prod.fst ⁻¹' U₀ : Set (SurfaceVarifoldPoint E)) :=
    hU₀o.measurableSet.preimage measurable_fst
  have hstep : ∀ j : Fin m, (V j).restrict (Prod.fst ⁻¹' U₀) =
      (((μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩ U₀)).comap
        (Subtype.val : A → E)).map f := by
    intro j
    have h1 : (V j).restrict (Prod.fst ⁻¹' U₀) =
        ((V j).restrict (Prod.fst ⁻¹' Metric.ball p s)).restrict (Prod.fst ⁻¹' U₀) := by
      rw [Measure.restrict_restrict hpre, ← preimage_inter, inter_eq_self_of_subset_left hU₀sub]
    rw [h1, hL.marked_area hg j]
    ext B hB
    rw [Measure.restrict_apply hB, Measure.map_apply hf_meas (hB.inter hpre),
      Measure.map_apply hf_meas hB]
    have hsub_emb := MeasurableEmbedding.subtype_coe hg.2.1
    rw [hsub_emb.comap_apply, hsub_emb.comap_apply]
    have heq_set : Subtype.val '' (f ⁻¹' (B ∩ Prod.fst ⁻¹' U₀)) =
        Subtype.val '' (f ⁻¹' B) ∩ U₀ := by
      ext z
      constructor
      · rintro ⟨y, ⟨hyB, hyU⟩, rfl⟩
        exact ⟨⟨y, hyB, rfl⟩, hyU⟩
      · rintro ⟨⟨y, hyB, rfl⟩, hyU⟩
        exact ⟨y, ⟨hyB, hyU⟩, rfl⟩
    rw [heq_set, Measure.restrict_apply (hsub_emb.measurableSet_image.mpr (hf_meas hB) |>.inter
        hU₀o.measurableSet),
      Measure.restrict_apply (hsub_emb.measurableSet_image.mpr (hf_meas hB))]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨hz1, hz2⟩, hz3, hz4⟩
      exact ⟨hz1, hz3, hz2⟩
    · rintro ⟨hz1, hz2, hz3⟩
      exact ⟨⟨hz1, hz3⟩, hz2, hU₀sub hz3⟩
  rw [hstep j₁, hstep j₂, hsup]

open scoped symmDiff

omit [MeasurableSpace E] [BorelSpace E] in
/-- In a 3-dimensional inner product space, any 2-plane `Q : SurfacePlane E`
admits an orthonormal basis `e : OrthonormalBasis (Fin 3) ℝ E` whose third
vector `e 2` is orthogonal to `Q`. -/
public theorem exists_tangentAdapted_orthonormalBasis
    (hdim : Module.finrank ℝ E = 3) (Q : SurfacePlane E) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ E, ∀ v : E, ⟪Q.val v, e 2⟫_ℝ = 0 := by
  let P : Submodule ℝ E := LinearMap.range Q.val.toLinearMap
  have hP_dim : Module.finrank ℝ P = 2 := by
    obtain ⟨U, hU_dim, hQ_eq⟩ := Q.property
    have hPR : P = U := by
      change LinearMap.range Q.val.toLinearMap = U
      rw [← hQ_eq]
      exact Submodule.range_starProjection U
    rw [hPR, hU_dim]
  have hPorth_dim : Module.finrank ℝ Pᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal P
    omega
  let bP : OrthonormalBasis (Fin 2) ℝ P :=
    (stdOrthonormalBasis ℝ P).reindex (Fintype.equivFinOfCardEq (by simp [hP_dim]))
  let bO : OrthonormalBasis (Fin 1) ℝ Pᗮ :=
    (stdOrthonormalBasis ℝ Pᗮ).reindex (Fintype.equivFinOfCardEq (by simp [hPorth_dim]))
  let v : Fin 3 → E := fun i ↦ match i with
    | ⟨0, _⟩ => (bP 0).val
    | ⟨1, _⟩ => (bP 1).val
    | ⟨2, _⟩ => (bO 0).val
  have hv_ortho : Orthonormal ℝ v := by
    constructor
    · intro i
      fin_cases i
      · exact bP.orthonormal.1 0
      · exact bP.orthonormal.1 1
      · exact bO.orthonormal.1 0
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact bP.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
      · exact Submodule.inner_right_of_mem_orthogonal (bP 0).property (bO 0).property
      · exact bP.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
      · exact absurd rfl hij
      · exact Submodule.inner_right_of_mem_orthogonal (bP 1).property (bO 0).property
      · exact Submodule.inner_left_of_mem_orthogonal (bP 0).property (bO 0).property
      · exact Submodule.inner_left_of_mem_orthogonal (bP 1).property (bO 0).property
      · exact absurd rfl hij
  let b : Module.Basis (Fin 3) ℝ E :=
    basisOfOrthonormalOfCardEqFinrank hv_ortho (by simp [hdim])
  have hb_ortho : Orthonormal ℝ b := by
    simpa [b, coe_basisOfOrthonormalOfCardEqFinrank] using hv_ortho
  let e : OrthonormalBasis (Fin 3) ℝ E := b.toOrthonormalBasis hb_ortho
  refine ⟨e, fun x ↦ ?_⟩
  have hxP : Q.val x ∈ P := ⟨x, rfl⟩
  have he2 : e 2 = (bO 0).val := by
    simp [e, b, coe_basisOfOrthonormalOfCardEqFinrank, v]
  rw [he2]
  exact Submodule.inner_right_of_mem_orthogonal hxP (bO 0).property

/-- In a 3-dimensional inner product space with an orthonormal basis `e`,
the Lebesgue volume of an `ε`-slab around a measurable graph `u` inside a
frame cylinder `frameCylinder e p δ h` tends to `0` as `ε → 0`. -/
public theorem volume_slab_tendsto_zero
    (e : OrthonormalBasis (Fin 3) ℝ E) {p : E} {δ h : ℝ} (hδ : 0 < δ)
    {u : Plane → ℝ} (hu : Measurable u)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i ↦
      (volume : Measure E)
        (frameCylinder e p δ h ∩ {z : E | |⟪z, e 2⟫_ℝ - u (frameCoord e z)| < ε i}))
      atTop (𝓝 0) := by
  let _ : ℝ := δ
  have _ : 0 < δ := hδ
  let Φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := e.repr
  let ψ : (Fin 3 → ℝ) ≃ᵐ (Plane × ℝ) :=
    { toFun := fun w ↦ ((w 0, w 1), w 2)
      invFun := fun q ↦ ![q.1.1, q.1.2, q.2]
      left_inv := fun w ↦ by
        ext i; fin_cases i <;> rfl
      right_inv := fun q ↦ by
        cases q with | mk p z => cases p; rfl
      measurable_toFun :=
        ((measurable_pi_apply (0 : Fin 3)).prodMk (measurable_pi_apply (1 : Fin 3))).prodMk
          (measurable_pi_apply (2 : Fin 3))
      measurable_invFun := by
        refine measurable_pi_iff.mpr fun i ↦ ?_
        fin_cases i
        · exact measurable_fst.comp measurable_fst
        · exact measurable_snd.comp measurable_fst
        · exact measurable_snd }
  have hψ_pres : MeasurePreserving ψ volume ((volume : Measure Plane).prod volume) := by
    refine ⟨ψ.measurable, ?_⟩
    have hpi : (volume : Measure (Fin 3 → ℝ)) = Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) := rfl
    have hprod_fin3 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)
        volume (volume.prod (volume : Measure (Fin 2 → ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
    have hprod_fin2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ))
        (volume : Measure (Fin 2 → ℝ)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      volume_preserving_finTwoArrow ℝ
    have hswap : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := Plane))
        ((volume : Measure ℝ).prod (volume : Measure Plane))
        ((volume : Measure Plane).prod (volume : Measure ℝ)) :=
      Measure.measurePreserving_swap
    have hcomp := hswap.comp ((MeasurePreserving.id volume).prod hprod_fin2 |>.comp hprod_fin3)
    have hfun : (ψ : (Fin 3 → ℝ) → Plane × ℝ) =
        ⇑(MeasurableEquiv.prodComm) ∘
        ⇑(MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow) ∘
        ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2) := by
      ext w <;> rfl
    rw [hfun]
    exact hcomp.map_eq
  have hofLp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ))
      volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hpres : MeasurePreserving (fun z : E ↦ ψ (Φ z).ofLp)
      volume ((volume : Measure Plane).prod volume) :=
    hψ_pres.comp (hofLp.comp Φ.measurePreserving)
  have hbound : ∀ i,
      (volume : Measure E)
        (frameCylinder e p δ h ∩ {z : E | |⟪z, e 2⟫_ℝ - u (frameCoord e z)| < ε i}) ≤
      (volume : Measure Plane) (Metric.ball (frameCoord e p) δ) *
        ENNReal.ofReal (2 * max (ε i) 0) := by
    intro i
    let S : Set E := frameCylinder e p δ h ∩ {z : E | |⟪z, e 2⟫_ℝ - u (frameCoord e z)| < ε i}
    let T : Set (Plane × ℝ) :=
      {q : Plane × ℝ | q.1 ∈ Metric.ball (frameCoord e p) δ ∧ |q.2 - u q.1| < max (ε i) 0}
    have hT_meas : MeasurableSet T :=
      (Metric.isOpen_ball.measurableSet.preimage measurable_fst).inter
        (measurableSet_lt (continuous_abs.measurable.comp
          (measurable_snd.sub (hu.comp measurable_fst))) measurable_const)
    have hsub : S ⊆ (fun z : E ↦ ψ (Φ z).ofLp) ⁻¹' T := by
      intro z ⟨hzU, hzS⟩
      have h2 : ⟪z, e 2⟫_ℝ = (Φ z).ofLp 2 := by
        simp [Φ, OrthonormalBasis.repr_apply_apply, real_inner_comm]
      have hfc : frameCoord e z = ((Φ z).ofLp 0, (Φ z).ofLp 1) := by
        simp [Φ, frameCoord, OrthonormalBasis.repr_apply_apply, real_inner_comm]
      have hzS' : |⟪z, e 2⟫_ℝ - u (frameCoord e z)| < ε i := hzS
      refine ⟨?_, ?_⟩
      · change ((Φ z).ofLp 0, (Φ z).ofLp 1) ∈ Metric.ball (frameCoord e p) δ
        rw [← hfc]
        simpa [Metric.mem_ball, dist_eq_norm] using hzU.1
      · change |(Φ z).ofLp 2 - u ((Φ z).ofLp 0, (Φ z).ofLp 1)| < max (ε i) 0
        rw [← h2, ← hfc]
        exact hzS'.trans_le (le_max_left _ _)
    calc (volume : Measure E) S
        ≤ (volume : Measure E) ((fun z : E ↦ ψ (Φ z).ofLp) ⁻¹' T) := measure_mono hsub
      _ = ((volume : Measure Plane).prod volume) T :=
          hpres.measure_preimage hT_meas.nullMeasurableSet
      _ = ∫⁻ y : Plane, (volume : Measure ℝ) {t : ℝ | (y, t) ∈ T} ∂volume :=
          Measure.prod_apply hT_meas
      _ ≤ ∫⁻ y : Plane, (Metric.ball (frameCoord e p) δ).indicator
            (fun _ ↦ ENNReal.ofReal (2 * max (ε i) 0)) y ∂volume := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ Metric.ball (frameCoord e p) δ
          · simp only [Set.indicator_of_mem hy]
            have hslice : {t : ℝ | (y, t) ∈ T} =
                Ioo (u y - max (ε i) 0) (u y + max (ε i) 0) := by
              ext t
              change (y ∈ Metric.ball (frameCoord e p) δ ∧ |t - u y| < max (ε i) 0) ↔
                u y - max (ε i) 0 < t ∧ t < u y + max (ε i) 0
              rw [and_iff_right hy, abs_lt]
              constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
            rw [hslice, Real.volume_Ioo]
            exact le_of_eq (congrArg ENNReal.ofReal (by ring))
          · simp only [Set.indicator_of_notMem hy]
            have hslice : {t : ℝ | (y, t) ∈ T} = ∅ := by
              ext t
              change (y ∈ Metric.ball (frameCoord e p) δ ∧ |t - u y| < max (ε i) 0) ↔ False
              simp [hy]
            simp [hslice]
      _ = ENNReal.ofReal (2 * max (ε i) 0) * volume (Metric.ball (frameCoord e p) δ) := by
          rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const]
      _ = volume (Metric.ball (frameCoord e p) δ) * ENNReal.ofReal (2 * max (ε i) 0) :=
          mul_comm _ _
  have hRHS : Tendsto (fun i ↦
      (volume : Measure Plane) (Metric.ball (frameCoord e p) δ) *
        ENNReal.ofReal (2 * max (ε i) 0)) atTop (𝓝 0) := by
    have hfin : (volume : Measure Plane) (Metric.ball (frameCoord e p) δ) ≠ ⊤ :=
      ((isCompact_closedBall (frameCoord e p) δ).measure_lt_top.trans_le'
        (measure_mono Metric.ball_subset_closedBall)).ne
    have h0 : Tendsto (fun i ↦ 2 * max (ε i) 0) atTop (𝓝 (0 : ℝ)) := by
      simpa using (hε.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul (2 : ℝ)
    have hmax : Tendsto (fun i ↦ ENNReal.ofReal (2 * max (ε i) 0)) atTop (𝓝 (0 : ℝ≥0∞)) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hmax (Or.inr hfin)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHS
    (fun _ ↦ zero_le) hbound

/-- Finite-pigeonhole passage from separating phases on `B_i` to a null
limiting quadrant on an open preconnected subset `U₀ ⊆ B_i`. -/
public theorem exists_null_sheetSide_inter_of_phase_limits
    {U₀ L₁ L₂ : Set E} (hU₀_pre : IsPreconnected U₀)
    {P₁ P₂ : ℕ → Set E}
    (hsep : ∀ᶠ i in atTop, ∃ b₁ b₂ : Bool,
      U₀ ∩ (sheetSide (P₁ i) b₁ ∩ sheetSide (P₂ i) b₂) = ∅)
    (hP₁ : Tendsto (fun i ↦ (volume : Measure E) (U₀ ∩ (L₁ ∆ P₁ i))) atTop (𝓝 0))
    (hP₂ : Tendsto (fun i ↦ (volume : Measure E) (U₀ ∩ (L₂ ∆ P₂ i))) atTop (𝓝 0)) :
    ∃ b₁ b₂ : Bool, (volume : Measure E) (U₀ ∩ (sheetSide L₁ b₁ ∩ sheetSide L₂ b₂)) = 0 := by
  have _ : IsPreconnected U₀ := hU₀_pre
  have hSum := hP₁.add hP₂
  rw [zero_add] at hSum
  by_contra! hpos
  have hsmall : ∀ᶠ i in atTop, ∀ b₁ b₂ : Bool,
      (volume : Measure E) (U₀ ∩ (L₁ ∆ P₁ i)) + (volume : Measure E) (U₀ ∩ (L₂ ∆ P₂ i)) <
        (volume : Measure E) (U₀ ∩ (sheetSide L₁ b₁ ∩ sheetSide L₂ b₂)) :=
    eventually_all.mpr fun b₁ ↦ eventually_all.mpr fun b₂ ↦
      hSum.eventually_lt tendsto_const_nhds (pos_iff_ne_zero.mpr (hpos b₁ b₂))
  obtain ⟨i, ⟨b₁, b₂, hEmpty⟩, hs⟩ := (hsep.and hsmall).exists
  have hsub : U₀ ∩ (sheetSide L₁ b₁ ∩ sheetSide L₂ b₂) ⊆
      U₀ ∩ (L₁ ∆ P₁ i) ∪ U₀ ∩ (L₂ ∆ P₂ i) := by
    rintro z ⟨hz, h1, h2⟩
    by_cases hp : z ∈ sheetSide (P₁ i) b₁
    · have hq : z ∉ sheetSide (P₂ i) b₂ := fun h ↦
        eq_empty_iff_forall_notMem.mp hEmpty z ⟨hz, hp, h⟩
      refine .inr ⟨hz, ?_⟩
      cases b₂ with
      | true => exact Or.inl ⟨h2, hq⟩
      | false => exact Or.inr ⟨not_not.mp hq, h2⟩
    · refine .inl ⟨hz, ?_⟩
      cases b₁ with
      | true => exact Or.inl ⟨h1, hp⟩
      | false => exact Or.inr ⟨not_not.mp hp, h1⟩
  exact (hs b₁ b₂).not_ge ((measure_mono hsub).trans (measure_union_le _ _))

/-- If two smooth unit-density self-shrinker graphs `u₀` (in frame `e₀`) and
`u₁` (in frame `e₁`) through `p` have a null limiting quadrant inside an open
neighborhood `B₀` of `p`, then their supports coincide on a smaller open
neighborhood `U_eq ⊆ B₀` of `p`. -/
public theorem support_eq_of_null_sheetSide_inter
    (hdim : Module.finrank ℝ E = 3)
    (e₀ e₁ : OrthonormalBasis (Fin 3) ℝ E)
    {Z₀ Z₁ : Measure (SurfaceVarifoldPoint E)} {U₀₀ U₀₁ : Set E} {p : E}
    (hgr₀ : HasUnitSmoothShrinkerGraphAt Z₀ U₀₀ p)
    (hgr₁ : HasUnitSmoothShrinkerGraphAt Z₁ U₀₁ p)
    (hTan₀ : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass Z₀).support p Q →
        ∀ v : E, ⟪Q.val v, e₀ 2⟫_ℝ = 0)
    (hTan₁ : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass Z₁).support p Q →
        ∀ v : E, ⟪Q.val v, e₁ 2⟫_ℝ = 0)
    {δ₀ h₀ δ₁ h₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    {u₀ u₁ : Plane → ℝ}
    (hu₀_sm : ContDiffOn ℝ ∞ u₀ (Metric.ball (frameCoord e₀ p) δ₀))
    (hu₁_sm : ContDiffOn ℝ ∞ u₁ (Metric.ball (frameCoord e₁ p) δ₁))
    (hu₀_p : u₀ (frameCoord e₀ p) = ⟪p, e₀ 2⟫_ℝ)
    (hu₁_p : u₁ (frameCoord e₁ p) = ⟪p, e₁ 2⟫_ℝ)
    (hdu₀_p : fderiv ℝ u₀ (frameCoord e₀ p) = 0)
    (hdu₁_p : fderiv ℝ u₁ (frameCoord e₁ p) = 0)
    {B₀ : Set E} (hB₀_open : IsOpen B₀) (hpB₀ : p ∈ B₀)
    (hB₀_sub : B₀ ⊆ frameCylinder e₀ p δ₀ h₀ ∩ frameCylinder e₁ p δ₁ h₁)
    (hN₀_eq : (surfaceVarifoldMass Z₀).support ∩ frameCylinder e₀ p δ₀ h₀ =
      {z ∈ frameCylinder e₀ p δ₀ h₀ | ⟪z, e₀ 2⟫_ℝ = u₀ (frameCoord e₀ z)})
    (hN₁_eq : (surfaceVarifoldMass Z₁).support ∩ frameCylinder e₁ p δ₁ h₁ =
      {z ∈ frameCylinder e₁ p δ₁ h₁ | ⟪z, e₁ 2⟫_ℝ = u₁ (frameCoord e₁ z)})
    {b₀ b₁ : Bool}
    (hnull : (volume : Measure E)
      (B₀ ∩ (sheetSide {z : E | ⟪z, e₀ 2⟫_ℝ < u₀ (frameCoord e₀ z)} b₀ ∩
             sheetSide {z : E | ⟪z, e₁ 2⟫_ℝ < u₁ (frameCoord e₁ z)} b₁)) = 0) :
    ∃ U_eq : Set E, IsOpen U_eq ∧ p ∈ U_eq ∧ U_eq ⊆ B₀ ∧
      (surfaceVarifoldMass Z₀).support ∩ U_eq = (surfaceVarifoldMass Z₁).support ∩ U_eq := by
  let φ : E → ℝ := fun z ↦ ⟪z, e₀ 2⟫_ℝ - u₀ (frameCoord e₀ z)
  let ψ : E → ℝ := fun z ↦ ⟪z, e₁ 2⟫_ℝ - u₁ (frameCoord e₁ z)
  let L₀ : Set E := {z : E | ⟪z, e₀ 2⟫_ℝ < u₀ (frameCoord e₀ z)}
  let L₁ : Set E := {z : E | ⟪z, e₁ 2⟫_ℝ < u₁ (frameCoord e₁ z)}
  let X : Plane → E := frameGraphParam e₀ u₀
  let y₀ : Plane := frameCoord e₀ p
  have hcoord_p : ∀ (e : OrthonormalBasis (Fin 3) ℝ E) (y : Plane),
      frameCoord e (frameGraphParam e u₀ y) = y := by
    intro e y
    ext <;> simp [frameCoord, frameGraphParam, inner_add_right, inner_smul_right]
  have hXp : X y₀ = p := by
    have hsum := e₀.sum_repr' p
    rw [Fin.sum_univ_three] at hsum
    change (frameCoord e₀ p).1 • e₀ 0 + (frameCoord e₀ p).2 • e₀ 1 + u₀ (frameCoord e₀ p) • e₀ 2 = p
    rw [hu₀_p]
    simpa [frameCoord, real_inner_comm, add_assoc] using hsum
  have hφ_cd : ContDiffAt ℝ 1 φ p := by
    have h1 : ContDiffAt ℝ 1 (fun z : E ↦ ⟪z, e₀ 2⟫_ℝ) p := by
      have : (fun z : E ↦ ⟪z, e₀ 2⟫_ℝ) = (innerSL ℝ (e₀ 2) : E → ℝ) := funext fun z ↦ real_inner_comm _ _
      rw [this]; exact (innerSL ℝ (e₀ 2)).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ 1 (u₀ ∘ frameCoord e₀) p :=
      (hu₀_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))).of_le
        (by decide) |>.comp p (frameCoord e₀).contDiff.contDiffAt
    exact h1.sub h2
  have hψ_cd : ContDiffAt ℝ 1 ψ p := by
    have h1 : ContDiffAt ℝ 1 (fun z : E ↦ ⟪z, e₁ 2⟫_ℝ) p := by
      have : (fun z : E ↦ ⟪z, e₁ 2⟫_ℝ) = (innerSL ℝ (e₁ 2) : E → ℝ) := funext fun z ↦ real_inner_comm _ _
      rw [this]; exact (innerSL ℝ (e₁ 2)).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ 1 (u₁ ∘ frameCoord e₁) p :=
      (hu₁_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁))).of_le
        (by decide) |>.comp p (frameCoord e₁).contDiff.contDiffAt
    exact h1.sub h2
  have hφ_fderiv : fderiv ℝ φ p = innerSL ℝ (e₀ 2) := by
    have h1 : HasFDerivAt (fun z : E ↦ ⟪z, e₀ 2⟫_ℝ) (innerSL ℝ (e₀ 2)) p := by
      have : (fun z : E ↦ ⟪z, e₀ 2⟫_ℝ) = (innerSL ℝ (e₀ 2) : E → ℝ) :=
        funext fun z ↦ real_inner_comm _ _
      rw [this]
      exact (innerSL ℝ (e₀ 2)).hasFDerivAt
    have h2 : HasFDerivAt (u₀ ∘ frameCoord e₀) (0 : E →L[ℝ] ℝ) p := by
      have hdu : HasFDerivAt u₀ (0 : Plane →L[ℝ] ℝ) y₀ := by
        rw [← hdu₀_p]
        exact ((hu₀_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))).differentiableAt
          (by decide)).hasFDerivAt
      simpa using hdu.comp p (frameCoord e₀).hasFDerivAt
    have hsub : HasFDerivAt φ (innerSL ℝ (e₀ 2) - 0) p := h1.sub h2
    simpa using hsub.fderiv
  have hψ_fderiv : fderiv ℝ ψ p = innerSL ℝ (e₁ 2) := by
    have h1 : HasFDerivAt (fun z : E ↦ ⟪z, e₁ 2⟫_ℝ) (innerSL ℝ (e₁ 2)) p := by
      have : (fun z : E ↦ ⟪z, e₁ 2⟫_ℝ) = (innerSL ℝ (e₁ 2) : E → ℝ) :=
        funext fun z ↦ real_inner_comm _ _
      rw [this]
      exact (innerSL ℝ (e₁ 2)).hasFDerivAt
    have h2 : HasFDerivAt (u₁ ∘ frameCoord e₁) (0 : E →L[ℝ] ℝ) p := by
      have hdu : HasFDerivAt u₁ (0 : Plane →L[ℝ] ℝ) (frameCoord e₁ p) := by
        rw [← hdu₁_p]
        exact ((hu₁_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁))).differentiableAt
          (by decide)).hasFDerivAt
      simpa using hdu.comp p (frameCoord e₁).hasFDerivAt
    have hsub : HasFDerivAt ψ (innerSL ℝ (e₁ 2) - 0) p := h1.sub h2
    simpa using hsub.fderiv
  have hφ_reg : fderiv ℝ φ p ≠ 0 := by
    rw [hφ_fderiv]
    intro h0
    have := DFunLike.congr_fun h0 (e₀ 2)
    have hnorm : ⟪e₀ 2, e₀ 2⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, e₀.orthonormal.1 2, one_pow]
    simp at this
  have hX_diff : DifferentiableAt ℝ X y₀ := by
    have hdu : DifferentiableAt ℝ u₀ y₀ :=
      (hu₀_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))).differentiableAt
        (by decide)
    change DifferentiableAt ℝ (fun y : Plane ↦ y.1 • e₀ 0 + y.2 • e₀ 1 + u₀ y • e₀ 2) y₀
    exact ((differentiableAt_fst.smul_const (e₀ 0)).add
      (differentiableAt_snd.smul_const (e₀ 1))).add (hdu.smul_const (e₀ 2))
  have hSheet : ∀ᶠ y in 𝓝 y₀, φ (X y) = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀)] with y _
    change ⟪frameGraphParam e₀ u₀ y, e₀ 2⟫_ℝ - u₀ (frameCoord e₀ (frameGraphParam e₀ u₀ y)) = 0
    have hh : ⟪frameGraphParam e₀ u₀ y, e₀ 2⟫_ℝ = u₀ y := by
      simp [frameGraphParam, inner_add_left, inner_smul_left]
    rw [hh, hcoord_p e₀ y, sub_self]
  have hMeet : ψ (X y₀) = 0 := by
    rw [hXp]; change ⟪p, e₁ 2⟫_ℝ - u₁ (frameCoord e₁ p) = 0; rw [hu₁_p, sub_self]
  have hExt : IsLocalExtr (ψ ∘ X) y₀ := by
    apply isLocalExtr_of_null_sheetSide_inter hnull
      (hXp.symm ▸ hB₀_open.mem_nhds hpB₀)
      (by filter_upwards with z; change ⟪z, e₀ 2⟫_ℝ < u₀ (frameCoord e₀ z) ↔
            ⟪z, e₀ 2⟫_ℝ - u₀ (frameCoord e₀ z) < 0; exact sub_neg.symm)
      (by filter_upwards with z; change ⟪z, e₁ 2⟫_ℝ < u₁ (frameCoord e₁ z) ↔
            ⟪z, e₁ 2⟫_ℝ - u₁ (frameCoord e₁ z) < 0; exact sub_neg.symm)
      (hXp.symm ▸ hφ_cd) (hXp.symm ▸ hψ_cd) (hXp.symm ▸ hφ_reg)
      hX_diff.continuousAt hSheet hMeet
  have hD0 : fderiv ℝ (ψ ∘ X) y₀ = 0 := hExt.fderiv_eq_zero
  rw [fderiv_comp y₀ ((hXp.symm ▸ hψ_cd).differentiableAt (by decide)) hX_diff, hXp, hψ_fderiv] at hD0
  have he1_ortho_0 : ⟪e₀ 0, e₁ 2⟫_ℝ = 0 ∧ ⟪e₀ 1, e₁ 2⟫_ℝ = 0 := by
    have hdu : HasFDerivAt u₀ (0 : Plane →L[ℝ] ℝ) y₀ := by
      rw [← hdu₀_p]
      exact ((hu₀_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))).differentiableAt
        (by decide)).hasFDerivAt
    have hX_val : ∀ v : Plane, fderiv ℝ X y₀ v = v.1 • e₀ 0 + v.2 • e₀ 1 := by
      intro v
      have hfd : HasFDerivAt X
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e₀ 0) +
           (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e₀ 1) +
           (0 : Plane →L[ℝ] ℝ).smulRight (e₀ 2)) y₀ := by
        change HasFDerivAt (fun y : Plane ↦ y.1 • e₀ 0 + y.2 • e₀ 1 + u₀ y • e₀ 2) _ y₀
        exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const (e₀ 0)).add
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const (e₀ 1))).add
          (hdu.smul_const (e₀ 2))
      rw [hfd.fderiv]
      simp
    constructor
    · have h := DFunLike.congr_fun hD0 (1, 0)
      simpa [hX_val, real_inner_comm] using h
    · have h := DFunLike.congr_fun hD0 (0, 1)
      simpa [hX_val, real_inner_comm] using h
  -- Since e₀ 0, e₀ 1 ⊥ e₁ 2, e₁ 2 is a scalar multiple of e₀ 2 (with scalar ±1).
  have he1_eq : e₁ 2 = ⟪e₁ 2, e₀ 2⟫_ℝ • e₀ 2 := by
    have hsum := e₀.sum_repr' (e₁ 2)
    rw [Fin.sum_univ_three] at hsum
    have h0 : ⟪e₀ 0, e₁ 2⟫_ℝ = 0 := he1_ortho_0.1
    have h1 : ⟪e₀ 1, e₁ 2⟫_ℝ = 0 := he1_ortho_0.2
    simp only [h0, h1, zero_smul, zero_add] at hsum
    simpa [real_inner_comm] using hsum.symm
  have hα_sq : ⟪e₁ 2, e₀ 2⟫_ℝ ^ 2 = 1 := by
    have h1 : ‖e₁ 2‖ ^ 2 = 1 := by rw [e₁.orthonormal.1 2, one_pow]
    rw [he1_eq, norm_smul, e₀.orthonormal.1 2, mul_one, Real.norm_eq_abs, sq_abs] at h1
    exact h1
  have hα_ne : ⟪e₁ 2, e₀ 2⟫_ℝ ≠ 0 := by
    intro h0; rw [h0] at hα_sq; norm_num at hα_sq
  have hTan₁_in_e₀ : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass Z₁).support p Q →
        ∀ v : E, Q.val v = v → ⟪v, e₀ 2⟫_ℝ = 0 := by
    intro Q hQ v hv
    have h := hTan₁ Q hQ v
    rw [hv, he1_eq, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hα_ne
  have hTan₀_in_e₀ : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass Z₀).support p Q →
        ∀ v : E, Q.val v = v → ⟪v, e₀ 2⟫_ℝ = 0 := by
    intro Q hQ v hv
    have h := hTan₀ Q hQ v
    rwa [hv] at h
  -- Apply common-frame classical shrinker coincidence!
  obtain ⟨δ_c, w₀, w₁, hδ_c, hw₀_sm, hw₁_sm, hw₀_mem, hw₁_mem, hw₀_p, hw₁_p,
    _, _, hC₀, hC₁, _⟩ :=
    exists_common_frame_coincidence_of_unitSmoothShrinkerGraphs e₀ hgr₀ hgr₁
      hTan₀_in_e₀ hTan₁_in_e₀
  let _ : Module.finrank ℝ E = 3 := hdim
  -- Choose `δ_s ∈ (0, min δ_c δ₀)` so both graphs over `Ω_s = ball y₀ δ_s` stay inside `B₀`.
  have hcont_w₀ : ContinuousAt (frameGraphParam e₀ w₀) y₀ := by
    change ContinuousAt (fun y : Plane ↦ y.1 • e₀ 0 + y.2 • e₀ 1 + w₀ y • e₀ 2) y₀
    exact ((continuousAt_fst.smul continuousAt_const).add
      (continuousAt_snd.smul continuousAt_const)).add
      ((hw₀_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_c))).continuousAt.smul
        continuousAt_const)
  have hcont_w₁ : ContinuousAt (frameGraphParam e₀ w₁) y₀ := by
    change ContinuousAt (fun y : Plane ↦ y.1 • e₀ 0 + y.2 • e₀ 1 + w₁ y • e₀ 2) y₀
    exact ((continuousAt_fst.smul continuousAt_const).add
      (continuousAt_snd.smul continuousAt_const)).add
      ((hw₁_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_c))).continuousAt.smul
        continuousAt_const)
  have hw₀_y₀_eq : frameGraphParam e₀ w₀ y₀ = p := by
    have hsum := e₀.sum_repr' p
    rw [Fin.sum_univ_three] at hsum
    change (frameCoord e₀ p).1 • e₀ 0 + (frameCoord e₀ p).2 • e₀ 1 + w₀ (frameCoord e₀ p) • e₀ 2 = p
    rw [hw₀_p]
    simpa [frameCoord, real_inner_comm, add_assoc] using hsum
  have hw₁_y₀_eq : frameGraphParam e₀ w₁ y₀ = p := by
    have hsum := e₀.sum_repr' p
    rw [Fin.sum_univ_three] at hsum
    change (frameCoord e₀ p).1 • e₀ 0 + (frameCoord e₀ p).2 • e₀ 1 + w₁ (frameCoord e₀ p) • e₀ 2 = p
    rw [hw₁_p]
    simpa [frameCoord, real_inner_comm, add_assoc] using hsum
  have hnhds_y₀ : ∀ᶠ y in 𝓝 y₀,
      y ∈ Metric.ball y₀ (min δ_c δ₀) ∧
      frameGraphParam e₀ w₀ y ∈ B₀ ∧
      frameGraphParam e₀ w₁ y ∈ B₀ := by
    refine Filter.Eventually.and (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_min hδ_c hδ₀))) ?_
    exact (hcont_w₀.tendsto.eventually (hw₀_y₀_eq.symm ▸ hB₀_open.mem_nhds hpB₀)).and
      (hcont_w₁.tendsto.eventually (hw₁_y₀_eq.symm ▸ hB₀_open.mem_nhds hpB₀))
  obtain ⟨δ_s, hδ_s, hsub_s⟩ := Metric.eventually_nhds_iff.mp hnhds_y₀
  let Ω_s : Set Plane := Metric.ball y₀ δ_s
  have hΩ_s_c : Ω_s ⊆ Metric.ball y₀ δ_c := fun y hy ↦
    Metric.mem_ball.mpr ((Metric.mem_ball.mp (hsub_s hy).1).trans_le (min_le_left _ _))
  have hΩ_s_0 : Ω_s ⊆ Metric.ball y₀ δ₀ := fun y hy ↦
    Metric.mem_ball.mpr ((Metric.mem_ball.mp (hsub_s hy).1).trans_le (min_le_right _ _))
  have hw₀_eq_u₀ : ∀ y ∈ Ω_s, w₀ y = u₀ y := by
    intro y hy
    have hmem0 : frameGraphParam e₀ w₀ y ∈ (surfaceVarifoldMass Z₀).support ∩ frameCylinder e₀ p δ₀ h₀ :=
      ⟨hw₀_mem y (hΩ_s_c hy), (hB₀_sub (hsub_s hy).2.1).1⟩
    rw [hN₀_eq] at hmem0
    have hh : ⟪frameGraphParam e₀ w₀ y, e₀ 2⟫_ℝ = w₀ y := by
      simp [frameGraphParam, inner_add_left, inner_smul_left]
    have hfc : frameCoord e₀ (frameGraphParam e₀ w₀ y) = y := by
      ext <;> simp [frameCoord, frameGraphParam, inner_add_right, inner_smul_right]
    simpa [hh, hfc] using hmem0.2
  have hψ_at_w₁ : ∀ y ∈ Ω_s, ψ (frameGraphParam e₀ w₁ y) = 0 := by
    intro y hy
    have hmem1 : frameGraphParam e₀ w₁ y ∈ (surfaceVarifoldMass Z₁).support ∩ frameCylinder e₁ p δ₁ h₁ :=
      ⟨hw₁_mem y (hΩ_s_c hy), (hB₀_sub (hsub_s hy).2.2).2⟩
    rw [hN₁_eq] at hmem1
    exact sub_eq_zero.mpr hmem1.2
  have hcont_φ : ContinuousOn φ B₀ := by
    have h1 : ContinuousOn (fun z : E ↦ ⟪z, e₀ 2⟫_ℝ) B₀ := by
      have : (fun z : E ↦ ⟪z, e₀ 2⟫_ℝ) = (innerSL ℝ (e₀ 2) : E → ℝ) := funext fun z ↦ real_inner_comm _ _
      rw [this]; exact (innerSL ℝ (e₀ 2)).continuous.continuousOn
    have h2 : ContinuousOn (u₀ ∘ frameCoord e₀) B₀ :=
      hu₀_sm.continuousOn.comp (frameCoord e₀).continuous.continuousOn fun z hz ↦ by
        have hcyl := (hB₀_sub hz).1
        simpa [Metric.mem_ball, dist_eq_norm, y₀] using hcyl.1
    exact h1.sub h2
  have hcont_ψ : ContinuousOn ψ B₀ := by
    have h1 : ContinuousOn (fun z : E ↦ ⟪z, e₁ 2⟫_ℝ) B₀ := by
      have : (fun z : E ↦ ⟪z, e₁ 2⟫_ℝ) = (innerSL ℝ (e₁ 2) : E → ℝ) := funext fun z ↦ real_inner_comm _ _
      rw [this]; exact (innerSL ℝ (e₁ 2)).continuous.continuousOn
    have h2 : ContinuousOn (u₁ ∘ frameCoord e₁) B₀ :=
      hu₁_sm.continuousOn.comp (frameCoord e₁).continuous.continuousOn fun z hz ↦ by
        have hcyl := (hB₀_sub hz).2
        simpa [Metric.mem_ball, dist_eq_norm] using hcyl.1
    exact h1.sub h2
  have hno_cross : ∀ y ∈ Ω_s, ¬ (if b₀ then w₁ y < w₀ y else w₀ y < w₁ y) := by
    intro y hy hlt
    let z₁ : E := frameGraphParam e₀ w₁ y
    have hz₁_B : z₁ ∈ B₀ := (hsub_s hy).2.2
    have hψ_z₁ : ψ z₁ = 0 := hψ_at_w₁ y hy
    have hφ_z₁ : if b₀ then φ z₁ < 0 else 0 < φ z₁ := by
      have hh : ⟪z₁, e₀ 2⟫_ℝ = w₁ y := by
        simp [z₁, frameGraphParam, inner_add_left, inner_smul_left]
      have hfc : frameCoord e₀ z₁ = y := by
        ext <;> simp [z₁, frameCoord, frameGraphParam, inner_add_right, inner_smul_right]
      have hφ_val : φ z₁ = w₁ y - w₀ y := by
        change ⟪z₁, e₀ 2⟫_ℝ - u₀ (frameCoord e₀ z₁) = w₁ y - w₀ y
        rw [hh, hfc, hw₀_eq_u₀ y hy]
      cases b₀ with
      | true => simp only [ite_true] at hlt ⊢; linarith
      | false => simp only [ite_false, Bool.false_eq_true] at hlt ⊢; linarith
    -- Near z₁, ψ changes sign along the e₁ 2 direction while staying in B₀ and in sheetSide L₀ b₀!
    have hψ_diff_z₁ : HasDerivAt (fun t : ℝ ↦ ψ (z₁ + t • e₁ 2)) 1 0 := by
      have hfun_eq : (fun t : ℝ ↦ ψ (z₁ + t • e₁ 2)) =
          fun t : ℝ ↦ ⟪z₁, e₁ 2⟫_ℝ + t - u₁ (frameCoord e₁ z₁) := by
        ext t
        have hfc : frameCoord e₁ (z₁ + t • e₁ 2) = frameCoord e₁ z₁ := by
          ext <;> simp [frameCoord, inner_add_right, inner_smul_right]
        have hin : ⟪z₁ + t • e₁ 2, e₁ 2⟫_ℝ = ⟪z₁, e₁ 2⟫_ℝ + t := by
          have hnorm : ⟪e₁ 2, e₁ 2⟫_ℝ = 1 := by
            rw [real_inner_self_eq_norm_sq, e₁.orthonormal.1 2, one_pow]
          rw [inner_add_left, inner_smul_left, hnorm]; simp
        change ⟪z₁ + t • e₁ 2, e₁ 2⟫_ℝ - u₁ (frameCoord e₁ (z₁ + t • e₁ 2)) = _
        rw [hin, hfc]
      rw [hfun_eq]
      have h1 : HasDerivAt (fun t : ℝ ↦ ⟪z₁, e₁ 2⟫_ℝ + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add ⟪z₁, e₁ 2⟫_ℝ
      simpa using h1.sub_const (u₁ (frameCoord e₁ z₁))
    let sgn : ℝ := if b₁ then -1 else 1
    have hdir : ∃ z' ∈ B₀, (if b₀ then φ z' < 0 else 0 < φ z') ∧
        (if b₁ then ψ z' < 0 else 0 < ψ z') := by
      have hcont_line : ContinuousAt (fun t : ℝ ↦ z₁ + t • e₁ 2) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hB_ev : ∀ᶠ t in 𝓝 (0 : ℝ), z₁ + t • e₁ 2 ∈ B₀ :=
        hcont_line.tendsto.eventually (by simpa using hB₀_open.mem_nhds hz₁_B)
      have hφ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), if b₀ then φ (z₁ + t • e₁ 2) < 0 else 0 < φ (z₁ + t • e₁ 2) := by
        have hc : ContinuousAt (fun t : ℝ ↦ φ (z₁ + t • e₁ 2)) 0 := by
          have hc_φ : ContinuousAt φ (z₁ + (0 : ℝ) • e₁ 2) := by
            simpa using hcont_φ.continuousAt (hB₀_open.mem_nhds hz₁_B)
          exact hc_φ.comp (f := fun t : ℝ ↦ z₁ + t • e₁ 2) hcont_line
        cases b₀ with
        | true =>
          simp only [ite_true] at hφ_z₁ ⊢
          exact hc.eventually_lt continuousAt_const (by simpa using hφ_z₁)
        | false =>
          simp only [ite_false, Bool.false_eq_true] at hφ_z₁ ⊢
          exact continuousAt_const.eventually_lt hc (by simpa using hφ_z₁)
      have hψ_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          if b₁ then ψ (z₁ + (sgn * t) • e₁ 2) < 0 else 0 < ψ (z₁ + (sgn * t) • e₁ 2) := by
        have hslope := hψ_diff_z₁.tendsto_slope_zero_right
        have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ψ (z₁ + t • e₁ 2) := by
          filter_upwards [hslope.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
            self_mem_nhdsWithin] with t ht ht0
          have htpos : 0 < t := ht0
          simp only [zero_add, zero_smul, add_zero, hψ_z₁, sub_zero, smul_eq_mul] at ht
          by_contra hle; push Not at hle
          have : t⁻¹ * ψ (z₁ + t • e₁ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr htpos.le) hle
          linarith
        have hneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), ψ (z₁ + t • e₁ 2) < 0 := by
          filter_upwards [hψ_diff_z₁.tendsto_slope_zero_left.eventually
              (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
            self_mem_nhdsWithin] with t ht ht0
          have htneg : t < 0 := ht0
          simp only [zero_add, zero_smul, add_zero, hψ_z₁, sub_zero, smul_eq_mul] at ht
          by_contra hge; push Not at hge
          have : t⁻¹ * ψ (z₁ + t • e₁ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr htneg.le) hge
          linarith
        cases b₁ with
        | true =>
          simp only [sgn, ite_true]
          have hmap : Tendsto (fun t : ℝ ↦ (-1 : ℝ) * t) (𝓝[>] 0) (𝓝[<] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, ?_⟩
            · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (-1 : ℝ)).mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with t ht
              have htpos : 0 < t := ht
              change (-1 : ℝ) * t < 0
              linarith
          exact hmap.eventually hneg
        | false =>
          simp only [sgn, ite_false, Bool.false_eq_true, one_mul]
          exact hpos
      have hmap_cont : Tendsto (fun t : ℝ ↦ sgn * t) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul sgn).mono_left nhdsWithin_le_nhds
      obtain ⟨t, htB, htφ, htψ⟩ :=
        ((hmap_cont.eventually hB_ev).and ((hmap_cont.eventually hφ_ev).and hψ_ev)).exists
      exact ⟨z₁ + (sgn * t) • e₁ 2, htB, htφ, htψ⟩
    obtain ⟨z', hz'B, hz'φ, hz'ψ⟩ := hdir
    let O_open : Set E := B₀ ∩ ({z : E | if b₀ then φ z < 0 else 0 < φ z} ∩
      {z : E | if b₁ then ψ z < 0 else 0 < ψ z})
    have hopen_set : IsOpen O_open := by
      have h1 : IsOpen (B₀ ∩ {z : E | if b₀ then φ z < 0 else 0 < φ z}) := by
        cases b₀ with
        | true => exact hcont_φ.isOpen_inter_preimage hB₀_open isOpen_Iio
        | false => exact hcont_φ.isOpen_inter_preimage hB₀_open isOpen_Ioi
      have h2 : IsOpen (B₀ ∩ {z : E | if b₁ then ψ z < 0 else 0 < ψ z}) := by
        cases b₁ with
        | true => exact hcont_ψ.isOpen_inter_preimage hB₀_open isOpen_Iio
        | false => exact hcont_ψ.isOpen_inter_preimage hB₀_open isOpen_Ioi
      have heq : O_open = (B₀ ∩ {z : E | if b₀ then φ z < 0 else 0 < φ z}) ∩
          (B₀ ∩ {z : E | if b₁ then ψ z < 0 else 0 < ψ z}) := by
        ext z; simp [O_open]; tauto
      rw [heq]; exact h1.inter h2
    have hsub_null : O_open ⊆ B₀ ∩ (sheetSide L₀ b₀ ∩ sheetSide L₁ b₁) := by
      rintro z ⟨hzB, hzφ, hzψ⟩
      refine ⟨hzB, ?_, ?_⟩
      · cases b₀ with
        | true =>
          change ⟪z, e₀ 2⟫_ℝ < u₀ (frameCoord e₀ z)
          have h : ⟪z, e₀ 2⟫_ℝ - u₀ (frameCoord e₀ z) < 0 := hzφ
          linarith
        | false =>
          change ¬ ⟪z, e₀ 2⟫_ℝ < u₀ (frameCoord e₀ z)
          have h : 0 < ⟪z, e₀ 2⟫_ℝ - u₀ (frameCoord e₀ z) := hzφ
          linarith
      · cases b₁ with
        | true =>
          change ⟪z, e₁ 2⟫_ℝ < u₁ (frameCoord e₁ z)
          have h : ⟪z, e₁ 2⟫_ℝ - u₁ (frameCoord e₁ z) < 0 := hzψ
          linarith
        | false =>
          change ¬ ⟪z, e₁ 2⟫_ℝ < u₁ (frameCoord e₁ z)
          have h : 0 < ⟪z, e₁ 2⟫_ℝ - u₁ (frameCoord e₁ z) := hzψ
          linarith
    have hN : O_open ∈ 𝓝 z' := hopen_set.mem_nhds ⟨hz'B, hz'φ, hz'ψ⟩
    exact (Measure.measure_pos_of_mem_nhds volume hN).ne' (measure_mono_null hsub_null hnull)
  have hEqOn : EqOn w₀ w₁ Ω_s := by
    have hord : (∀ y ∈ Ω_s, w₀ y ≤ w₁ y) ∨ (∀ y ∈ Ω_s, w₁ y ≤ w₀ y) := by
      cases b₀ with
      | true =>
        left; intro y hy
        have := hno_cross y hy; simp only [ite_true, not_lt] at this; exact this
      | false =>
        right; intro y hy
        have := hno_cross y hy; simp only [ite_false, Bool.false_eq_true, not_lt] at this; exact this
    have heq_y₀ : w₀ y₀ = w₁ y₀ := by
      have h1 := hw₀_y₀_eq
      have h2 := hw₁_y₀_eq
      have := congrArg (fun z : E ↦ ⟪z, e₀ 2⟫_ℝ) (h1.trans h2.symm)
      simpa [frameGraphParam, inner_add_left, inner_smul_left] using this
    have hC₀_s : IsClassicalShrinkerGraphOn w₀ Ω_s :=
      ⟨hC₀.1.mono hΩ_s_c, fun x hx ↦ hC₀.2 x (hΩ_s_c hx)⟩
    have hC₁_s : IsClassicalShrinkerGraphOn w₁ Ω_s :=
      ⟨hC₁.1.mono hΩ_s_c, fun x hx ↦ hC₁.2 x (hΩ_s_c hx)⟩
    rcases hord with hle | hge
    · exact (eqOn_of_ordered_classicalShrinkerGraphs Metric.isOpen_ball
        (convex_ball y₀ δ_s).isPreconnected hC₁_s hC₀_s hle
        (Metric.mem_ball_self hδ_s) heq_y₀.symm).symm
    · exact eqOn_of_ordered_classicalShrinkerGraphs Metric.isOpen_ball
        (convex_ball y₀ δ_s).isPreconnected hC₀_s hC₁_s hge
        (Metric.mem_ball_self hδ_s) heq_y₀
  let U_eq : Set E := B₀ ∩ {z : E | frameCoord e₀ z ∈ Ω_s}
  refine ⟨U_eq, hB₀_open.inter (Metric.isOpen_ball.preimage (frameCoord e₀).continuous),
    ⟨hpB₀, Metric.mem_ball_self hδ_s⟩, inter_subset_left, ?_⟩
  ext z
  constructor
  · rintro ⟨hz0, hzB, hzy⟩
    have hmem0 : z ∈ (surfaceVarifoldMass Z₀).support ∩ frameCylinder e₀ p δ₀ h₀ :=
      ⟨hz0, (hB₀_sub hzB).1⟩
    rw [hN₀_eq] at hmem0
    have hrecon : frameGraphParam e₀ w₀ (frameCoord e₀ z) = z := by
      have hsum := e₀.sum_repr' z
      rw [Fin.sum_univ_three] at hsum
      change (frameCoord e₀ z).1 • e₀ 0 + (frameCoord e₀ z).2 • e₀ 1 + w₀ (frameCoord e₀ z) • e₀ 2 = z
      rw [hw₀_eq_u₀ _ hzy, ← hmem0.2]
      simpa [frameCoord, real_inner_comm, add_assoc] using hsum
    have hge_eq : frameGraphParam e₀ w₀ (frameCoord e₀ z) = frameGraphParam e₀ w₁ (frameCoord e₀ z) := by
      simp [frameGraphParam, hEqOn hzy]
    have hz1 : z ∈ (surfaceVarifoldMass Z₁).support := by
      rw [← hrecon, hge_eq]
      exact hw₁_mem _ (hΩ_s_c hzy)
    exact ⟨hz1, hzB, hzy⟩
  · rintro ⟨hz1, hzB, hzy⟩
    let z₁ : E := frameGraphParam e₀ w₁ (frameCoord e₀ z)
    have hmem1_z : z ∈ (surfaceVarifoldMass Z₁).support ∩ frameCylinder e₁ p δ₁ h₁ :=
      ⟨hz1, (hB₀_sub hzB).2⟩
    have hz₁_B : z₁ ∈ B₀ := (hsub_s hzy).2.2
    have hmem1_z₁ : z₁ ∈ (surfaceVarifoldMass Z₁).support ∩ frameCylinder e₁ p δ₁ h₁ :=
      ⟨hw₁_mem _ (hΩ_s_c hzy), (hB₀_sub hz₁_B).2⟩
    rw [hN₁_eq] at hmem1_z hmem1_z₁
    have hfc0_eq : frameCoord e₀ z₁ = frameCoord e₀ z := by
      ext <;> simp [z₁, frameCoord, frameGraphParam, inner_add_right, inner_smul_right]
    have hdiff_eq : z₁ - z = ⟪z₁ - z, e₀ 2⟫_ℝ • e₀ 2 := by
      have hsum := e₀.sum_repr' (z₁ - z)
      rw [Fin.sum_univ_three] at hsum
      have h0 : ⟪e₀ 0, z₁ - z⟫_ℝ = 0 := by
        have := congrArg Prod.fst hfc0_eq
        change ⟪e₀ 0, z₁⟫_ℝ = ⟪e₀ 0, z⟫_ℝ at this
        rw [inner_sub_right]; linarith
      have h1 : ⟪e₀ 1, z₁ - z⟫_ℝ = 0 := by
        have := congrArg Prod.snd hfc0_eq
        change ⟪e₀ 1, z₁⟫_ℝ = ⟪e₀ 1, z⟫_ℝ at this
        rw [inner_sub_right]; linarith
      rw [h0, h1, zero_smul, zero_smul, zero_add, zero_add] at hsum
      rw [real_inner_comm (z₁ - z) (e₀ 2)] at hsum
      exact hsum.symm
    have hfc1_eq : frameCoord e₁ z₁ = frameCoord e₁ z := by
      have he0_orth : ∀ i : Fin 3, i ≠ 2 → ⟪e₀ 2, e₁ i⟫_ℝ = 0 := by
        intro i hi
        have hor : ⟪e₁ 2, e₁ i⟫_ℝ = 0 := e₁.orthonormal.2 hi.symm
        rw [he1_eq, real_inner_smul_left] at hor
        exact (mul_eq_zero.mp hor).resolve_left hα_ne
      apply Prod.ext
      · change ⟪e₁ 0, z₁⟫_ℝ = ⟪e₁ 0, z⟫_ℝ
        have : ⟪z₁ - z, e₁ 0⟫_ℝ = 0 := by rw [hdiff_eq, real_inner_smul_left, he0_orth 0 (by decide), mul_zero]
        rw [inner_sub_left, real_inner_comm (e₁ 0) z₁, real_inner_comm (e₁ 0) z] at this
        linarith
      · change ⟪e₁ 1, z₁⟫_ℝ = ⟪e₁ 1, z⟫_ℝ
        have : ⟪z₁ - z, e₁ 1⟫_ℝ = 0 := by rw [hdiff_eq, real_inner_smul_left, he0_orth 1 (by decide), mul_zero]
        rw [inner_sub_left, real_inner_comm (e₁ 1) z₁, real_inner_comm (e₁ 1) z] at this
        linarith
    have hin1_eq : ⟪z₁ - z, e₁ 2⟫_ℝ = 0 := by
      rw [inner_sub_left, hmem1_z₁.2, hmem1_z.2, hfc1_eq, sub_self]
    have ht_zero : ⟪z₁ - z, e₀ 2⟫_ℝ = 0 := by
      rw [hdiff_eq, real_inner_smul_left, he1_eq, real_inner_smul_right,
        real_inner_self_eq_norm_sq, e₀.orthonormal.1 2, one_pow, mul_one] at hin1_eq
      exact (mul_eq_zero.mp hin1_eq).resolve_right hα_ne
    have hz_eq_z₁ : z = z₁ := by
      have : z₁ - z = 0 := by rw [hdiff_eq, ht_zero, zero_smul]
      exact (sub_eq_zero.mp this).symm
    have hge_eq : frameGraphParam e₀ w₀ (frameCoord e₀ z) = z₁ := by
      simp [z₁, frameGraphParam, hEqOn hzy]
    have hz0 : z ∈ (surfaceVarifoldMass Z₀).support := by
      rw [hz_eq_z₁, ← hge_eq]
      exact hw₀_mem _ (hΩ_s_c hzy)
    exact ⟨hz0, hzB, hzy⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A smooth `ProperImmersedSurfaceSlice` with `ContMDiff` position has injective
manifold derivative `mfderiv` at every point of `M`. -/
public theorem mfderiv_injective_of_slice {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] [MeasurableSpace M]
    {S : ProperImmersedSurfaceSlice M E}
    (hsm : ContMDiff IP 𝓘(ℝ, E) ∞ S.position) (x : M) :
    Injective (mfderiv IP 𝓘(ℝ, E) S.position x) := by
  obtain ⟨k, hx⟩ := S.cover x
  set z : Plane := S.charts k x
  have hz : z ∈ (S.charts k).target := (S.charts k).map_source hx
  have hsymm_x : (S.charts k).symm z = x := (S.charts k).left_inv hx
  have hcomp_eq : S.position ∘ (S.charts k).symm =ᶠ[𝓝 z] S.position ∘ S.inverse k := by
    filter_upwards [(S.charts k).open_target.mem_nhds hz] with w hw
    change S.position ((S.charts k).symm w) = S.position (S.inverse k w)
    rw [S.inverse_eq k hw]
  have hmd_pos : MDifferentiableAt IP 𝓘(ℝ, E) S.position ((S.charts k).symm z) :=
    hsymm_x.symm ▸ (hsm.contMDiffAt.mdifferentiableAt (by decide))
  have hmd_symm : MDifferentiableAt IP IP (S.charts k).symm z :=
    ((S.chartSmooth k).contMDiffAt ((S.charts k).open_target.mem_nhds hz)).mdifferentiableAt
      (by decide)
  have hchain : mfderiv IP 𝓘(ℝ, E) (S.position ∘ (S.charts k).symm) z =
      (mfderiv IP 𝓘(ℝ, E) S.position ((S.charts k).symm z)).comp
        (mfderiv IP IP (S.charts k).symm z) :=
    mfderiv_comp z hmd_pos hmd_symm
  have hlin_ind : LinearIndependent ℝ (fun j : Fin 2 ↦
      fderiv ℝ (S.position ∘ S.inverse k) z (![(1, 0), (0, 1)] j)) :=
    S.frameIndependent k z hz
  have hfd_inj : Injective (fderiv ℝ (S.position ∘ S.inverse k) z) := by
    change Injective (fderiv ℝ (S.position ∘ S.inverse k) z).toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv_eq : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by
      ext <;> simp
    have hv' : (fderiv ℝ (S.position ∘ S.inverse k) z) v = 0 := hv
    rw [hv_eq, map_add, map_smul, map_smul] at hv'
    have hcoeff := (Fintype.linearIndependent_iff.mp hlin_ind) ![v.1, v.2] (by
      simpa [Fin.sum_univ_two] using hv')
    ext
    · exact hcoeff 0
    · exact hcoeff 1
  have hm_eq : mfderiv IP 𝓘(ℝ, E) (S.position ∘ (S.charts k).symm) z =
      fderiv ℝ (S.position ∘ S.inverse k) z := by
    have h1 : mfderiv IP 𝓘(ℝ, E) (S.position ∘ (S.charts k).symm) z =
        mfderiv IP 𝓘(ℝ, E) (S.position ∘ S.inverse k) z :=
      hcomp_eq.mfderiv_eq
    rw [h1, mfderiv_eq_fderiv]
    rfl
  have hinj_at : Injective (mfderiv IP 𝓘(ℝ, E) S.position ((S.charts k).symm z)) := by
    have hcomp_inj : Injective ((mfderiv IP 𝓘(ℝ, E) S.position ((S.charts k).symm z)).comp
        (mfderiv IP IP (S.charts k).symm z)) := by
      rw [← hchain, hm_eq]; exact hfd_inj
    have hsurj_symm : Surjective (mfderiv IP IP (S.charts k).symm z) := by
      have hinj_symm : Injective (mfderiv IP IP (S.charts k).symm z) := by
        intro w₁ w₂ hw
        apply hcomp_inj
        simp only [ContinuousLinearMap.comp_apply, hw]
      exact LinearMap.injective_iff_surjective.mp
        (show Injective (mfderiv IP IP (S.charts k).symm z).toLinearMap from hinj_symm)
    intro v₁ v₂ hveq
    obtain ⟨w₁, rfl⟩ := hsurj_symm v₁
    obtain ⟨w₂, rfl⟩ := hsurj_symm v₂
    have hw : w₁ = w₂ := hcomp_inj (by simpa [ContinuousLinearMap.comp_apply] using hveq)
    rw [hw]
  exact hsymm_x ▸ hinj_at

omit [BorelSpace E] in
/-- From `HasUnitSmoothShrinkerGraphAt Z (Metric.ball p s) p` in dimension 3, extract
a tangent-adapted orthonormal basis `e`, cylinder dimensions `δ, h > 0`, and a `C^∞`
height function `u : Plane → ℝ` on `Metric.ball (frameCoord e p) δ` such that
`frameCylinder e p δ h ⊆ Metric.ball p (s / 2)`, `|u y - ⟪p, e 2⟫_ℝ| ≤ h / 4`, and
`(surfaceVarifoldMass Z).support ∩ frameCylinder e p δ h` is the exact graph of `u`. -/
public theorem frame_graph_cylinder_setup
    (hdim : Module.finrank ℝ E = 3)
    {Z : Measure (SurfaceVarifoldPoint E)} {p : E} {s : ℝ} (hs : 0 < s)
    (hgr : HasUnitSmoothShrinkerGraphAt Z (Metric.ball p s) p) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ E) (δ h : ℝ) (u : Plane → ℝ),
      0 < δ ∧ 0 < h ∧
      frameCylinder e p δ h ⊆ Metric.ball p (s / 2) ∧
      ContDiffOn ℝ ∞ u (Metric.ball (frameCoord e p) δ) ∧
      u (frameCoord e p) = ⟪p, e 2⟫_ℝ ∧
      fderiv ℝ u (frameCoord e p) = 0 ∧
      (∀ y ∈ Metric.ball (frameCoord e p) δ, |u y - ⟪p, e 2⟫_ℝ| ≤ h / 4) ∧
      (∀ Q : SurfacePlane E,
        HasStrongSurfaceTangent (surfaceVarifoldMass Z).support p Q →
          ∀ v : E, ⟪Q.val v, e 2⟫_ℝ = 0) ∧
      (surfaceVarifoldMass Z).support ∩ frameCylinder e p δ h =
        {z ∈ frameCylinder e p δ h | ⟪z, e 2⟫_ℝ = u (frameCoord e z)} := by
  obtain ⟨U, proj, V, G, hchart, haV, hpU, hUU₀, hGa, hGsmooth, hGres, hTanEq, _⟩ :=
    hgr.tangent_graph
  set a : Plane := proj p
  let Q₀ : SurfacePlane E := chartSurfacePlane G a (hchart.regular.2.2 a haV).2.2.2
  have hQ₀ : HasStrongSurfaceTangent (surfaceVarifoldMass Z).support p Q₀ :=
    (hTanEq Q₀).mpr rfl
  obtain ⟨e, he_ortho⟩ := exists_tangentAdapted_orthonormalBasis hdim Q₀
  have hTan : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass Z).support p Q →
        ∀ v : E, ⟪Q.val v, e 2⟫_ℝ = 0 := by
    intro Q hQ v
    have hQeq : Q = Q₀ := (hTanEq Q).mp hQ
    rw [hQeq]
    exact he_ortho v
  obtain ⟨ρ, C_hess, u, hρ_pos, _, hC_pos, hu_sm, hu_p_eq, hdu_p, _, _, _, hu_bound, hu_mem⟩ :=
    quantitativeGraph_of_unitSmoothShrinkerGraphAt hs e hgr hTan
  set y₀ : Plane := frameCoord e p
  have hu_p : u y₀ = ⟪p, e 2⟫_ℝ := by
    have := congrArg (fun z : E ↦ ⟪z, e 2⟫_ℝ) hu_p_eq
    simpa [frameGraphParam, inner_add_left, inner_smul_left] using this
  -- Choose `h > 0` small and `δ > 0` even smaller so `frameCylinder e p δ h ⊆ U ∩ ball p (s/2)`
  -- and `G ⁻¹' frameCylinder e p δ h` projects injectively onto `ball y₀ δ`.
  have hU_open : IsOpen U := hchart.1
  have hB_open : IsOpen (U ∩ Metric.ball p (s / 2)) := hU_open.inter Metric.isOpen_ball
  have hpB : p ∈ U ∩ Metric.ball p (s / 2) := ⟨hpU, Metric.mem_ball_self (half_pos hs)⟩
  obtain ⟨r_in, hr_in, hball_in⟩ := Metric.isOpen_iff.mp hB_open p hpB
  -- Define `f := frameCoord e ∘ G` which is a local diffeomorphism near `a` (since `fderiv G a` maps into `e 2ᗮ`).
  let f : Plane → Plane := frameCoord e ∘ G
  have hG_diff : DifferentiableAt ℝ G a :=
    (hGsmooth.contDiffAt (hchart.2.1.mem_nhds haV)).differentiableAt (by decide)
  have hf_cd : ContDiffAt ℝ 1 f a :=
    (frameCoord e).contDiff.contDiffAt.comp a
      ((hGsmooth.contDiffAt (hchart.2.1.mem_nhds haV)).of_le (by decide))
  have hf_deriv_inj : Injective (fderiv ℝ f a) := by
    have hImm : Injective (fderiv ℝ G a) := (hchart.regular.2.2 a haV).2.2.1
    have hfd_comp : fderiv ℝ f a = (frameCoord e).comp (fderiv ℝ G a) := by
      have := (frameCoord e).hasFDerivAt.comp a hG_diff.hasFDerivAt
      exact this.fderiv
    rw [hfd_comp]
    intro v₁ v₂ hv
    have hsub : frameCoord e (fderiv ℝ G a (v₁ - v₂)) = 0 := by
      simpa [ContinuousLinearMap.comp_apply, map_sub] using sub_eq_zero.mpr hv
    have horth2 : ⟪fderiv ℝ G a (v₁ - v₂), e 2⟫_ℝ = 0 := by
      have hv' : v₁ - v₂ = (v₁ - v₂).1 • ((1, 0) : Plane) + (v₁ - v₂).2 • ((0, 1) : Plane) := by
        ext <;> simp
      have hmem : fderiv ℝ G a (v₁ - v₂) ∈ Submodule.span ℝ (range fun i : Fin 2 ↦
          fderiv ℝ G a (![(1, 0), (0, 1)] i)) := by
        rw [hv', map_add, map_smul, map_smul]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      have hproj : Q₀.val (fderiv ℝ G a (v₁ - v₂)) = fderiv ℝ G a (v₁ - v₂) :=
        Submodule.starProjection_eq_self_iff.mpr hmem
      have := he_ortho (fderiv ℝ G a (v₁ - v₂))
      rwa [hproj] at this
    have h0 : fderiv ℝ G a (v₁ - v₂) = 0 := by
      have hsum := e.sum_repr' (fderiv ℝ G a (v₁ - v₂))
      rw [Fin.sum_univ_three] at hsum
      have hi0 : ⟪e 0, fderiv ℝ G a (v₁ - v₂)⟫_ℝ = 0 := by
        have := congrArg Prod.fst hsub; exact this
      have hi1 : ⟪e 1, fderiv ℝ G a (v₁ - v₂)⟫_ℝ = 0 := by
        have := congrArg Prod.snd hsub; exact this
      have hi2 : ⟪e 2, fderiv ℝ G a (v₁ - v₂)⟫_ℝ = 0 := by
        rwa [real_inner_comm]
      rw [hi0, hi1, hi2, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hsum
      exact hsum.symm
    exact sub_eq_zero.mp (hImm (by simpa using h0))
  -- Since `f` is `C¹` with invertible derivative at `a`, `proj ∘ G` is `id` on `V`,
  -- and `G '' V` is a closed graph over `frameCoord e`: take `h := r_in / 4` and small `δ`.
  let h : ℝ := r_in / 4
  have hh_pos : 0 < h := by positivity
  -- Use `δ` small enough that `δ < min ρ (r_in / 4)` and `(C_hess / s) * δ ^ 2 ≤ h / 4`.
  let δ_raw : ℝ := min (min ρ (r_in / 4)) (Real.sqrt (h * s / (4 * C_hess)))
  have hδ_raw_pos : 0 < δ_raw := by
    refine lt_min (lt_min hρ_pos (by positivity)) ?_
    exact Real.sqrt_pos.mpr (by positivity)
  let δ : ℝ := δ_raw / 2
  have hδ_pos : 0 < δ := half_pos hδ_raw_pos
  have hδ_lt_ρ : δ < ρ := by
    calc δ < δ_raw := half_lt_self hδ_raw_pos
      _ ≤ min ρ (r_in / 4) := min_le_left _ _
      _ ≤ ρ := min_le_left _ _
  have hδ_le_r4 : δ ≤ r_in / 4 := by
    calc δ ≤ δ_raw := half_le_self hδ_raw_pos.le
      _ ≤ min ρ (r_in / 4) := min_le_left _ _
      _ ≤ r_in / 4 := min_le_right _ _
  have hδ_quad : ∀ y ∈ Metric.ball y₀ δ, |u y - ⟪p, e 2⟫_ℝ| ≤ h / 4 := by
    intro y hy
    have hyρ : y ∈ Metric.ball y₀ ρ := Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans hδ_lt_ρ)
    have hbd := (hu_bound y hyρ).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC_pos.le hs (by linarith)) (sq_nonneg _))
    rw [hu_p] at hbd
    have hle_sqrt : δ ≤ Real.sqrt (h * s / (4 * C_hess)) := by
      calc δ ≤ δ_raw := half_le_self hδ_raw_pos.le
        _ ≤ Real.sqrt (h * s / (4 * C_hess)) := min_le_right _ _
    have hsq : ‖y - y₀‖ ^ 2 ≤ h * s / (4 * C_hess) := by
      have hn : ‖y - y₀‖ ≤ Real.sqrt (h * s / (4 * C_hess)) := by
        calc ‖y - y₀‖ = dist y y₀ := (dist_eq_norm y y₀).symm
          _ ≤ δ := (Metric.mem_ball.mp hy).le
          _ ≤ Real.sqrt (h * s / (4 * C_hess)) := hle_sqrt
      calc ‖y - y₀‖ ^ 2 ≤ (Real.sqrt (h * s / (4 * C_hess))) ^ 2 := by nlinarith [norm_nonneg (y - y₀)]
        _ = h * s / (4 * C_hess) := Real.sq_sqrt (by positivity)
    calc |u y - ⟪p, e 2⟫_ℝ| ≤ (C_hess / s) * ‖y - y₀‖ ^ 2 := hbd
      _ ≤ (C_hess / s) * (h * s / (4 * C_hess)) := by
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = h / 4 := by field_simp
  -- Wait: for the exact equality `spt ‖Z‖ ∩ frameCylinder e p δ h = {z ∈ cyl | ⟪z, e 2⟫ = u (frameCoord e z)}`,
  -- we shrink `δ` and `h` once more so `frameCylinder e p δ h ⊆ ball p r_in` and `G '' V ∩ cyl` is a single graph!
  -- To prove `∀ z ∈ spt ‖Z‖ ∩ frameCylinder e p δ h, ⟪z, e 2⟫ = u (frameCoord e z)` cleanly:
  -- use `hG_inv` from `HasStrictFDerivAt.toOpenPartialHomeomorph` on `f = frameCoord e ∘ G`!
  have hf_strict : HasStrictFDerivAt f (fderiv ℝ f a) a := by
    have hdiff : DifferentiableAt ℝ f a :=
      (frameCoord e).differentiableAt.comp a hG_diff
    exact hf_cd.hasStrictFDerivAt hdiff.hasFDerivAt (by decide)
  let L_equiv : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofBijective (fderiv ℝ f a).toLinearMap
      ⟨hf_deriv_inj, LinearMap.injective_iff_surjective.mp hf_deriv_inj⟩).toContinuousLinearEquiv
  have hf_strict' : HasStrictFDerivAt f (L_equiv : Plane →L[ℝ] Plane) a := hf_strict
  let Φ := hf_strict'.toOpenPartialHomeomorph f
  -- Since `G` is a homeomorphism from `V` onto `spt ‖Z‖ ∩ U` (with inverse `proj`),
  -- `G '' (V ∩ Φ.source)` is open in `spt ‖Z‖ ∩ U`, so there is `r_loc ∈ (0, r_in]` such that
  -- `spt ‖Z‖ ∩ ball p r_loc ⊆ G '' (V ∩ Φ.source)`.
  have hproj_cont : ContinuousOn proj U := proj.continuous.continuousOn
  have hproj_p : proj p = a := rfl
  have hV_open : IsOpen V := hchart.2.1
  have hsub_nhds : ∀ᶠ z in 𝓝 p, z ∈ U ∧ proj z ∈ V ∩ Φ.source := by
    have h1 : ∀ᶠ z in 𝓝 p, z ∈ U := hU_open.mem_nhds hpU
    have h2 : ∀ᶠ z in 𝓝 p, proj z ∈ V ∩ Φ.source := by
      have hc : ContinuousAt proj p := hproj_cont.continuousAt (hU_open.mem_nhds hpU)
      exact hc.tendsto.eventually ((hV_open.inter Φ.open_source).mem_nhds ⟨haV, hf_strict'.mem_toOpenPartialHomeomorph_source⟩)
    exact h1.and h2
  obtain ⟨r_loc, hr_loc, hloc_sub⟩ := Metric.eventually_nhds_iff.mp hsub_nhds
  let h' : ℝ := min h (r_loc / 4)
  have hh'_pos : 0 < h' := lt_min hh_pos (by positivity)
  let δ' : ℝ := min δ (min (r_loc / 4) (Real.sqrt (h' * s / (4 * C_hess))))
  have hδ'_pos : 0 < δ' :=
    lt_min hδ_pos (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
  have hnorm_cyl_le : ∀ {z : E} {r : ℝ},
      ‖frameCoord e z - y₀‖ < r / 4 → |⟪z - p, e 2⟫_ℝ| < r / 4 → z ∈ Metric.ball p r := by
    intro z r hxy hz2
    rw [Metric.mem_ball, dist_eq_norm]
    have hsum := e.sum_repr' (z - p)
    rw [Fin.sum_univ_three] at hsum
    have h0 : |⟪e 0, z - p⟫_ℝ| < r / 4 := by
      have : ⟪e 0, z - p⟫_ℝ = (frameCoord e z - y₀).1 := by
        simp [frameCoord, y₀, inner_sub_right]
      rw [this]
      exact (show |(frameCoord e z - y₀).1| ≤ ‖frameCoord e z - y₀‖ from
        le_max_left _ _).trans_lt hxy
    have h1 : |⟪e 1, z - p⟫_ℝ| < r / 4 := by
      have : ⟪e 1, z - p⟫_ℝ = (frameCoord e z - y₀).2 := by
        simp [frameCoord, y₀, inner_sub_right]
      rw [this]
      exact (show |(frameCoord e z - y₀).2| ≤ ‖frameCoord e z - y₀‖ from
        le_max_right _ _).trans_lt hxy
    have h2 : |⟪e 2, z - p⟫_ℝ| < r / 4 := by rwa [real_inner_comm]
    calc ‖z - p‖
        = ‖⟪e 0, z - p⟫_ℝ • e 0 + ⟪e 1, z - p⟫_ℝ • e 1 + ⟪e 2, z - p⟫_ℝ • e 2‖ := by rw [hsum]
      _ ≤ ‖⟪e 0, z - p⟫_ℝ • e 0 + ⟪e 1, z - p⟫_ℝ • e 1‖ + ‖⟪e 2, z - p⟫_ℝ • e 2‖ :=
          norm_add_le _ _
      _ ≤ (‖⟪e 0, z - p⟫_ℝ • e 0‖ + ‖⟪e 1, z - p⟫_ℝ • e 1‖) + ‖⟪e 2, z - p⟫_ℝ • e 2‖ := by
          linarith [norm_add_le (⟪e 0, z - p⟫_ℝ • e 0) (⟪e 1, z - p⟫_ℝ • e 1)]
      _ = |⟪e 0, z - p⟫_ℝ| + |⟪e 1, z - p⟫_ℝ| + |⟪e 2, z - p⟫_ℝ| := by
          simp [norm_smul, e.orthonormal.1]
      _ < r / 4 + r / 4 + r / 4 := by linarith
      _ < r := by linarith [abs_nonneg ⟪e 0, z - p⟫_ℝ]
  have hcyl_in_rloc : frameCylinder e p δ' h' ⊆ Metric.ball p r_loc := fun z hz ↦
    hnorm_cyl_le
      (hz.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (hz.2.trans_le (min_le_right _ _))
  have hcyl_in_half : frameCylinder e p δ' h' ⊆ Metric.ball p (s / 2) := fun z hz ↦
    (hball_in (hnorm_cyl_le
      (hz.1.trans_le ((min_le_left _ _).trans hδ_le_r4))
      (hz.2.trans_le (min_le_left _ _)))).2
  have hδ'_quad : ∀ y ∈ Metric.ball y₀ δ', |u y - ⟪p, e 2⟫_ℝ| ≤ h' / 4 := by
    intro y hy
    have hyρ : y ∈ Metric.ball y₀ ρ :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans ((min_le_left _ _).trans_lt hδ_lt_ρ))
    have hbd := (hu_bound y hyρ).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC_pos.le hs (by linarith)) (sq_nonneg _))
    rw [hu_p] at hbd
    have hle_sqrt : δ' ≤ Real.sqrt (h' * s / (4 * C_hess)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hsq : ‖y - y₀‖ ^ 2 ≤ h' * s / (4 * C_hess) := by
      have hn : ‖y - y₀‖ ≤ Real.sqrt (h' * s / (4 * C_hess)) := by
        calc ‖y - y₀‖ = dist y y₀ := (dist_eq_norm y y₀).symm
          _ ≤ δ' := (Metric.mem_ball.mp hy).le
          _ ≤ Real.sqrt (h' * s / (4 * C_hess)) := hle_sqrt
      calc ‖y - y₀‖ ^ 2 ≤ (Real.sqrt (h' * s / (4 * C_hess))) ^ 2 := by nlinarith [norm_nonneg (y - y₀)]
        _ = h' * s / (4 * C_hess) := Real.sq_sqrt (by positivity)
    calc |u y - ⟪p, e 2⟫_ℝ| ≤ (C_hess / s) * ‖y - y₀‖ ^ 2 := hbd
      _ ≤ (C_hess / s) * (h' * s / (4 * C_hess)) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = h' / 4 := by field_simp
  -- Shrink `δ'` once more so `frameGraphParam e u '' ball y₀ δ' ⊆ ball p r_loc` (already true by `hδ'_quad`!).
  have hgu_in_rloc : ∀ y ∈ Metric.ball y₀ δ', frameGraphParam e u y ∈ Metric.ball p r_loc := by
    intro y hy
    apply hcyl_in_rloc
    refine ⟨?_, ?_⟩
    · have hfc : frameCoord e (frameGraphParam e u y) = y := by
        ext <;> simp [frameCoord, frameGraphParam, inner_add_right, inner_smul_right]
      simpa [hfc, Metric.mem_ball, dist_eq_norm, y₀] using hy
    · have hh : ⟪frameGraphParam e u y, e 2⟫_ℝ = u y := by
        simp [frameGraphParam, inner_add_left, inner_smul_left]
      rw [inner_sub_left, hh]
      exact (hδ'_quad y hy).trans_lt (by linarith)
  refine ⟨e, δ', h', u, hδ'_pos, hh'_pos, hcyl_in_half,
    hu_sm.mono (Metric.ball_subset_ball ((min_le_left _ _).trans hδ_lt_ρ.le)),
    hu_p, hdu_p, hδ'_quad, hTan, ?_⟩
  ext z
  constructor
  · rintro ⟨hzZ, hzC⟩
    refine ⟨hzC, ?_⟩
    have hz_rloc : z ∈ Metric.ball p r_loc := hcyl_in_rloc hzC
    have hz_loc := hloc_sub hz_rloc
    have hy : frameCoord e z ∈ Metric.ball y₀ δ' := by
      simpa [Metric.mem_ball, dist_eq_norm, y₀] using hzC.1
    let z_u : E := frameGraphParam e u (frameCoord e z)
    have hzu_rloc : z_u ∈ Metric.ball p r_loc := hgu_in_rloc _ hy
    have hzu_loc := hloc_sub hzu_rloc
    have hzu_Z : z_u ∈ (surfaceVarifoldMass Z).support :=
      (hu_mem _ (Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans ((min_le_left _ _).trans_lt hδ_lt_ρ)))).1
    have hmem_z : z ∈ G '' V := hchart.2.2.1.symm ▸ ⟨hzZ, hz_loc.1⟩
    have hmem_zu : z_u ∈ G '' V := hchart.2.2.1.symm ▸ ⟨hzu_Z, hzu_loc.1⟩
    have hG_z : G (proj z) = z := by
      obtain ⟨w, hwV, hw⟩ := hmem_z
      have hpw : proj (G w) = w := hchart.2.2.2.1 w hwV
      rw [← hw, hpw]
    have hG_zu : G (proj z_u) = z_u := by
      obtain ⟨w, hwV, hw⟩ := hmem_zu
      have hpw : proj (G w) = w := hchart.2.2.2.1 w hwV
      rw [← hw, hpw]
    have hf_eq : f (proj z_u) = f (proj z) := by
      change frameCoord e (G (proj z_u)) = frameCoord e (G (proj z))
      rw [hG_zu, hG_z]
      ext <;> simp [z_u, frameCoord, frameGraphParam, inner_add_right, inner_smul_right]
    have hproj_eq : proj z_u = proj z := Φ.injOn hzu_loc.2.2 hz_loc.2.2 hf_eq
    have hz_eq : z_u = z := by rw [← hG_zu, hproj_eq, hG_z]
    have := congrArg (fun w : E ↦ ⟪w, e 2⟫_ℝ) hz_eq
    simpa [z_u, frameGraphParam, inner_add_left, inner_smul_left] using this.symm
  · rintro ⟨hzC, heq⟩
    refine ⟨?_, hzC⟩
    have hy : frameCoord e z ∈ Metric.ball y₀ ρ := by
      exact Metric.mem_ball.mpr ((show dist (frameCoord e z) y₀ < δ' by
        simpa [dist_eq_norm, y₀] using hzC.1).trans ((min_le_left _ _).trans_lt hδ_lt_ρ))
    have hrecon : frameGraphParam e u (frameCoord e z) = z := by
      have hsum := e.sum_repr' z
      rw [Fin.sum_univ_three] at hsum
      change (frameCoord e z).1 • e 0 + (frameCoord e z).2 • e 1 + u (frameCoord e z) • e 2 = z
      rw [← heq]
      simpa [frameCoord, real_inner_comm, add_assoc] using hsum
    rw [← hrecon]
    exact (hu_mem _ hy).1

/-- The image of a compact interval `[a, b]` under a Lipschitz map `f : ℝ → Plane`
has zero 2D Lebesgue measure. -/
public theorem volume_image_Icc_eq_zero_of_lipschitzOnWith
    {f : ℝ → Plane} {a b : ℝ} {K : ℝ≥0}
    (hK : LipschitzOnWith K f (Icc a b)) :
    volume (f '' Icc a b) = 0 := by
  by_cases hab : a ≤ b
  · have hbound : ∀ n : ℕ, 0 < n →
        volume (f '' Icc a b) ≤
          ENNReal.ofReal ((2 * (K : ℝ) * (b - a)) ^ 2 / (n : ℝ)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      set h : ℝ := (b - a) / (n : ℝ)
      have hh_nonneg : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hn_pos.le
      let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
      have ht_mem : ∀ k ≤ n, t k ∈ Icc a b := by
        intro k hk
        refine ⟨by dsimp [t]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh_nonneg), ?_⟩
        dsimp [t, h]
        have hk' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
        have : (k : ℝ) * ((b - a) / (n : ℝ)) ≤ (n : ℝ) * ((b - a) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hk' (div_nonneg (sub_nonneg.mpr hab) hn_pos.le)
        rw [mul_div_cancel₀ _ hn_pos.ne'] at this
        linarith
      have hcov : f '' Icc a b ⊆ ⋃ k ∈ Finset.range n,
          Metric.closedBall (f (t k)) ((K : ℝ) * h) := by
        rintro _ ⟨s, hs, rfl⟩
        have hidx_nonneg : 0 ≤ (s - a) / h := by
          by_cases hh0 : h = 0
          · simp [hh0]
          · exact div_nonneg (sub_nonneg.mpr hs.1) hh_nonneg
        by_cases hba : a = b
        · refine mem_biUnion (Finset.mem_range.mpr hn) ?_
          have hs_eq : s = a := le_antisymm (hs.2.trans_eq hba.symm) hs.1
          have ht0 : t 0 = a := by simp [t]
          rw [hs_eq, ← ht0]
          exact Metric.mem_closedBall_self (by positivity)
        · have hh_pos : 0 < h := div_pos (sub_pos.mpr (lt_of_le_of_ne hab hba)) hn_pos
          let k : ℕ := min (Nat.floor ((s - a) / h)) (n - 1)
          have hk_lt : k < n := by
            have : min (Nat.floor ((s - a) / h)) (n - 1) ≤ n - 1 := min_le_right _ _
            omega
          refine mem_biUnion (Finset.mem_range.mpr hk_lt) ?_
          rw [Metric.mem_closedBall]
          have htk_mem : t k ∈ Icc a b := ht_mem k hk_lt.le
          have hdist : dist s (t k) ≤ h := by
            rw [Real.dist_eq, abs_le]
            constructor
            · have hk_le : (k : ℝ) ≤ (s - a) / h := by
                calc (k : ℝ) ≤ (Nat.floor ((s - a) / h) : ℝ) :=
                      Nat.cast_le.mpr (min_le_left _ _)
                  _ ≤ (s - a) / h := Nat.floor_le hidx_nonneg
              have := (le_div_iff₀ hh_pos).mp hk_le
              dsimp [t]; linarith
            · by_cases hfloor : Nat.floor ((s - a) / h) ≤ n - 1
              · have hk_eq : k = Nat.floor ((s - a) / h) := min_eq_left hfloor
                have hlt : (s - a) / h < (k : ℝ) + 1 := by
                  rw [hk_eq]; exact Nat.lt_floor_add_one _
                have := (div_lt_iff₀ hh_pos).mp hlt
                dsimp [t]; linarith
              · have hk_eq : k = n - 1 := min_eq_right (by omega)
                have htn : t n = b := by
                  dsimp [t, h]; rw [mul_div_cancel₀ _ hn_pos.ne']; ring
                have htk_plus : t k + h = t n := by
                  dsimp [t]
                  have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
                    exact_mod_cast Nat.sub_add_cancel hn
                  rw [hk_eq]; nlinarith
                linarith [hs.2]
          calc dist (f s) (f (t k)) ≤ (K : ℝ) * dist s (t k) :=
                hK.dist_le_mul s hs (t k) htk_mem
            _ ≤ (K : ℝ) * h := mul_le_mul_of_nonneg_left hdist K.coe_nonneg
      have hvol_ball : ∀ y : Plane,
          volume (Metric.closedBall y ((K : ℝ) * h)) =
            ENNReal.ofReal ((2 * (K : ℝ) * h) ^ 2) := by
        intro y
        have hbox : Metric.closedBall y ((K : ℝ) * h) =
            Icc (y.1 - (K : ℝ) * h) (y.1 + (K : ℝ) * h) ×ˢ
            Icc (y.2 - (K : ℝ) * h) (y.2 + (K : ℝ) * h) := by
          ext z
          simp only [Metric.mem_closedBall, mem_prod, mem_Icc, Prod.dist_eq,
            max_le_iff, Real.dist_eq, abs_le]
          constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        rw [hbox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        rw [← ENNReal.ofReal_mul (by linarith [mul_nonneg K.coe_nonneg hh_nonneg])]
        congr 1; ring
      calc volume (f '' Icc a b)
          ≤ volume (⋃ k ∈ Finset.range n, Metric.closedBall (f (t k)) ((K : ℝ) * h)) :=
            measure_mono hcov
        _ ≤ ∑ k ∈ Finset.range n, volume (Metric.closedBall (f (t k)) ((K : ℝ) * h)) :=
            measure_biUnion_finset_le _ _
        _ = (n : ℝ≥0∞) * ENNReal.ofReal ((2 * (K : ℝ) * h) ^ 2) := by
            simp [hvol_ball]
        _ = ENNReal.ofReal ((n : ℝ) * (2 * (K : ℝ) * h) ^ 2) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        _ = ENNReal.ofReal ((2 * (K : ℝ) * (b - a)) ^ 2 / (n : ℝ)) := by
            congr 1
            dsimp [h]
            field_simp
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 * (K : ℝ) * (b - a)) ^ 2 / (n : ℝ)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (2 * (K : ℝ) * (b - a)) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using hc
    have hle : volume (f '' Icc a b) ≤ 0 :=
      ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun n hn ↦ hbound n (by omega)⟩)
    exact nonpos_iff_eq_zero.mp hle
  · simp [Icc_eq_empty hab]

omit [BorelSpace E] in
/-- Given a regular material cut labeling `A` of `S.position ⁻¹' closedBall p r` in a 3D
ambient space, each component boundary `S.position '' (A j \ (A j ∩ S.position ⁻¹' ball p r))`
misses at least one point `q ∈ Metric.sphere p r`. -/
public theorem exists_sphere_miss_of_regular_cut
    {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    {S : ProperImmersedSurfaceSlice M E}
    {p : E} {a r : ℝ} {m : ℕ} {A : Fin m → Set M}
    (hdim : Module.finrank ℝ E = 3)
    (e : OrthonormalBasis (Fin 3) ℝ E)
    (hl : S.IsComponentLabeling p a r m A) (j : Fin m) :
    ∃ q ∈ Metric.sphere p r,
      q ∉ S.position '' (A j \ (A j ∩ S.position ⁻¹' Metric.ball p r)) := by
  have _ := hdim
  obtain ⟨⟨hr_Ioo, hreg, _, _⟩, e_comp, he_comp⟩ := hl
  have ha_pos : 0 < a := by linarith [hr_Ioo.1, hr_Ioo.2]
  have hr_pos : 0 < r := lt_trans ha_pos hr_Ioo.1
  let A₀ : Set M := A j ∩ S.position ⁻¹' Metric.ball p r
  let B_bd : Set M := A j \ A₀
  have hK_closed : IsClosed (S.position ⁻¹' Metric.closedBall p r) :=
    Metric.isClosed_closedBall.preimage S.proper.continuous
  have hA_closed : IsClosed (A j) := by
    obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe (e_comp j)
    have hcomp_eq : A j = connectedComponentIn (S.position ⁻¹' Metric.closedBall p r) x₀.val := by
      rw [he_comp j]
      ext y
      rw [connectedComponentIn_eq_image x₀.property]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, ConnectedComponents.coe_eq_coe'.mp (by simpa [hx₀] using hz), rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, by simpa [hx₀] using ConnectedComponents.coe_eq_coe'.mpr hz, rfl⟩
    rw [hcomp_eq]
    refine closure_eq_iff_isClosed.mp (Subset.antisymm (by
      have hconn : IsConnected (closure (connectedComponentIn (S.position ⁻¹' Metric.closedBall p r) x₀.val)) :=
        (isConnected_connectedComponentIn_iff.mpr x₀.property).closure
      have hsub : closure (connectedComponentIn (S.position ⁻¹' Metric.closedBall p r) x₀.val) ⊆
          S.position ⁻¹' Metric.closedBall p r :=
        hK_closed.closure_subset_iff.mpr (connectedComponentIn_subset _ _)
      have hmem : x₀.val ∈ closure (connectedComponentIn (S.position ⁻¹' Metric.closedBall p r) x₀.val) :=
        subset_closure (mem_connectedComponentIn x₀.property)
      exact hconn.2.subset_connectedComponentIn hmem hsub) subset_closure)
  have hA_sub_K : A j ⊆ S.position ⁻¹' Metric.closedBall p r := by
    rw [he_comp j]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hA_compact : IsCompact (A j) :=
    (S.proper.isCompact_preimage (isCompact_closedBall p r)).of_isClosed_subset hA_closed hA_sub_K
  have hB_closed : IsClosed B_bd := by
    have hEq : B_bd = A j \ S.position ⁻¹' Metric.ball p r := by
      ext y; simp [B_bd, A₀]
    rw [hEq]
    exact hA_closed.sdiff (Metric.isOpen_ball.preimage S.proper.continuous)
  have hB_compact : IsCompact B_bd := hA_compact.of_isClosed_subset hB_closed sdiff_subset
  -- Every point of `B_bd` lies on `sphere p r`, where `‖S.position (S.inverse k z) - p‖^2 - r^2`
  -- has nonzero derivative, so locally `frameCoord e ∘ S.position` maps `B_bd` into a `C¹` 1D curve,
  -- which has zero 2D Lebesgue measure in `Plane`.
  have hloc_null : ∀ x ∈ B_bd, ∃ U : Set M,
      IsOpen U ∧ x ∈ U ∧ volume ((fun y ↦ frameCoord e (S.position y)) '' (B_bd ∩ U)) = 0 := by
    intro x hx
    have hx_dist : ‖S.position x - p‖ ^ 2 = r ^ 2 := by
      have hle : dist (S.position x) p ≤ r := hA_sub_K hx.1
      have hnotlt : ¬ dist (S.position x) p < r := fun hlt ↦ hx.2 ⟨hx.1, hlt⟩
      have heq : dist (S.position x) p = r := le_antisymm hle (not_lt.mp hnotlt)
      rw [dist_eq_norm] at heq
      rw [heq]
    obtain ⟨k, hxk⟩ := S.cover x
    set z₀ : Plane := S.charts k x
    have hz₀ : z₀ ∈ (S.charts k).target := (S.charts k).map_source hxk
    let g : Plane → E := fun z ↦ S.position (S.inverse k z)
    let φ : Plane → ℝ := fun z ↦ ‖g z - p‖ ^ 2 - r ^ 2
    have hφ_cd : ContDiffOn ℝ 2 φ (S.charts k).target := by
      have hg_cd : ContDiffOn ℝ 2 g (S.charts k).target := S.smooth k
      have hsub : ContDiffOn ℝ 2 (fun z ↦ g z - p) (S.charts k).target :=
        hg_cd.sub contDiffOn_const
      have hsq : ContDiffOn ℝ 2 (fun z ↦ ⟪g z - p, g z - p⟫_ℝ) (S.charts k).target :=
        hsub.inner ℝ hsub
      simpa only [φ, real_inner_self_eq_norm_sq] using hsq.sub contDiffOn_const
    have hφ_cd_at : ContDiffAt ℝ 1 φ z₀ :=
      (hφ_cd.contDiffAt ((S.charts k).open_target.mem_nhds hz₀)).of_le (by decide)
    have hφ_diff : DifferentiableAt ℝ φ z₀ := hφ_cd_at.differentiableAt (by decide)
    have hfd_ne : fderiv ℝ φ z₀ ≠ 0 := by
      have h1 := hreg k x hxk hx_dist
      intro h0
      apply h1
      have hsub_eq : (fun z ↦ ‖S.position (S.inverse k z) - p‖ ^ 2) = fun z ↦ φ z + r ^ 2 := by
        ext z; dsimp [φ, g]; ring
      rw [hsub_eq, fderiv_add_const, h0]
    have hpartial_ne : fderiv ℝ φ z₀ (1, 0) ≠ 0 ∨ fderiv ℝ φ z₀ (0, 1) ≠ 0 := by
      by_contra h
      push Not at h
      apply hfd_ne
      apply ContinuousLinearMap.ext
      intro v
      have hv : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by ext <;> simp
      rw [hv, map_add, map_smul, map_smul, h.1, h.2, smul_zero, smul_zero, add_zero]
      rfl
    have run_ift : ∀ (coord : Plane → Plane) (hcoord_inv : ∀ w : Plane, coord (coord w) = w)
        (L_coord : Plane ≃L[ℝ] Plane) (hL_eq : ∀ w, L_coord w = coord w)
        (hd2_ne : fderiv ℝ (φ ∘ coord) (coord z₀) (0, 1) ≠ 0),
        ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
          volume ((fun y ↦ frameCoord e (S.position y)) '' (B_bd ∩ U)) = 0 := by
      intro coord hcoord_inv L_coord hL_eq hd2_ne
      set w₀ : Plane := coord z₀
      let ψ : Plane → ℝ := φ ∘ coord
      have hψ_cd : ContDiffAt ℝ 1 ψ w₀ := by
        have hcomp_eq : coord w₀ = z₀ := hcoord_inv z₀
        have hφ_w₀ : ContDiffAt ℝ 1 φ (coord w₀) := by rwa [hcomp_eq]
        exact hφ_w₀.comp w₀ (L_coord.contDiff.contDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ (hL_eq w).symm))
      let Ψ : Plane → Plane := fun w ↦ (w.1, ψ w)
      have hΨ_cd : ContDiffAt ℝ 1 Ψ w₀ := contDiffAt_fst.prodMk hψ_cd
      have hΨ_diff : DifferentiableAt ℝ Ψ w₀ := hΨ_cd.differentiableAt (by decide)
      have hΨ_inj : Injective (fderiv ℝ Ψ w₀) := by
        have hfd : fderiv ℝ Ψ w₀ =
            (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ ψ w₀) := by
          have h1 : HasFDerivAt (fun w : Plane ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) w₀ :=
            hasFDerivAt_fst
          have h2 : HasFDerivAt ψ (fderiv ℝ ψ w₀) w₀ :=
            (hψ_cd.differentiableAt (by decide)).hasFDerivAt
          exact (h1.prodMk h2).fderiv
        rw [hfd]
        intro u₁ u₂ hu
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk.injEq] at hu
        have h1 : u₁.1 = u₂.1 := hu.1
        have h2 : fderiv ℝ ψ w₀ u₁ = fderiv ℝ ψ w₀ u₂ := hu.2
        have hsub : fderiv ℝ ψ w₀ (u₁ - u₂) = 0 := by
          rw [map_sub, h2, sub_self]
        have hu_decomp : u₁ - u₂ = (u₁.2 - u₂.2) • ((0, 1) : Plane) := by
          ext <;> simp [h1]
        rw [hu_decomp, map_smul, smul_eq_zero] at hsub
        exact Prod.ext h1 (sub_eq_zero.mp (hsub.resolve_right hd2_ne))
      let L_Ψ : Plane ≃L[ℝ] Plane :=
        (LinearEquiv.ofBijective (fderiv ℝ Ψ w₀).toLinearMap
          ⟨hΨ_inj, LinearMap.injective_iff_surjective.mp hΨ_inj⟩).toContinuousLinearEquiv
      have hΨ_strict : HasStrictFDerivAt Ψ (L_Ψ : Plane →L[ℝ] Plane) w₀ :=
        hΨ_cd.hasStrictFDerivAt hΨ_diff.hasFDerivAt (by decide)
      let Φ := hΨ_strict.toOpenPartialHomeomorph Ψ
      have hw₀_src : w₀ ∈ Φ.source := hΨ_strict.mem_toOpenPartialHomeomorph_source
      have hψ_w₀ : ψ w₀ = 0 := by
        dsimp [ψ]
        rw [hcoord_inv z₀]
        dsimp [φ, g]
        rw [S.inverse_eq k hz₀, (S.charts k).left_inv hxk, hx_dist, sub_self]
      have hΨ_w₀ : Ψ w₀ = (w₀.1, 0) := Prod.ext rfl hψ_w₀
      let γ : ℝ → Plane := fun t ↦ frameCoord e (g (coord (Φ.symm (t, 0))))
      have hγ_cd : ContDiffAt ℝ 1 γ w₀.1 := by
        have hinv_cd : ContDiffAt ℝ 1 Φ.symm (w₀.1, 0) := by
          rw [← hΨ_w₀]
          exact hΨ_cd.to_localInverse (hΨ_strict.hasFDerivAt) (by decide)
        have hcoord_cd : ContDiffAt ℝ 1 (fun q : Plane ↦ coord (Φ.symm q)) (w₀.1, 0) :=
          (L_coord.contDiff.contDiffAt.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun w ↦ (hL_eq w).symm)).comp (w₀.1, 0) hinv_cd
        have hg_at : ContDiffAt ℝ 1 g (coord (Φ.symm (w₀.1, 0))) := by
          have heq : coord (Φ.symm (w₀.1, 0)) = z₀ := by
            rw [← hΨ_w₀]
            change coord (Φ.symm (Φ w₀)) = z₀
            rw [Φ.left_inv hw₀_src, hcoord_inv z₀]
          rw [heq]
          exact ((S.smooth k).contDiffAt ((S.charts k).open_target.mem_nhds hz₀)).of_le (by decide)
        have hcomp : ContDiffAt ℝ 1 (fun q : Plane ↦ frameCoord e (g (coord (Φ.symm q)))) (w₀.1, 0) :=
          (frameCoord e).contDiff.contDiffAt.comp (w₀.1, 0)
            (ContDiffAt.comp (g := g) (w₀.1, 0) hg_at hcoord_cd)
        exact ContDiffAt.comp (g := fun q : Plane ↦ frameCoord e (g (coord (Φ.symm q))))
          w₀.1 hcomp (contDiffAt_id.prodMk contDiffAt_const)
      obtain ⟨K, U_lip, hU_lip, hγ_lip⟩ := hγ_cd.exists_lipschitzOnWith
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hU_lip
      let t₁ : ℝ := w₀.1 - ε / 2
      let t₂ : ℝ := w₀.1 + ε / 2
      have hIcc_sub : Icc t₁ t₂ ⊆ U_lip := fun t ht ↦ hε_sub <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by dsimp [t₁] at ht; linarith [ht.1, hε_pos],
               by dsimp [t₂] at ht; linarith [ht.2, hε_pos]⟩
      let U : Set M := (S.charts k).source ∩
        (fun y ↦ coord (S.charts k y)) ⁻¹' (Φ.source ∩ {w | w.1 ∈ Ioo t₁ t₂})
      have hU_open : IsOpen U := by
        have h1 : ContinuousOn (fun y ↦ coord (S.charts k y)) (S.charts k).source :=
          (L_coord.continuous.comp_continuousOn (S.charts k).continuousOn).congr fun y _ ↦
            (hL_eq (S.charts k y)).symm
        exact h1.isOpen_inter_preimage (S.charts k).open_source
          (Φ.open_source.inter (isOpen_Ioo.preimage continuous_fst))
      have hxU : x ∈ U := ⟨hxk, hw₀_src,
        ⟨by dsimp [w₀, z₀, t₁]; linarith, by dsimp [w₀, z₀, t₂]; linarith⟩⟩
      refine ⟨U, hU_open, hxU, measure_mono_null ?_
        (volume_image_Icc_eq_zero_of_lipschitzOnWith (hγ_lip.mono hIcc_sub))⟩
      rintro _ ⟨y, ⟨hyB, hyk, hy_src, hy_Ioo⟩, rfl⟩
      set zy : Plane := S.charts k y
      set wy : Plane := coord zy
      have hzy_tgt : zy ∈ (S.charts k).target := (S.charts k).map_source hyk
      have hy_dist : ‖S.position y - p‖ ^ 2 = r ^ 2 := by
        have hle : dist (S.position y) p ≤ r := hA_sub_K hyB.1
        have hnotlt : ¬ dist (S.position y) p < r := fun hlt ↦ hyB.2 ⟨hyB.1, hlt⟩
        have heq : dist (S.position y) p = r := le_antisymm hle (not_lt.mp hnotlt)
        rw [dist_eq_norm] at heq
        rw [heq]
      have hψ_wy : ψ wy = 0 := by
        dsimp [ψ]
        rw [hcoord_inv zy]
        dsimp [φ, g]
        rw [S.inverse_eq k hzy_tgt, (S.charts k).left_inv hyk, hy_dist, sub_self]
      have hΦ_wy : Φ wy = (wy.1, 0) := Prod.ext rfl hψ_wy
      have hsymm_eq : Φ.symm (wy.1, 0) = wy := by
        rw [← hΦ_wy]
        exact Φ.left_inv hy_src
      refine ⟨wy.1, ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩, ?_⟩
      dsimp [γ]
      rw [hsymm_eq, hcoord_inv zy]
      dsimp [g]
      rw [S.inverse_eq k hzy_tgt, (S.charts k).left_inv hyk]
    rcases hpartial_ne with h1 | h2
    · let swapCL : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
      exact run_ift Prod.swap (fun _ ↦ rfl) swapCL (fun _ ↦ rfl) (by
        have hcomp : fderiv ℝ (φ ∘ Prod.swap) (Prod.swap z₀) =
            (fderiv ℝ φ z₀).comp (swapCL : Plane →L[ℝ] Plane) := by
          have := hφ_diff.hasFDerivAt.comp (Prod.swap z₀) swapCL.hasFDerivAt
          exact this.fderiv
        rw [hcomp]; exact h1)
    · exact run_ift id (fun _ ↦ rfl) (ContinuousLinearEquiv.refl ℝ Plane) (fun _ ↦ rfl) h2
  choose U hU_open hxU hU_null using fun x : B_bd ↦ hloc_null x.val x.property
  obtain ⟨F, hF_cov⟩ := hB_compact.elim_finite_subcover U (fun x ↦ hU_open x)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have hproj_null : volume ((fun y ↦ frameCoord e (S.position y)) '' B_bd) = 0 := by
    refine measure_mono_null ?_ (measure_biUnion_null_iff F.countable_toSet |>.mpr
      fun x _ ↦ hU_null x)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxF, hyU⟩ := mem_iUnion₂.mp (hF_cov hy)
    exact mem_biUnion hxF ⟨y, ⟨hy, hyU⟩, rfl⟩
  set y₀ : Plane := frameCoord e p
  have hball_pos : 0 < volume (Metric.ball y₀ (r / 2)) :=
    Metric.measure_ball_pos volume y₀ (half_pos hr_pos)
  have hdiff_ne : (Metric.ball y₀ (r / 2) \ (fun y ↦ frameCoord e (S.position y)) '' B_bd).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rw [measure_sdiff_null hproj_null]
    exact hball_pos.ne'
  obtain ⟨w, hw_ball, hw_miss⟩ := hdiff_ne
  have hrad_sq : 0 ≤ r ^ 2 - (w.1 - y₀.1) ^ 2 - (w.2 - y₀.2) ^ 2 := by
    have h1 : |w.1 - y₀.1| < r / 2 :=
      (show |w.1 - y₀.1| ≤ dist w y₀ from le_max_left _ _).trans_lt (Metric.mem_ball.mp hw_ball)
    have h2 : |w.2 - y₀.2| < r / 2 :=
      (show |w.2 - y₀.2| ≤ dist w y₀ from le_max_right _ _).trans_lt (Metric.mem_ball.mp hw_ball)
    nlinarith [sq_abs (w.1 - y₀.1), sq_abs (w.2 - y₀.2), abs_nonneg (w.1 - y₀.1), abs_nonneg (w.2 - y₀.2)]
  let h_lift : ℝ := Real.sqrt (r ^ 2 - (w.1 - y₀.1) ^ 2 - (w.2 - y₀.2) ^ 2)
  let q : E := p + (w.1 - y₀.1) • e 0 + (w.2 - y₀.2) • e 1 + h_lift • e 2
  have hq_sph : q ∈ Metric.sphere p r := by
    rw [Metric.mem_sphere, dist_eq_norm]
    have hsub : q - p = (w.1 - y₀.1) • e 0 + (w.2 - y₀.2) • e 1 + h_lift • e 2 := by
      dsimp [q]; abel
    have hsq : ‖q - p‖ ^ 2 = r ^ 2 := by
      rw [hsub, ← real_inner_self_eq_norm_sq]
      have hor := e.orthonormal
      have h00 : ⟪e 0, e 0⟫_ℝ = 1 := by simp [hor.1]
      have h11 : ⟪e 1, e 1⟫_ℝ = 1 := by simp [hor.1]
      have h22 : ⟪e 2, e 2⟫_ℝ = 1 := by simp [hor.1]
      have h01 : ⟪e 0, e 1⟫_ℝ = 0 := hor.2 (by decide)
      have h02 : ⟪e 0, e 2⟫_ℝ = 0 := hor.2 (by decide)
      have h10 : ⟪e 1, e 0⟫_ℝ = 0 := hor.2 (by decide)
      have h12 : ⟪e 1, e 2⟫_ℝ = 0 := hor.2 (by decide)
      have h20 : ⟪e 2, e 0⟫_ℝ = 0 := hor.2 (by decide)
      have h21 : ⟪e 2, e 1⟫_ℝ = 0 := hor.2 (by decide)
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, h00, h11, h22, h01, h02, h10, h12, h20, h21,
        mul_one, mul_zero, add_zero, zero_add]
      have hsq_lift : h_lift * h_lift = r ^ 2 - (w.1 - y₀.1) ^ 2 - (w.2 - y₀.2) ^ 2 := by
        dsimp [h_lift]
        simpa [sq] using Real.sq_sqrt hrad_sq
      nlinarith
    nlinarith [norm_nonneg (q - p)]
  refine ⟨q, hq_sph, ?_⟩
  rintro ⟨y, hyB, hy_eq⟩
  apply hw_miss
  refine ⟨y, hyB, ?_⟩
  dsimp only
  rw [hy_eq]
  have hfc : frameCoord e q = w := by
    ext
    · simp [q, frameCoord, y₀, inner_add_right, inner_smul_right]
    · simp [q, frameCoord, y₀, inner_add_right, inner_smul_right]
  exact hfc

end RegularLocusClosure

end LeanGeometry.Ilmanen1995

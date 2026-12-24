module

public import LeanGeometry.Ilmanen1995.EmbeddedHypersurfaceSeparation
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

end LeanGeometry.Ilmanen1995

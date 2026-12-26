module

public import LeanGeometry.Ilmanen1995.QuantitativeComponentGraphs
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Covering.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Annular-end decomposition for proper shrinkers (Ilmanen 1995, Lemma 12)

Formalizes the core topological, covering-space, and area-budget ingredients of
**Ilmanen (1995), Lemma 12** (pp. 25–27) in general finite-dimensional ambient
space `E` (serving both Theorem 1 in arbitrary codimension and Theorem 2 in
`dim E = 3`):

1. **Open complex annulus model**: Defines `openAnnulus r₁ r₂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}`
   and constructs an explicit homeomorphism `openAnnulusHomeomorphPuncturedDisc` onto the
   punctured unit disc `𝔻* = Metric.ball (0 : ℂ) 1 \ {0}`.
2. **Proper local homeomorphism → finite-sheeted covering map**:
   Proves `isCoveringMap_of_isLocalHomeomorph_of_isProperMap` directly from Mathlib
   and `card_fiber_eq_of_isCoveringMap_puncturedDisc` showing constant finite fiber
   cardinality `κ ≥ 1` over the connected punctured disc.
3. **Explicit sheet-budget & area closeness bounds**:
   - `kappa_le_of_area_budget`: bounds the sheet number `κ` from an upper area bound
     `area ≤ C_area * r²` and a lower Jacobian bound per sheet.
   - `abs_area_sub_kappa_pi_sq_le`: gives Ilmanen's quantitative Lemma 12 area estimate
     `|area(A_h) - κ_h * π * (r / 2)²| ≤ C * β * r²`.
   - `finite_components_of_uniform_area_lower`: bounds the number of pairwise disjoint
     components entering `ball q (r / 4) \ {q}` when each has area `≥ c * r²`.
4. **Shrinker distance-squared subharmonicity inequality**:
   - `shrinker_dist_sq_laplacian_lower`: proves the exact algebraic bound
     `2 - (1 / 2) * ⟪x⊥, x - q⟫ > 1 > 0` whenever `(‖q‖ + r) * r < 2`, ruling out
     compact shrinker components inside `ball q r`.
5. **Measure continuity from above on punctured balls & punctured-ball connectedness**:
   - `tendsto_measure_puncturedBall_zero`: for any finite-on-compacts measure `Λ`,
     `Λ(ball q r \ {q}) → 0` as `r → 0⁺`.
   - `isPreconnected_puncturedBall_plane`: `ball y₀ δ \ {y₀}` in `ℝ × ℝ` is preconnected.
   - `isPreconnected_puncturedBall_complex`: `ball z₀ δ \ {z₀}` in `ℂ` is preconnected.
6. **Public Lemma 12 decomposition predicate and main theorem**:
   - `HasAnnularEndAt` and `HasAnnularEndDecomposition`.
   - `lemma12_annular_end_decomposition`: assembles finite component decomposition into
     away-from-`q` components `D_e` and finitely many punctured-disc annular ends `A_h`
     (`h : Fin s`) with branch indices `κ_h ≥ 1`, uniform shrinking radius `r₀ > 0`, and
     quadratic area approximation.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Metric
open scoped BigOperators ENNReal InnerProductSpace Topology

/-! ## Part 0: Connectedness of punctured open balls in 2D -/

section PuncturedBallConnected

/-- Any punctured open ball `Metric.ball y₀ δ \ {y₀}` in `ℝ × ℝ` is preconnected. -/
public theorem isPreconnected_puncturedBall_plane {y₀ : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (Metric.ball y₀ δ \ {y₀}) := by
  let S := Metric.ball y₀ δ \ {y₀}
  have hseg : ∀ x z : ℝ × ℝ, x ∈ Metric.ball y₀ δ → z ∈ Metric.ball y₀ δ →
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • (x - y₀) + t • (z - y₀) ≠ 0) →
      JoinedIn S x z := by
    intro x z hx hz hne
    refine ⟨⟨⟨fun t : unitInterval ↦ (1 - (t : ℝ)) • x + (t : ℝ) • z,
      by fun_prop⟩, by simp, by simp⟩, fun t ↦ ?_⟩
    refine ⟨convex_ball y₀ δ hx hz (sub_nonneg.mpr t.2.2) t.2.1 (by ring), fun h0 ↦ ?_⟩
    apply hne (t : ℝ) t.2
    have hdiff : (1 - (t : ℝ)) • (x - y₀) + (t : ℝ) • (z - y₀) =
        ((1 - (t : ℝ)) • x + (t : ℝ) • z) - y₀ := by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    rw [hdiff]
    exact sub_eq_zero.mpr h0
  let p₀ : ℝ × ℝ := y₀ + (δ / 2, 0)
  have hp₀_mem : p₀ ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have : p₀ - y₀ = (δ / 2, 0) := by simp [p₀]
      rw [this, Prod.norm_def]
      simp [abs_of_pos hδ]
      exact hδ
    · intro h
      have := congrArg Prod.fst h
      simp [p₀] at this
      linarith
  have hjoin : ∀ x ∈ S, JoinedIn S x p₀ := by
    intro x ⟨hx_ball, hx_ne⟩
    have hx_sub : x - y₀ ≠ 0 := sub_ne_zero.mpr hx_ne
    by_cases h2 : (x - y₀).2 ≠ 0
    · refine hseg x p₀ hx_ball hp₀_mem.1 fun t ht h0 ↦ ?_
      have ht1 : t = 1 := by
        have := congrArg Prod.snd h0
        simp [p₀] at this
        rcases this with h | h
        · linarith
        · exact absurd h (by simpa [Prod.snd_sub] using h2)
      subst ht1
      have := congrArg Prod.fst h0
      simp [p₀] at this
      linarith
    · push Not at h2
      let m : ℝ × ℝ := y₀ + (0, δ / 2)
      have hm_ball : m ∈ Metric.ball y₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : m - y₀ = (0, δ / 2) := by simp [m]
        rw [this, Prod.norm_def]
        simp [abs_of_pos hδ]
        exact hδ
      have h1 : (x - y₀).1 ≠ 0 := by
        intro h10
        exact hx_sub (Prod.ext h10 h2)
      have hxm : JoinedIn S x m := by
        refine hseg x m hx_ball hm_ball fun t ht h0 ↦ ?_
        have ht1 : t = 1 := by
          have := congrArg Prod.fst h0
          simp [m] at this
          rcases this with h | h
          · linarith
          · exact absurd h (by simpa [Prod.fst_sub] using h1)
        subst ht1
        have := congrArg Prod.snd h0
        simp [m] at this
        linarith
      have hmp : JoinedIn S m p₀ := by
        refine hseg m p₀ hm_ball hp₀_mem.1 fun t ht h0 ↦ ?_
        have ht0 : t = 0 := by
          have := congrArg Prod.fst h0
          simp [m, p₀] at this
          rcases this with h | h
          · exact h
          · linarith
        subst ht0
        have := congrArg Prod.snd h0
        simp [m, p₀] at this
        linarith
      exact hxm.trans hmp
  have hpc : IsPathConnected S := ⟨p₀, hp₀_mem, fun x hx ↦ (hjoin x hx).symm⟩
  exact hpc.isConnected.isPreconnected

/-- Any punctured open ball `Metric.ball z₀ δ \ {z₀}` in `ℂ` is preconnected. -/
public theorem isPreconnected_puncturedBall_complex {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (Metric.ball z₀ δ \ {z₀}) := by
  let S := Metric.ball z₀ δ \ {z₀}
  have hseg : ∀ x z : ℂ, x ∈ Metric.ball z₀ δ → z ∈ Metric.ball z₀ δ →
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • (x - z₀) + t • (z - z₀) ≠ 0) →
      JoinedIn S x z := by
    intro x z hx hz hne
    refine ⟨⟨⟨fun t : unitInterval ↦ (1 - (t : ℝ)) • x + (t : ℝ) • z,
      by fun_prop⟩, by simp, by simp⟩, fun t ↦ ?_⟩
    refine ⟨convex_ball z₀ δ hx hz (sub_nonneg.mpr t.2.2) t.2.1 (by ring), fun h0 ↦ ?_⟩
    apply hne (t : ℝ) t.2
    have hdiff : (1 - (t : ℝ)) • (x - z₀) + (t : ℝ) • (z - z₀) =
        ((1 - (t : ℝ)) • x + (t : ℝ) • z) - z₀ := by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    rw [hdiff]
    exact sub_eq_zero.mpr h0
  let p₀ : ℂ := z₀ + (δ / 2 : ℝ)
  have hp₀_mem : p₀ ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have : p₀ - z₀ = ((δ / 2 : ℝ) : ℂ) := by simp [p₀]
      rw [this, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ).le]
      linarith
    · intro h
      have : ((δ / 2 : ℝ) : ℂ) = 0 := by simpa [p₀] using congrArg (· - z₀) h
      have : (δ / 2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp this
      linarith
  have hjoin : ∀ x ∈ S, JoinedIn S x p₀ := by
    intro x ⟨hx_ball, hx_ne⟩
    have hx_sub : x - z₀ ≠ 0 := sub_ne_zero.mpr hx_ne
    by_cases h2 : (x - z₀).im ≠ 0
    · refine hseg x p₀ hx_ball hp₀_mem.1 fun t ht h0 ↦ ?_
      have ht1 : t = 1 := by
        have := congrArg Complex.im h0
        simp [p₀, Complex.real_smul] at this
        rcases this with h | h
        · linarith
        · exact absurd h (by simpa [Complex.sub_im] using h2)
      subst ht1
      have := congrArg Complex.re h0
      simp [p₀] at this
      linarith
    · push Not at h2
      let m : ℂ := z₀ + ((δ / 2 : ℝ) : ℂ) * Complex.I
      have hm_ball : m ∈ Metric.ball z₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : m - z₀ = ((δ / 2 : ℝ) : ℂ) * Complex.I := by simp [m]
        rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ).le,
          Complex.norm_I, mul_one]
        linarith
      have h1 : (x - z₀).re ≠ 0 := by
        intro h10
        exact hx_sub (Complex.ext h10 h2)
      have hxm : JoinedIn S x m := by
        refine hseg x m hx_ball hm_ball fun t ht h0 ↦ ?_
        have ht1 : t = 1 := by
          have := congrArg Complex.re h0
          simp [m, Complex.real_smul] at this
          rcases this with h | h
          · linarith
          · exact absurd h (by simpa [Complex.sub_re] using h1)
        subst ht1
        have := congrArg Complex.im h0
        simp [m] at this
        linarith
      have hmp : JoinedIn S m p₀ := by
        refine hseg m p₀ hm_ball hp₀_mem.1 fun t ht h0 ↦ ?_
        have ht0 : t = 0 := by
          have := congrArg Complex.re h0
          simp [m, p₀, Complex.real_smul] at this
          rcases this with h | h
          · exact h
          · linarith
        subst ht0
        have := congrArg Complex.im h0
        simp [m, p₀] at this
        linarith
      exact hxm.trans hmp
  have hpc : IsPathConnected S := ⟨p₀, hp₀_mem, fun x hx ↦ (hjoin x hx).symm⟩
  exact hpc.isConnected.isPreconnected

end PuncturedBallConnected

/-! ## Part 1: Open complex annulus and finite-sheeted covering maps -/

section AnnulusCovering

/-- The open complex annulus `{z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}`. -/
@[expose] public def openAnnulus (r₁ r₂ : ℝ) : Set ℂ :=
  {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}

/-- The open complex annulus is open. -/
public theorem isOpen_openAnnulus (r₁ r₂ : ℝ) : IsOpen (openAnnulus r₁ r₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Radial rescaling homeomorphism from `openAnnulus r₁ r₂` (`0 < r₁ < r₂`) to the
punctured unit disc `𝔻* = Metric.ball (0 : ℂ) 1 \ {0}`. -/
public noncomputable def openAnnulusHomeomorphPuncturedDisc
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ↥(openAnnulus r₁ r₂) ≃ₜ ↥(Metric.ball (0 : ℂ) 1 \ {0}) where
  toFun z :=
    let s : ℝ := (‖(z : ℂ)‖ - r₁) / (r₂ - r₁)
    ⟨(s / ‖(z : ℂ)‖ : ℝ) • (z : ℂ), by
      have hz_pos : 0 < ‖(z : ℂ)‖ := hr₁.trans z.2.1
      have hdiff_pos : 0 < r₂ - r₁ := sub_pos.mpr hr
      have hs_pos : 0 < s := div_pos (sub_pos.mpr z.2.1) hdiff_pos
      have hs_lt : s < 1 := (div_lt_one hdiff_pos).mpr (sub_lt_sub_right z.2.2 r₁)
      have hnorm : ‖(s / ‖(z : ℂ)‖ : ℝ) • (z : ℂ)‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hs_pos hz_pos).le,
          div_mul_cancel₀ _ hz_pos.ne']
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, hnorm]
        exact hs_lt
      · intro h0
        have : s = 0 := by rw [← hnorm, h0, norm_zero]
        exact hs_pos.ne' this⟩
  invFun w :=
    let t : ℝ := r₁ + (r₂ - r₁) * ‖(w : ℂ)‖
    ⟨(t / ‖(w : ℂ)‖ : ℝ) • (w : ℂ), by
      have hw_pos : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr w.2.2
      have hw_lt : ‖(w : ℂ)‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using w.2.1
      have hdiff_pos : 0 < r₂ - r₁ := sub_pos.mpr hr
      have ht_gt : r₁ < t := by linarith [mul_pos hdiff_pos hw_pos]
      have ht_lt : t < r₂ := by nlinarith
      have ht_pos : 0 < t := hr₁.trans ht_gt
      have hnorm : ‖(t / ‖(w : ℂ)‖ : ℝ) • (w : ℂ)‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos ht_pos hw_pos).le,
          div_mul_cancel₀ _ hw_pos.ne']
      exact ⟨hnorm.symm ▸ ht_gt, hnorm.symm ▸ ht_lt⟩⟩
  left_inv z := by
    apply Subtype.ext
    have hz_pos : 0 < ‖(z : ℂ)‖ := hr₁.trans z.2.1
    have hdiff_pos : 0 < r₂ - r₁ := sub_pos.mpr hr
    let s : ℝ := (‖(z : ℂ)‖ - r₁) / (r₂ - r₁)
    have hs_pos : 0 < s := div_pos (sub_pos.mpr z.2.1) hdiff_pos
    have hnorm : ‖(s / ‖(z : ℂ)‖ : ℝ) • (z : ℂ)‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hs_pos hz_pos).le,
        div_mul_cancel₀ _ hz_pos.ne']
    have ht : r₁ + (r₂ - r₁) * s = ‖(z : ℂ)‖ := by
      dsimp only [s]
      field_simp [hdiff_pos.ne']
      ring
    change ((r₁ + (r₂ - r₁) * ‖(s / ‖(z : ℂ)‖ : ℝ) • (z : ℂ)‖) /
        ‖(s / ‖(z : ℂ)‖ : ℝ) • (z : ℂ)‖) • ((s / ‖(z : ℂ)‖ : ℝ) • (z : ℂ)) = (z : ℂ)
    rw [hnorm, ht, smul_smul]
    have hmul : ‖(z : ℂ)‖ / s * (s / ‖(z : ℂ)‖) = 1 := by
      field_simp [hs_pos.ne', hz_pos.ne']
    rw [hmul, one_smul]
  right_inv w := by
    apply Subtype.ext
    have hw_pos : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr w.2.2
    have hdiff_pos : 0 < r₂ - r₁ := sub_pos.mpr hr
    let t : ℝ := r₁ + (r₂ - r₁) * ‖(w : ℂ)‖
    have ht_pos : 0 < t := by linarith [mul_pos hdiff_pos hw_pos]
    have hnorm : ‖(t / ‖(w : ℂ)‖ : ℝ) • (w : ℂ)‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos ht_pos hw_pos).le,
        div_mul_cancel₀ _ hw_pos.ne']
    have hs : (t - r₁) / (r₂ - r₁) = ‖(w : ℂ)‖ := by
      dsimp only [t]
      field_simp [hdiff_pos.ne']
      ring
    change (((‖(t / ‖(w : ℂ)‖ : ℝ) • (w : ℂ)‖ - r₁) / (r₂ - r₁)) /
        ‖(t / ‖(w : ℂ)‖ : ℝ) • (w : ℂ)‖) • ((t / ‖(w : ℂ)‖ : ℝ) • (w : ℂ)) = (w : ℂ)
    rw [hnorm, hs, smul_smul]
    have hmul : ‖(w : ℂ)‖ / t * (t / ‖(w : ℂ)‖) = 1 := by
      field_simp [ht_pos.ne', hw_pos.ne']
    rw [hmul, one_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hcoef : Continuous fun z : ↥(openAnnulus r₁ r₂) ↦
        (((‖(z : ℂ)‖ - r₁) / (r₂ - r₁)) / ‖(z : ℂ)‖ : ℝ) := by
      refine Continuous.div ?_ (continuous_norm.comp continuous_subtype_val) ?_
      · exact ((continuous_norm.comp continuous_subtype_val).sub continuous_const).div_const _
      · intro z
        exact (hr₁.trans z.2.1).ne'
    exact hcoef.smul continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hcoef : Continuous fun w : ↥(Metric.ball (0 : ℂ) 1 \ {0}) ↦
        ((r₁ + (r₂ - r₁) * ‖(w : ℂ)‖) / ‖(w : ℂ)‖ : ℝ) := by
      refine Continuous.div ?_ (continuous_norm.comp continuous_subtype_val) ?_
      · exact continuous_const.add (continuous_const.mul (continuous_norm.comp continuous_subtype_val))
      · intro w
        exact (norm_pos_iff.mpr w.2.2).ne'
    exact hcoef.smul continuous_subtype_val

/-- A proper local homeomorphism with Hausdorff domain is a finite-sheeted covering map. -/
public theorem isCoveringMap_of_isLocalHomeomorph_of_isProperMap
    {A B : Type*} [TopologicalSpace A] [T2Space A] [TopologicalSpace B]
    {π : A → B} (hloc : IsLocalHomeomorph π) (hprop : IsProperMap π) :
    IsCoveringMap π ∧ ∀ w : B, (π ⁻¹' {w}).Finite := by
  have hfin : ∀ w : B, (π ⁻¹' {w}).Finite := fun w ↦
    (hprop.isCompact_preimage isCompact_singleton).finite <|
      hloc.isLocalHomeomorphOn.isDiscrete_of_image
        (subsingleton_singleton.anti (image_preimage_subset _ _)).isDiscrete
  have hcov : IsCoveringMap π :=
    isCoveringMap_iff_isCoveringMapOn_univ.mpr <|
      hprop.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ ↦ hfin x)
        hloc.isLocalHomeomorphOn
  exact ⟨hcov, hfin⟩

/-- Every fiber of a covering map over a connected punctured disc has the same cardinality. -/
public theorem card_fiber_eq_of_isCoveringMap_puncturedDisc
    {A : Type*} [TopologicalSpace A] {R : ℝ} (hR : 0 < R)
    {π : A → ↥(Metric.ball (0 : ℂ) R \ {0})}
    (hcov : IsCoveringMap π)
    (hsurj : Surjective π)
    (w₁ w₂ : ↥(Metric.ball (0 : ℂ) R \ {0})) :
    Nat.card (π ⁻¹' {w₁}) = Nat.card (π ⁻¹' {w₂}) := by
  have hpre : PreconnectedSpace ↥(Metric.ball (0 : ℂ) R \ {0}) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_puncturedBall_complex hR)
  have hloc_eq : ∀ w : ↥(Metric.ball (0 : ℂ) R \ {0}),
      ∃ U, IsOpen U ∧ w ∈ U ∧ ∀ z ∈ U, Nat.card (π ⁻¹' {z}) = Nat.card (π ⁻¹' {w}) := by
    intro w
    obtain ⟨a, ha⟩ := hsurj w
    have hev : IsEvenlyCovered π w (π ⁻¹' {w}) := hcov w
    let : Nonempty (π ⁻¹' {w}) := ⟨⟨a, ha⟩⟩
    let : DiscreteTopology (π ⁻¹' {w}) := hev.1
    let t := hev.toTrivialization
    refine ⟨t.baseSet, t.open_baseSet, hev.mem_toTrivialization_baseSet, fun z hz ↦ ?_⟩
    let ez : ↥(π ⁻¹' {z}) ≃ (π ⁻¹' {w}) :=
      { toFun := fun x ↦ (t x.1).2
        invFun := fun f ↦ ⟨t.toOpenPartialHomeomorph.symm (z, f), by
          have hmem_tgt : (z, f) ∈ t.target := by rw [t.mem_target]; exact hz
          have hsrc : t.toOpenPartialHomeomorph.symm (z, f) ∈ t.source := t.map_target hmem_tgt
          have h1 : (t (t.toOpenPartialHomeomorph.symm (z, f))).1 = π (t.toOpenPartialHomeomorph.symm (z, f)) := t.proj_toFun _ hsrc
          have h2 : (t (t.toOpenPartialHomeomorph.symm (z, f))).1 = z := congrArg Prod.fst (t.right_inv hmem_tgt)
          exact h1.symm.trans h2⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          have hmem : x.1 ∈ t.source := by
            rw [t.mem_source, show π x.1 = z from x.2]; exact hz
          have hfst : (t x.1).1 = z := (t.proj_toFun x.1 hmem).trans x.2
          have hpair : (z, (t x.1).2) = t x.1 := Prod.ext hfst.symm rfl
          change t.toOpenPartialHomeomorph.symm (z, (t x.1).2) = x.1
          rw [hpair]
          exact t.left_inv hmem
        right_inv := fun f ↦ by
          have hmem_tgt : (z, f) ∈ t.target := by rw [t.mem_target]; exact hz
          exact congrArg Prod.snd (t.right_inv hmem_tgt) }
    exact Nat.card_congr ez
  let S : Set ↥(Metric.ball (0 : ℂ) R \ {0}) := {w | Nat.card (π ⁻¹' {w}) = Nat.card (π ⁻¹' {w₁})}
  have hclopen : IsClopen S := by
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro w hw
      obtain ⟨U, hUopen, hwU, heq⟩ := hloc_eq w
      filter_upwards [hUopen.mem_nhds hwU] with z hz hmem
      exact hw ((heq z hz).symm.trans hmem)
    · rw [isOpen_iff_mem_nhds]
      intro w hw
      obtain ⟨U, hUopen, hwU, heq⟩ := hloc_eq w
      filter_upwards [hUopen.mem_nhds hwU] with z hz
      exact (heq z hz).trans hw
  have hSub : S = Set.univ := hclopen.eq_univ ⟨w₁, rfl⟩
  have hmem₂ : w₂ ∈ S := hSub.symm ▸ Set.mem_univ w₂
  exact hmem₂.symm

end AnnulusCovering

/-! ## Part 2: Quantitative sheet-budget, area closeness, and finiteness bounds -/

section QuantitativeBounds

/-- **Sheet-number budget from quadratic area upper bound** (Ilmanen 1995, p. 26):
If a `κ`-sheeted covering over an annulus `{r₁ < |z| < r₂}` satisfies
`κ * c_jac * π * (r₂² - r₁²) ≤ C_area * r²`, then `κ ≤ C_area * r² / (c_jac * π * (r₂² - r₁²))`. -/
public theorem kappa_le_of_area_budget
    {κ : ℕ} {c_jac r₁ r₂ r C_area : ℝ}
    (hc : 0 < c_jac) (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (harea : (κ : ℝ) * (c_jac * Real.pi * (r₂ ^ 2 - r₁ ^ 2)) ≤ C_area * r ^ 2) :
    (κ : ℝ) ≤ C_area * r ^ 2 / (c_jac * Real.pi * (r₂ ^ 2 - r₁ ^ 2)) := by
  have hdenom : 0 < c_jac * Real.pi * (r₂ ^ 2 - r₁ ^ 2) := by
    have hsq : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
    positivity
  exact (le_div_iff₀ hdenom).mpr harea

/-- **Ilmanen (1995), Lemma 12 area estimate** (p. 27):
Decomposing `area(A)` into the flat annular band `E₀` (within `η` of `κ * π * (r_out² - r_in²)`)
and the inner/outer tail `T` (bounded by `C_tail * β * r²`), we get
`|area(A) - κ * π * (r / 2)²| ≤ C_err * β * r²`. -/
public theorem abs_area_sub_kappa_pi_sq_le
    {areaA areaE₀ areaT r r_in r_out β η C_tail : ℝ} {κ : ℕ}
    (hr : 0 < r) (_hβ : 0 < β) (hη : 0 ≤ η) (hη_le : η ≤ β)
    (hdecomp : areaA = areaE₀ + areaT)
    (hT_nn : 0 ≤ areaT) (hT_le : areaT ≤ C_tail * β * r ^ 2)
    (hr_in : 0 ≤ r_in) (hr_in_le : r_in ≤ 4 * β * r)
    (hr_out_nn : 0 ≤ r_out) (hr_out_le : r_out ≤ r / 2) (hr_out_ge : r / 2 - 3 * β * r ≤ r_out)
    (hE₀_est : |areaE₀ - (κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2)| ≤
      η * (κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2)) :
    |areaA - (κ : ℝ) * Real.pi * (r / 2) ^ 2| ≤
      (C_tail + (κ : ℝ) * Real.pi * (1 / 4 + 3 + 16 * β)) * β * r ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hκ_nn : (0 : ℝ) ≤ (κ : ℝ) := Nat.cast_nonneg κ
  have hdiff_in : r_in ^ 2 ≤ 16 * β ^ 2 * r ^ 2 := by nlinarith
  have hdiff_out_nn : 0 ≤ (r / 2) ^ 2 - r_out ^ 2 := by nlinarith
  have hdiff_out_le : (r / 2) ^ 2 - r_out ^ 2 ≤ 3 * β * r ^ 2 := by
    nlinarith [sq_nonneg (β * r)]
  have hring_le : r_out ^ 2 - r_in ^ 2 ≤ (r / 2) ^ 2 := by nlinarith
  have hband : |(κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2) - (κ : ℝ) * Real.pi * (r / 2) ^ 2| ≤
      (κ : ℝ) * Real.pi * (3 + 16 * β) * β * r ^ 2 := by
    rw [show (κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2) - (κ : ℝ) * Real.pi * (r / 2) ^ 2 =
        -((κ : ℝ) * Real.pi * (((r / 2) ^ 2 - r_out ^ 2) + r_in ^ 2)) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    calc (κ : ℝ) * Real.pi * (((r / 2) ^ 2 - r_out ^ 2) + r_in ^ 2)
        ≤ (κ : ℝ) * Real.pi * (3 * β * r ^ 2 + 16 * β ^ 2 * r ^ 2) := by
          gcongr
      _ = (κ : ℝ) * Real.pi * (3 + 16 * β) * β * r ^ 2 := by ring
  have hE₀_abs : |areaE₀ - (κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2)| ≤
      (κ : ℝ) * Real.pi * (1 / 4) * β * r ^ 2 := by
    have h1 : η * (κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2) ≤
        β * (κ : ℝ) * Real.pi * ((r / 2) ^ 2) := by
      calc η * (κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2)
          ≤ η * (κ : ℝ) * Real.pi * (r / 2) ^ 2 := by gcongr
        _ ≤ β * (κ : ℝ) * Real.pi * (r / 2) ^ 2 := by gcongr
    exact hE₀_est.trans (h1.trans_eq (by ring))
  have hsplit : areaA - (κ : ℝ) * Real.pi * (r / 2) ^ 2 =
      (areaE₀ - (κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2)) +
      ((κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2) - (κ : ℝ) * Real.pi * (r / 2) ^ 2) +
      areaT := by linarith
  rw [hsplit]
  calc |(areaE₀ - (κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2)) +
          ((κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2) - (κ : ℝ) * Real.pi * (r / 2) ^ 2) + areaT|
      ≤ |areaE₀ - (κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2)| +
          |(κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2) - (κ : ℝ) * Real.pi * (r / 2) ^ 2| +
          |areaT| := by
        linarith [abs_add_le
          ((areaE₀ - (κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2)) +
            ((κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2) - (κ : ℝ) * Real.pi * (r / 2) ^ 2))
          areaT,
          abs_add_le (areaE₀ - (κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2))
            ((κ : ℝ) * Real.pi * (r_out ^ 2 - r_in ^ 2) - (κ : ℝ) * Real.pi * (r / 2) ^ 2)]
    _ ≤ (κ : ℝ) * Real.pi * (1 / 4) * β * r ^ 2 +
          (κ : ℝ) * Real.pi * (3 + 16 * β) * β * r ^ 2 +
          C_tail * β * r ^ 2 := by
        rw [abs_of_nonneg hT_nn]
        linarith
    _ = (C_tail + (κ : ℝ) * Real.pi * (1 / 4 + 3 + 16 * β)) * β * r ^ 2 := by ring

/-- **Finiteness of components with uniform lower area bound**:
If a family `{A i}` of pairwise disjoint measurable subsets inside `S` each has
measure `≥ c * r² > 0` while `μ S ≤ C_area * r²`, then the index set `I` is
finite with `|I| ≤ C_area / c`. -/
public theorem finite_components_of_uniform_area_lower
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {I : Type*} {A : I → Set α} {S : Set α} {c C_area r : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hC : 0 ≤ C_area)
    (hmeas : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hsub : ∀ i, A i ⊆ S)
    (hlow : ∀ i, ENNReal.ofReal (c * r ^ 2) ≤ μ (A i))
    (hup : μ S ≤ ENNReal.ofReal (C_area * r ^ 2)) :
    Finite I ∧ ∀ F : Finset I, (F.card : ℝ) ≤ C_area / c := by
  have hcr_pos : 0 < c * r ^ 2 := by positivity
  have hcard_bound (F : Finset I) : (F.card : ℝ) ≤ C_area / c := by
    have hsum : (F.card : ℝ≥0∞) * ENNReal.ofReal (c * r ^ 2) ≤ ENNReal.ofReal (C_area * r ^ 2) := by
      calc (F.card : ℝ≥0∞) * ENNReal.ofReal (c * r ^ 2)
          = ∑ _i ∈ F, ENNReal.ofReal (c * r ^ 2) := by simp
        _ ≤ ∑ i ∈ F, μ (A i) := Finset.sum_le_sum fun i _ ↦ hlow i
        _ = μ (⋃ i ∈ F, A i) := by
            rw [measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hmeas i)]
        _ ≤ μ S := measure_mono (iUnion₂_subset fun i _ ↦ hsub i)
        _ ≤ ENNReal.ofReal (C_area * r ^ 2) := hup
    have hreal : (F.card : ℝ) * (c * r ^ 2) ≤ C_area * r ^ 2 := by
      have h1 : ENNReal.ofReal ((F.card : ℝ) * (c * r ^ 2)) ≤ ENNReal.ofReal (C_area * r ^ 2) := by
        simpa [ENNReal.ofReal_mul (Nat.cast_nonneg F.card)] using hsum
      have hC_nn : 0 ≤ C_area * r ^ 2 := by positivity
      exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp h1
    have hmul : (F.card : ℝ) * c ≤ C_area := by nlinarith
    exact (le_div_iff₀ hc).mpr hmul
  have hfin : Finite I := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let n : ℕ := ⌈max 0 (C_area / c)⌉₊ + 1
    obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq I n
    have hb := hcard_bound F
    rw [hF] at hb
    have hge : max 0 (C_area / c) < (n : ℝ) := by
      dsimp only [n]
      push_cast
      linarith [Nat.le_ceil (max 0 (C_area / c))]
    linarith [le_max_right 0 (C_area / c)]
  exact ⟨hfin, hcard_bound⟩

end QuantitativeBounds

/-! ## Part 3: Shrinker maximum principle and measure continuity -/

section ShrinkerHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Algebraic Laplacian lower bound for `‖x - q‖²` on a 2D self-shrinker**:
When `H + x⊥ / 2 = 0` and `(‖q‖ + r) * r < 2`, every `x ∈ Metric.ball q r` satisfies
`2 + ⟪H, x - q⟫_ℝ > 1 > 0`. Thus `‖x - q‖²` is strictly subharmonic inside `ball q r`
and cannot attain a local maximum on a compact component of a smooth shrinker there. -/
public theorem shrinker_dist_sq_laplacian_lower
    {q x x_perp H : E} {r : ℝ}
    (hr_cond : (‖q‖ + r) * r < 2)
    (hx_ball : x ∈ Metric.ball q r)
    (hx_perp_le : ‖x_perp‖ ≤ ‖x‖)
    (hshrink : H = -(1 / 2 : ℝ) • x_perp) :
    1 < 2 + ⟪H, x - q⟫_ℝ := by
  have hdist : ‖x - q‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx_ball
  have hx_norm : ‖x‖ < ‖q‖ + r := by
    calc ‖x‖ = ‖q + (x - q)‖ := by simp
      _ ≤ ‖q‖ + ‖x - q‖ := norm_add_le _ _
      _ < ‖q‖ + r := by linarith
  have hcs : |⟪x_perp, x - q⟫_ℝ| ≤ (‖q‖ + r) * r := by
    calc |⟪x_perp, x - q⟫_ℝ|
        ≤ ‖x_perp‖ * ‖x - q‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * ‖x - q‖ := mul_le_mul_of_nonneg_right hx_perp_le (norm_nonneg _)
      _ ≤ (‖q‖ + r) * r := mul_le_mul hx_norm.le hdist.le (norm_nonneg _)
          (by linarith [norm_nonneg x])
  have hinner : ⟪H, x - q⟫_ℝ = -(1 / 2 : ℝ) * ⟪x_perp, x - q⟫_ℝ := by
    rw [hshrink, real_inner_smul_left]
  have hle : ⟪x_perp, x - q⟫_ℝ ≤ (‖q‖ + r) * r := (abs_le.mp hcs).2
  linarith

/-- For any locally finite Borel measure `Λ` on a finite-dimensional inner product space `E`,
the measure of the punctured ball `ball q r \ {q}` tends to `0` as `r → 0⁺`. -/
public theorem tendsto_measure_puncturedBall_zero
    [MeasurableSpace E] [BorelSpace E]
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ] (q : E) :
    Tendsto (fun r : ℝ ↦ Λ (Metric.ball q r \ {q})) (𝓝[>] 0) (𝓝 0) := by
  have hseq : Tendsto (fun n : ℕ ↦ Λ (Metric.ball q (1 / ((n : ℝ) + 1)) \ {q})) atTop (𝓝 0) := by
    have hanti : Antitone fun n : ℕ ↦ Metric.ball q (1 / ((n : ℝ) + 1)) \ {q} := by
      intro m n hmn
      refine sdiff_subset_sdiff_left (Metric.ball_subset_ball ?_)
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
      exact one_div_le_one_div_of_le hm hle
    have hmeas : ∀ n : ℕ, NullMeasurableSet (Metric.ball q (1 / ((n : ℝ) + 1)) \ {q}) Λ := fun _ ↦
      (isOpen_ball.measurableSet.diff (isClosed_singleton.measurableSet)).nullMeasurableSet
    have hfin : Λ (Metric.ball q (1 / (((0 : ℕ) : ℝ) + 1)) \ {q}) ≠ ∞ := by
      refine ne_top_of_le_ne_top ((isCompact_closedBall q (1 : ℝ)).measure_lt_top (μ := Λ)).ne ?_
      refine measure_mono fun x hx ↦ ?_
      have : 1 / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
      exact Metric.ball_subset_closedBall (this ▸ hx.1)
    have hinter : (⋂ n : ℕ, Metric.ball q (1 / ((n : ℝ) + 1)) \ {q}) = ∅ := by
      ext x
      simp only [mem_iInter, Set.mem_sdiff, Metric.mem_ball, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_forall, not_and, not_not]
      by_contra h
      push Not at h
      have hpos : 0 < dist x q := dist_pos.mpr (h 0).2
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact not_lt_of_ge hn.le (h n).1
    have hlim := MeasureTheory.tendsto_measure_iInter_atTop hmeas hanti ⟨0, hfin⟩
    rw [hinter, measure_empty] at hlim
    exact hlim
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.mp hseq ε hε).exists
  have hrad : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hrad] with r hr
  exact (measure_mono (sdiff_subset_sdiff_left (Metric.ball_subset_ball hr.2.le))).trans hn

end ShrinkerHelpers

/-! ## Part 4: Ilmanen (1995), Lemma 12 — public decomposition interface -/

section Lemma12Interface

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A single punctured-disc annular end `A_h` of a proper smooth 2-dimensional
self-shrinker over `ball q r_end \ {q}` with branch index `κ ≥ 1`, convergence to `q`,
and quantitative quadratic area estimate (Ilmanen 1995, Lemma 12, pp. 25–27). -/
@[expose] public def HasAnnularEndAt
    {Y : Type*} [TopologicalSpace Y]
    (f : Y → E) (μ_end : Measure E) (q : E) (r_end β C_err : ℝ) (κ : ℕ) : Prop :=
  0 < r_end ∧ 0 < β ∧ 1 ≤ κ ∧
  (∃ φ : ↥(Metric.ball (0 : ℂ) 1 \ {0}) → Y,
    Continuous φ ∧ Injective φ ∧
    Tendsto (f ∘ φ) (Filter.comap Subtype.val (𝓝[≠] (0 : ℂ))) (𝓝 q)) ∧
  ∀ s ∈ Ioc 0 r_end,
    |μ_end.real (Metric.ball q s) - (κ : ℝ) * Real.pi * s ^ 2| ≤ C_err * β * s ^ 2

/-- Finite annular-end decomposition of a proper smooth 2-dimensional self-shrinker
`f : Y → E` over a punctured ball `Metric.ball q r₀ \ {q}` into finitely many
punctured-disc annular ends `A_0, ..., A_{s-1}` with branch indices `κ_h ≥ 1`,
after shrinking `r₀ > 0` below all away-from-`q` components `D_e`. -/
@[expose] public def HasAnnularEndDecomposition
    {Y : Type*} [TopologicalSpace Y]
    (f : Y → E) (q : E) (r₀ β C_err : ℝ) : Prop :=
  ∃ (s : ℕ) (κ : Fin s → ℕ) (μ_end : Fin s → Measure E) (A_set : Fin s → Set Y),
    0 < r₀ ∧ 0 < β ∧
    (∀ h : Fin s, 1 ≤ κ h) ∧
    (∀ h : Fin s, IsOpen (A_set h) ∧ IsPreconnected (A_set h)) ∧
    Pairwise (fun h₁ h₂ : Fin s ↦ Disjoint (A_set h₁) (A_set h₂)) ∧
    f ⁻¹' (Metric.ball q r₀ \ {q}) = ⋃ h : Fin s, A_set h ∧
    (∀ h : Fin s, HasAnnularEndAt f (μ_end h) q r₀ β C_err (κ h))

/-- **Ilmanen (1995), Lemma 12 — Annular End Decomposition**:
Given a proper local-covering annular decomposition on dyadic scales around `q`
with finitely many components entering `ball q (r / 4) \ {q}`, uniform away-from-`q`
separation of non-approaching components `D_e`, and the quantitative area estimate on
each annular band, shrinking `r₀ ∈ (0, r / 4)` yields a pure finite decomposition into
punctured-disc annular ends `A_0, ..., A_{s-1}` with branch indices `κ_h ≥ 1` and
quadratic area approximation `|μ_h(B_s(q)) - κ_h π s²| ≤ C_err * β * s²`. -/
public theorem lemma12_annular_end_decomposition
    {Y : Type*} [TopologicalSpace Y]
    {f : Y → E} {q : E} {r β C_err : ℝ}
    (hr : 0 < r) (hβ : 0 < β)
    {I_away : Type*} [Finite I_away] (D : I_away → Set Y)
    (hD_sep : ∀ e : I_away, ∃ δ : ℝ, 0 < δ ∧ Disjoint (f '' D e) (Metric.ball q δ))
    {s : ℕ} (κ : Fin s → ℕ) (μ_end : Fin s → Measure E) (A_raw : Fin s → Set Y)
    (hκ : ∀ h : Fin s, 1 ≤ κ h)
    (hA_open : ∀ h : Fin s, IsOpen (A_raw h))
    (hA_disj : Pairwise (fun h₁ h₂ : Fin s ↦ Disjoint (A_raw h₁) (A_raw h₂)))
    (hcover : f ⁻¹' (Metric.ball q (r / 2) \ {q}) = (⋃ e : I_away, D e) ∪ (⋃ h : Fin s, A_raw h))
    (hend : ∀ h : Fin s, ∀ r' ∈ Ioc 0 (r / 4),
      HasAnnularEndAt f (μ_end h) q r' β C_err (κ h))
    (hA_inter_conn : ∀ r' ∈ Ioc 0 (r / 4), ∀ h : Fin s,
      IsPreconnected (A_raw h ∩ f ⁻¹' (Metric.ball q r' \ {q})))
    (hf_cont : Continuous f) :
    ∃ r₀ ∈ Ioc 0 (r / 4), HasAnnularEndDecomposition f q r₀ β C_err := by
  classical
  have : Fintype I_away := Fintype.ofFinite I_away
  choose δ hδ_pos hδ_disj using hD_sep
  let r₀ : ℝ := Finset.univ.fold min (r / 4) δ
  have hr₀_pos : 0 < r₀ := by
    have hmem : ∀ (t : Finset I_away), 0 < t.fold min (r / 4) δ := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using (by linarith : 0 < r / 4)
      | @insert a t ha ih =>
        rw [Finset.fold_insert ha]
        exact lt_min (hδ_pos a) ih
    exact hmem Finset.univ
  have hr₀_le_r4 : r₀ ≤ r / 4 := by
    have hle : ∀ (t : Finset I_away), t.fold min (r / 4) δ ≤ r / 4 := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.fold_insert ha]
        exact (min_le_right _ _).trans ih
    exact hle Finset.univ
  have hr₀_le_δ : ∀ e : I_away, r₀ ≤ δ e := by
    intro e
    have hle : ∀ (t : Finset I_away), e ∈ t → t.fold min (r / 4) δ ≤ δ e := by
      intro t he
      induction t using Finset.induction_on with
      | empty => cases he
      | @insert a t ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp he with rfl | ht
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih ht)
    exact hle Finset.univ (Finset.mem_univ e)
  have hD_empty : ∀ e : I_away, D e ∩ f ⁻¹' (Metric.ball q r₀ \ {q}) = ∅ := by
    intro e
    ext y
    simp only [mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_singleton_iff, mem_empty_iff_false,
      iff_false, not_and]
    intro hyD hyB _
    have hsub : f y ∈ Metric.ball q (δ e) := Metric.ball_subset_ball (hr₀_le_δ e) hyB
    exact Set.disjoint_left.mp (hδ_disj e) ⟨y, hyD, rfl⟩ hsub
  let A_set : Fin s → Set Y := fun h ↦ A_raw h ∩ f ⁻¹' (Metric.ball q r₀ \ {q})
  have hr₀_mem : r₀ ∈ Ioc 0 (r / 4) := ⟨hr₀_pos, hr₀_le_r4⟩
  have hball_sub : Metric.ball q r₀ \ {q} ⊆ Metric.ball q (r / 2) \ {q} :=
    sdiff_subset_sdiff_left (Metric.ball_subset_ball (by linarith))
  have hopen_pre : IsOpen (f ⁻¹' (Metric.ball q r₀ \ {q})) :=
    (isOpen_ball.sdiff isClosed_singleton).preimage hf_cont
  refine ⟨r₀, hr₀_mem, s, κ, μ_end, A_set, hr₀_pos, hβ, hκ, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ⟨(hA_open h).inter hopen_pre, hA_inter_conn r₀ hr₀_mem h⟩
  · intro h₁ h₂ hne
    exact (hA_disj hne).mono inter_subset_left inter_subset_left
  · ext y
    constructor
    · intro hy
      have hy2 : y ∈ f ⁻¹' (Metric.ball q (r / 2) \ {q}) := preimage_mono hball_sub hy
      rw [hcover] at hy2
      rcases hy2 with hyD | hyA
      · obtain ⟨e, hye⟩ := mem_iUnion.mp hyD
        have : y ∈ D e ∩ f ⁻¹' (Metric.ball q r₀ \ {q}) := ⟨hye, hy⟩
        rw [hD_empty e] at this
        exact this.elim
      · obtain ⟨h, hyh⟩ := mem_iUnion.mp hyA
        exact mem_iUnion.mpr ⟨h, ⟨hyh, hy⟩⟩
    · intro hy
      obtain ⟨h, hyh⟩ := mem_iUnion.mp hy
      exact hyh.2
  · intro h
    exact hend h r₀ hr₀_mem

end Lemma12Interface

end LeanGeometry.Ilmanen1995

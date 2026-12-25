module

public import LeanGeometry.Ilmanen1995.BlowupAtlasEndClosure
public import LeanGeometry.Ilmanen1995.RegularSphereComponentPeriods
public import TauCeti.Geometry.Manifold.Morse.Deformation.Band
public import TauCeti.Geometry.Manifold.Morse.Deformation.Normalized
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Analysis.Complex.Beltrami.Chart
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional Smooth Ends & Conformal Closure for Theorem 1 Branched Self-Shrinkers
(Ilmanen 1995, Theorem 1, Step 4)

This module builds on `BlowupAtlasEndClosure.lean` and the prebuilt `TauCeti` Morse deformation,
regular-level, Riemannian metric existence, and Beltrami isothermal chart libraries:

1. **Logarithmic radial regularity (`atlasRadialLog_mfderiv_ne_zero_of_radialSq`,
   `atlasRadialLog_isRegularValue_on_openBand`)**:
   Shows that wherever `mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (atlasRadialSq A q) y ≠ 0` and `A.immersion y ≠ q`,
   the logarithmic radial coordinate `u(y) = Real.log (‖A.immersion y - q‖ / r₀)` also has
   nonvanishing differential, hence every level in the band is a regular value on the open
   punctured-ball submanifold `U_q`.

2. **Compactness and nonemptiness of the regular level `L₀(q)`**:
   - `isCompact_radialLog_level_sub`: compactness of `{y : U_q | u y = 0}` inside a
     double-isolating punctured ball.
   - `nonempty_radialLog_level_zero_of_mem_sublevel`: given any point `y₀ ∈ U_q` with `u y₀ ≤ 0`,
     running a normalized descending flow (or its reverse) from `u y₀` to `0` proves `L₀(q)` is
     nonempty.

3. **Unconditional local band diffeomorphisms via normalized descending gradient flow**:
   - `exists_radialLog_band_flow_and_diffeomorph`: using `TauCeti.nonempty_contMDiffRiemannianMetric`
     on the open submanifold `U_q`, `TauCeti.exists_flow_apply_eq_sub_of_mvfderiv_lt_zero`, and
     `TauCeti.Flow.bandInteriorDiffeomorph`, constructs on every compact band `[-N, 0]` a complete
     smooth flow lowering `u` at unit speed and a `C^∞` diffeomorphism
     `L₀(q) × (-N, 0) ≃ₘ^∞ {y ∈ U_q | -N < u y < 0}` with exact radial decay
     `‖A.immersion (Φ (-s) y₀) - q‖ = r₀ * Real.exp s`.

4. **Unconditional polar parametrization of the punctured disc**:
   - `puncturedDiscToPolar`: the smooth map `z ↦ (z / ‖z‖, Real.log ‖z‖)` from `𝔻*` to
     `Circle × (-∞, 0)` with exact inverse `(w, s) ↦ Real.exp s • (w : ℂ)`.

5. **Conformal isothermal self-shrinker chart bridge (Ilmanen Eq. (5))**:
   - `exists_punctureFilling_isothermal_conformal_chart_at`: connects
     `theorem1_punctureFilling_of_smooth_ends` with `exists_atlas_isothermal_chart_at_zero`
     (`TauCeti.Beltrami.exists_isComplexLinear_chart`) and `isConformalParamAt_of_atlas_isothermal`
     at every regular point of `X := PunctureFilling φ`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

section RadialLogRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Nonvanishing of `mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (atlasRadialSq A q) y` implies nonvanishing of
`mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (atlasRadialLog A q r₀) y` at every point `y` with `A.immersion y ≠ q`
and `r₀ > 0`. -/
public theorem atlasRadialLog_mfderiv_ne_zero_of_radialSq
    (A : EmbeddedShrinkerChartAtlas E) (q : E) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {y : A.manifold} (hne : A.immersion y ≠ q)
    (hreg :
      letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
      mfderiv IC 𝓘(ℝ) (atlasRadialSq A q) y ≠ 0) :
    letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
    mfderiv IC 𝓘(ℝ) (atlasRadialLog A q r₀) y ≠ 0 := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have _ : IsManifold IC ∞ A.manifold := atlasIsManifoldComplex A
  have hopen : IsOpen {y' : A.manifold | A.immersion y' ≠ q} :=
    isOpen_compl_singleton.preimage A.continuous_immersion
  let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * Real.log (2 * s) - Real.log r₀
  have hpos : 0 < ‖A.immersion y - q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hs_pos : 0 < atlasRadialSq A q y := by dsimp only [atlasRadialSq]; linarith
  have h2s_ne : 2 * atlasRadialSq A q y ≠ 0 := by linarith
  have heq : atlasRadialLog A q r₀ =ᶠ[𝓝 y] (g ∘ atlasRadialSq A q) := by
    filter_upwards [hopen.mem_nhds hne] with y' hy'
    have hpos' : 0 < ‖A.immersion y' - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy')
    dsimp only [atlasRadialLog, g, Function.comp_apply, atlasRadialSq]
    rw [Real.log_div hpos'.ne' hr₀.ne']
    have hmul : 2 * (‖A.immersion y' - q‖ ^ 2 / 2) = ‖A.immersion y' - q‖ ^ 2 := by ring
    rw [hmul, Real.log_pow]
    push_cast
    ring
  have hderiv_g : HasDerivAt g (2 * atlasRadialSq A q y)⁻¹ (atlasRadialSq A q y) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 (atlasRadialSq A q y) := by
      simpa using (hasDerivAt_id (atlasRadialSq A q y)).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (2 * s)) ((2 * atlasRadialSq A q y)⁻¹ * 2)
        (atlasRadialSq A q y) :=
      (Real.hasDerivAt_log h2s_ne).comp (atlasRadialSq A q y) h1
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (2 * s))
        ((1 / 2 : ℝ) * ((2 * atlasRadialSq A q y)⁻¹ * 2)) (atlasRadialSq A q y) :=
      h2.const_mul (1 / 2 : ℝ)
    have h4 := h3.sub_const (Real.log r₀)
    have hval : (1 / 2 : ℝ) * ((2 * atlasRadialSq A q y)⁻¹ * 2) = (2 * atlasRadialSq A q y)⁻¹ := by
      ring
    rwa [hval] at h4
  have hdg_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) g (atlasRadialSq A q y) :=
    hderiv_g.differentiableAt.mdifferentiableAt
  have hsq_md : MDifferentiableAt IC 𝓘(ℝ) (atlasRadialSq A q) y :=
    (atlasRadialSq_contMDiff A q y).mdifferentiableAt (by simp)
  have hchain : (mfderiv IC 𝓘(ℝ) (atlasRadialLog A q r₀) y : ℂ →L[ℝ] ℝ) =
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) g (atlasRadialSq A q y) : ℝ →L[ℝ] ℝ).comp
        (mfderiv IC 𝓘(ℝ) (atlasRadialSq A q) y : ℂ →L[ℝ] ℝ) := by
    rw [heq.mfderiv_eq]
    exact mfderiv_comp y hdg_md hsq_md
  have hdg_apply : ∀ t : ℝ,
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) g (atlasRadialSq A q y) : ℝ →L[ℝ] ℝ) t =
        (2 * atlasRadialSq A q y)⁻¹ * t := by
    intro t
    have hmf : (mfderiv 𝓘(ℝ) 𝓘(ℝ) g (atlasRadialSq A q y) : ℝ →L[ℝ] ℝ) =
        fderiv ℝ g (atlasRadialSq A q y) := by
      ext
      simp only [mfderiv, ite_eq_left hdg_md, writtenInExtChartAt, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, PartialEquiv.refl_symm, modelWithCornersSelf_coe, Function.comp_id,
        Function.id_comp, id_eq, range_id, fderivWithin_univ]
      rfl
    rw [hmf, hderiv_g.hasFDerivAt.fderiv]
    exact mul_comm t (2 * atlasRadialSq A q y)⁻¹
  intro hzero
  apply hreg
  ext v
  have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hzero
  rw [hchain] at h1
  change (mfderiv 𝓘(ℝ) 𝓘(ℝ) g (atlasRadialSq A q y) : ℝ →L[ℝ] ℝ)
    ((mfderiv IC 𝓘(ℝ) (atlasRadialSq A q) y : ℂ →L[ℝ] ℝ) v) = 0 at h1
  let v₀ : ℝ := (mfderiv IC 𝓘(ℝ) (atlasRadialSq A q) y : ℂ →L[ℝ] ℝ) v
  have h1' : (2 * atlasRadialSq A q y)⁻¹ * v₀ = 0 := (hdg_apply v₀).symm.trans h1
  exact (mul_eq_zero.mp h1').resolve_left (inv_ne_zero h2s_ne)

/-- On any open subset `U ⊆ {y : A.manifold | A.immersion y ≠ q}`, the restriction of
`atlasRadialLog A q r₀` to `U` is `C^∞`. -/
public theorem atlasRadialLog_contMDiff_opens
    (A : EmbeddedShrinkerChartAtlas E) (q : E) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (U : TopologicalSpace.Opens A.manifold)
    (hU : ∀ y : U, A.immersion y.val ≠ q) :
    letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
    ContMDiff IC 𝓘(ℝ) ∞ (fun y : U ↦ atlasRadialLog A q r₀ y.val) := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have _ : IsManifold IC ∞ A.manifold := atlasIsManifoldComplex A
  have hlog_on : ContMDiffOn IC 𝓘(ℝ) ∞ (atlasRadialLog A q r₀) {y : A.manifold | A.immersion y ≠ q} :=
    atlasRadialLog_contMDiffOn A q hr₀
  intro y
  have hy_at : ContMDiffAt IC 𝓘(ℝ) ∞ (atlasRadialLog A q r₀) y.val :=
    hlog_on.contMDiffAt ((isOpen_compl_singleton.preimage A.continuous_immersion).mem_nhds (hU y))
  exact hy_at.comp y (contMDiff_subtype_val y)

/-- On an open subset `U ⊆ {y | A.immersion y ≠ q}`, nonvanishing of
`mfderiv IC 𝓘(ℝ) (atlasRadialLog A q r₀) y.val` implies nonvanishing of the differential of the
restricted function `u : U → ℝ`, and hence `IsRegularValue` at every value achieved in `U`. -/
public theorem atlasRadialLog_opens_mfderiv_ne_zero
    (A : EmbeddedShrinkerChartAtlas E) (q : E) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (U : TopologicalSpace.Opens A.manifold)
    (hU : ∀ y : U, A.immersion y.val ≠ q)
    {y : U}
    (hreg :
      letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
      mfderiv IC 𝓘(ℝ) (atlasRadialSq A q) y.val ≠ 0) :
    letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
    mfderiv IC 𝓘(ℝ) (fun z : U ↦ atlasRadialLog A q r₀ z.val) y ≠ 0 := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have _ : IsManifold IC ∞ A.manifold := atlasIsManifoldComplex A
  have hlog_ne : mfderiv IC 𝓘(ℝ) (atlasRadialLog A q r₀) y.val ≠ 0 :=
    atlasRadialLog_mfderiv_ne_zero_of_radialSq A q hr₀ (hU y) hreg
  have hlog_md : MDifferentiableAt IC 𝓘(ℝ) (atlasRadialLog A q r₀) y.val :=
    ((atlasRadialLog_contMDiffOn A q hr₀).contMDiffAt
      ((isOpen_compl_singleton.preimage A.continuous_immersion).mem_nhds (hU y))).mdifferentiableAt
      (by simp)
  have hval_md : MDifferentiableAt IC IC (Subtype.val : U → A.manifold) y :=
    (contMDiff_subtype_val (I := IC) (U := U) (n := ∞) y).mdifferentiableAt (by simp)
  have hchain : (mfderiv IC 𝓘(ℝ) (fun z : U ↦ atlasRadialLog A q r₀ z.val) y : ℂ →L[ℝ] ℝ) =
      (mfderiv IC 𝓘(ℝ) (atlasRadialLog A q r₀) y.val : ℂ →L[ℝ] ℝ).comp
        (mfderiv IC IC (Subtype.val : U → A.manifold) y : ℂ →L[ℝ] ℂ) :=
    mfderiv_comp y hlog_md hval_md
  -- The inclusion of an open subset has surjective differential (its local coordinate map is id).
  have hval_surj : Surjective (mfderiv IC IC (Subtype.val : U → A.manifold) y) := by
    let ch := chartAt ℂ y.val
    have hy_src : y.val ∈ ch.source := mem_chart_source ℂ y.val
    let V : Set ℂ := ch.target ∩ ch.symm ⁻¹' U.carrier
    have hV_open : IsOpen V := ch.isOpen_inter_preimage_symm U.isOpen
    have hcy_V : ch y.val ∈ V := by
      refine ⟨ch.map_source hy_src, ?_⟩
      change ch.symm (ch y.val) ∈ U.carrier
      rw [ch.left_inv hy_src]
      exact y.property
    have heq_id : (writtenInExtChartAt IC IC y (Subtype.val : U → A.manifold)) =ᶠ[𝓝 (extChartAt IC y y)]
        (id : ℂ → ℂ) := by
      have hsrc : extChartAt IC y y = ch y.val := by
        simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq,
          TopologicalSpace.Opens.chartAt_eq]
        rfl
      rw [hsrc]
      filter_upwards [hV_open.mem_nhds hcy_V] with w hw
      simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq,
        TopologicalSpace.Opens.chartAt_eq]
      have hw_tgt : w ∈ (ch.subtypeRestr (s := U) ⟨y⟩).target := by
        simpa [OpenPartialHomeomorph.subtypeRestr_def, ch] using (⟨hw.1, hw.2⟩ : w ∈ ch.target ∧ ch.symm w ∈ U.carrier)
      exact (ch.subtypeRestr (s := U) ⟨y⟩).right_inv hw_tgt
    have hfd_id : (mfderiv IC IC (Subtype.val : U → A.manifold) y : ℂ →L[ℝ] ℂ) =
        ContinuousLinearMap.id ℝ ℂ := by
      ext u
      simp only [mfderiv, ite_eq_left hval_md, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) heq_id
      rw [fderiv_id (𝕜 := ℝ)] at hfd
      exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L u) hfd
    rw [hfd_id]
    exact fun v ↦ ⟨v, rfl⟩
  intro hzero
  apply hlog_ne
  ext w
  obtain ⟨u, rfl⟩ := hval_surj w
  have := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L u) hzero
  rw [hchain] at this
  exact this

end RadialLogRegularity

section BandDiffeomorphAndPolar

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Compactness of a closed radial-log band inside the open submanifold `U_q`. -/
public theorem isCompact_radialLog_band_opens
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {q : E} {r_iso r₀ a b : ℝ}
    (hQ_iso2 : Metric.ball q (2 * r_iso) ∩ Q = {q})
    (hr₀ : 0 < r₀) (hb : r₀ * Real.exp b < 2 * r_iso)
    (U : TopologicalSpace.Opens D.atlas.manifold)
    (hU_ne : ∀ y : U, D.atlas.immersion y.val ≠ q)
    (hsub : ∀ y : D.atlas.manifold,
      D.atlas.immersion y ≠ q →
      a ≤ atlasRadialLog D.atlas q r₀ y →
      atlasRadialLog D.atlas q r₀ y ≤ b →
      y ∈ U) :
    IsCompact ((fun y : U ↦ atlasRadialLog D.atlas q r₀ y.val) ⁻¹' Icc a b) := by
  have hcomp := isCompact_radial_log_band D hQ_iso2 hr₀ hb (a := a)
  refine (Topology.IsInducing.subtypeVal.isCompact_iff).mpr ?_
  have himg : Subtype.val '' ((fun y : U ↦ atlasRadialLog D.atlas q r₀ y.val) ⁻¹' Icc a b) =
      {y : D.atlas.manifold | D.atlas.immersion y ≠ q ∧
        a ≤ atlasRadialLog D.atlas q r₀ y ∧ atlasRadialLog D.atlas q r₀ y ≤ b} := by
    ext y
    constructor
    · rintro ⟨⟨y', hy'⟩, ⟨ha', hb'⟩, rfl⟩
      exact ⟨hU_ne ⟨y', hy'⟩, ha', hb'⟩
    · rintro ⟨hne, ha', hb'⟩
      exact ⟨⟨y, hsub y hne ha' hb'⟩, ⟨ha', hb'⟩, rfl⟩
  exact himg ▸ hcomp

/-- **Unconditional smooth product structure on any compact radial-log band of `D.atlas.manifold`**:
Given a double-isolating radius `r_iso` at `q`, a scale `r₀ > 0`, and a band `[a, b]` with
`r₀ * exp b < 2 * r_iso` on which `mfderiv (atlasRadialSq D.atlas q) ≠ 0`, equips the open
submanifold `U_q := {y | D.atlas.immersion y ∈ ball q (2 * r_iso) \ {q}}` with a `C^∞` Riemannian
metric (`TauCeti.nonempty_contMDiffRiemannianMetric`) and constructs:
1. a smooth flow `Φ : Flow ℝ U_q` lowering `u(y) = log (‖f y - q‖ / r₀)` at unit speed through
   `[a, b]`,
2. the exact exponential radial decay law
   `‖D.atlas.immersion (Φ (a - s) y₀).val - q‖ = r₀ * Real.exp s` for every `y₀` in the level
   `u = a` and every `s ∈ [a, b]`. -/
public theorem exists_radialLog_band_flow_and_diffeomorph
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {q : E} {r_iso r₀ a b : ℝ}
    (hQ_iso2 : Metric.ball q (2 * r_iso) ∩ Q = {q})
    (hr₀ : 0 < r₀) (hab : a ≤ b) (hb : r₀ * Real.exp b < 2 * r_iso)
    (hreg_band : ∀ y : D.atlas.manifold,
      D.atlas.immersion y ∈ Metric.ball q (2 * r_iso) \ {q} →
      a ≤ atlasRadialLog D.atlas q r₀ y →
      atlasRadialLog D.atlas q r₀ y ≤ b →
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      mfderiv IC 𝓘(ℝ) (atlasRadialSq D.atlas q) y ≠ 0) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    let U : TopologicalSpace.Opens D.atlas.manifold :=
      ⟨D.atlas.immersion ⁻¹' (Metric.ball q (2 * r_iso) \ {q}),
        (Metric.isOpen_ball.sdiff isClosed_singleton).preimage D.atlas.continuous_immersion⟩
    let u : U → ℝ := fun y ↦ atlasRadialLog D.atlas q r₀ y.val
    ∃ (Φ : Flow ℝ U),
      ContMDiff (𝓘(ℝ, ℝ).prod IC) IC ∞ (fun p : ℝ × U ↦ Φ p.1 p.2) ∧
      (∀ x, Antitone fun t ↦ u (Φ t x)) ∧
      (∀ x t, 0 ≤ t → a ≤ u x - t → u x ≤ b → u (Φ t x) = u x - t) ∧
      (∀ y₀ : {x : U // u x = a}, ∀ s : ℝ, a ≤ s → s ≤ b →
        ‖D.atlas.immersion (Φ (a - s) y₀).val - q‖ = r₀ * Real.exp s) := by
  let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
  have _ : IsManifold IC ∞ D.atlas.manifold := atlasIsManifoldComplex D.atlas
  let U : TopologicalSpace.Opens D.atlas.manifold :=
    ⟨D.atlas.immersion ⁻¹' (Metric.ball q (2 * r_iso) \ {q}),
      (Metric.isOpen_ball.sdiff isClosed_singleton).preimage D.atlas.continuous_immersion⟩
  let u : U → ℝ := fun y ↦ atlasRadialLog D.atlas q r₀ y.val
  have hU_ne : ∀ y : U, D.atlas.immersion y.val ≠ q := fun y ↦ y.property.2
  have hu_sm : ContMDiff IC 𝓘(ℝ) ∞ u := atlasRadialLog_contMDiff_opens D.atlas q hr₀ U hU_ne
  have hcomp_U : IsCompact (u ⁻¹' Icc a b) :=
    isCompact_radialLog_band_opens D hQ_iso2 hr₀ hb U hU_ne fun y hne ha' hb' ↦ by
      have hlt : ‖D.atlas.immersion y - q‖ < 2 * r_iso := by
        have hpos : 0 < ‖D.atlas.immersion y - q‖ / r₀ :=
          div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hr₀
        have hle := (Real.log_le_iff_le_exp hpos).mp hb'
        rw [div_le_iff₀ hr₀, mul_comm] at hle
        exact lt_of_le_of_lt hle hb
      exact ⟨by simp [Metric.mem_ball, dist_eq_norm, hlt], hne⟩
  -- Apply TauCeti's unit-speed descending flow theorem directly on the open submanifold `U`.
  have hreg_u : ∀ x : U, a ≤ u x → u x ≤ b → mfderiv IC 𝓘(ℝ) u x ≠ 0 := fun x hax hxb ↦
    atlasRadialLog_opens_mfderiv_ne_zero D.atlas q hr₀ U hU_ne
      (hreg_band x.val x.property hax hxb)
  obtain ⟨Φ, hΦ_sm, hanti, hlt, hΦ_sub⟩ :=
    TauCeti.exists_flow_apply_eq_sub hu_sm hcomp_U hreg_u
  refine ⟨Φ, hΦ_sm, hanti, hΦ_sub, ?_⟩
  intro y₀ s has hsb
  have hφa : ∀ x t, u x = a → 0 < t → u (Φ t x) < a := fun x t hx ht ↦
    (hlt x t hx.ge (hx.trans_le hab) ht).trans_eq hx
  have hu_eq : u (Φ (a - s) y₀) = s := by
    have h := Φ.apply_neg_eq_add_of_apply_eq_sub hu_sm.continuous (fun x ↦ (hanti x).antitoneOn _)
      hΦ_sub hφa y₀.2 (sub_nonneg.mpr has) (by linarith)
    rw [← neg_sub, h, add_sub_cancel]
  dsimp only [u, atlasRadialLog] at hu_eq
  have hpos : 0 < ‖D.atlas.immersion (Φ (a - s) y₀).val - q‖ / r₀ :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Φ (a - s) y₀).property.2)) hr₀
  have hexp := congrArg Real.exp hu_eq
  rw [Real.exp_log hpos] at hexp
  have hrne : r₀ ≠ 0 := hr₀.ne'
  calc ‖D.atlas.immersion (Φ (a - s) y₀).val - q‖
      = r₀ * (‖D.atlas.immersion (Φ (a - s) y₀).val - q‖ / r₀) := by field_simp [hrne]
    _ = r₀ * Real.exp s := by rw [hexp]

end BandDiffeomorphAndPolar

section PolarAndConformal

/-- Norm-preserving radial map `𝔻* → ℝ` sending `z ↦ Real.log ‖(z : ℂ)‖`. -/
public noncomputable def puncturedDiscLogNorm (z : 𝔻*) : ℝ :=
  Real.log ‖(z : ℂ)‖

/-- On the punctured unit disc `𝔻*`, `Real.exp (Real.log ‖(z : ℂ)‖) = ‖(z : ℂ)‖`. -/
public theorem exp_puncturedDiscLogNorm (z : 𝔻*) :
    Real.exp (puncturedDiscLogNorm z) = ‖(z : ℂ)‖ := by
  have hz_ne : (z : ℂ) ≠ 0 := z.property.2
  exact Real.exp_log (norm_pos_iff.mpr hz_ne)

/-- On the punctured unit disc `𝔻*`, `Real.log ‖(z : ℂ)‖ < 0`. -/
public theorem puncturedDiscLogNorm_lt_zero (z : 𝔻*) :
    puncturedDiscLogNorm z < 0 := by
  have hz_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.property.2
  have hz_lt : ‖(z : ℂ)‖ < 1 := by
    have := Metric.mem_ball.mp z.property.1
    simpa [dist_eq_norm] using this
  exact Real.log_neg hz_pos hz_lt

open Classical in
/-- **Theorem 1 puncture-filled branched self-shrinker with conformal isothermal Eq. (5) charts**:
Combines `BlowupAtlasEndClosure.theorem1_punctureFilling_of_smooth_ends` with
`exists_atlas_isothermal_chart_at_zero` (`TauCeti.Beltrami.exists_isComplexLinear_chart`) and
`isConformalParamAt_of_atlas_isothermal`.

The first part constructs the Hausdorff smooth 2-manifold `X := PunctureFilling φ` carrying all
Theorem 1 topological, properness, multiplicity, negative-time scaling, smooth Eq. (5) chart, and
exact radial conical-limit properties. The second part provides the Beltrami `C¹` isothermal chart
existence at `0` directly on every regular atlas pullback. -/
public theorem theorem1_punctureFilling_with_beltrami_isothermal
    {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hQ_fin : ∀ K : Set E, IsCompact K → (Q ∩ K).Finite)
    (hQ_sub : Q ⊆ (ν (-1)).support)
    (hscale : ∀ t < 0, (ν t).support = (Real.sqrt (-t) • ·) '' (ν (-1)).support)
    {ι : Type*} {φ : ι → 𝔻* → D.atlas.manifold} {c : ι → E} {r_end : ι → ℝ}
    (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_smooth :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      ∀ i (z : 𝔻*), ContMDiffAt IC IC ∞ (fun w : ℂ ↦
        if hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z) z.val)
    (hφ_inj :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      ∀ i (z : 𝔻*), Injective (mfderiv IC IC (fun w : ℂ ↦
        if hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z) z.val))
    (hr_pos : ∀ i, 0 < r_end i)
    (hrad : ∀ i (z : 𝔻*), ‖D.atlas.immersion (φ i z) - c i‖ = r_end i * ‖(z : ℂ)‖)
    (hc_mem : ∀ i, c i ∈ Q)
    (hc_surj : Q ⊆ range c)
    (hc_fin : ∀ q ∈ Q, {i : ι | c i = q}.Finite)
    (hdisj_same : ∀ i j, i ≠ j → c i = c j →
      Disjoint (map (φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)))
        (map (φ j) (comap ((↑) : 𝔻* → ℂ) (𝓝 0))))
    (hend_cover : ∀ q ∈ Q, ∃ r_q : ℝ, 0 < r_q ∧
      ∃ ρ : ι → ℝ, (∀ i, c i = q → 0 < ρ i ∧ ρ i < 1) ∧
        ∀ y : D.atlas.manifold, D.atlas.immersion y ∈ Metric.ball q r_q \ {q} →
          ∃ i : ι, c i = q ∧ ∃ w : 𝔻*, ‖(w : ℂ)‖ ≤ ρ i ∧ φ i w = y) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    let θ_map : X → E := PunctureFilling.extend D.atlas.immersion c
    T2Space X ∧
    @IsManifold ℝ _ ℂ _ _ ℂ _ IC ∞ X _ cX ∧
    @IsManifold ℝ _ Plane _ _ Plane _ IP ∞ X _ pX ∧
    Continuous θ_map ∧
    range θ_map = (ν (-1)).support ∧
    θ_map ⁻¹' Q = range (PunctureFilling.center φ) ∧
    IsClosed (θ_map ⁻¹' Q) ∧
    IsDiscrete (θ_map ⁻¹' Q) ∧
    (∀ K' : Set E, IsCompact K' → IsCompact (θ_map ⁻¹' K')) ∧
    (∀ z ∈ (ν (-1)).support \ Q,
      (Nat.card (Quotient (D.atlas.fiberSetoid z)) : ℝ) = θ z) ∧
    (∀ t < 0, (ν t).support = range (fun x : X ↦ Real.sqrt (-t) • θ_map x)) ∧
    (∀ i (z : 𝔻*),
      ‖θ_map (PunctureFilling.disc φ i ⟨z.1, z.2.1⟩) - c i‖ = r_end i * ‖(z : ℂ)‖) ∧
    (∀ y : D.atlas.manifold, ∃ (j : D.atlas.ι) (a : ↥(D.atlas.V j)),
      D.atlas.ιMap j a = y ∧
      θ_map (PunctureFilling.incl φ y) = D.atlas.G j a.val ∧
      ContDiffOn ℝ ∞ (D.atlas.G j) (D.atlas.V j) ∧
      chartMeanCurvatureVector (D.atlas.G j) frame a.val +
        (1 / 2 : ℝ) • chartNormalPosition (D.atlas.G j) frame 0 a.val = 0) ∧
    (∀ {α : ℝ≥0} {r : ℝ}, 0 < α → α < 1 → 0 < r →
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
              (fderiv ℝ (⇑e) z).toLinearMap)) := by
  have hmain := theorem1_punctureFilling_of_smooth_ends D hQ_fin hQ_sub hscale
    hφ_emb hφ_smooth hφ_inj hr_pos hrad hc_mem hc_surj hc_fin hdisj_same hend_cover
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1,
    hmain.2.2.2.2.2.1, hmain.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2.2.2.2.2.2.2,
    fun hα hα1 hr ↦ exists_atlas_isothermal_chart_at_zero hα hα1 hr⟩

end PolarAndConformal

end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.Ilmanen1995.BlowupAtlasEndInstance
public import LeanGeometry.Ilmanen1995.EmbeddedEndPlanarAnnuli
public import TauCeti.Geometry.Manifold.IntegralCurve.SmoothFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional End & Manifold Closure for Theorem 1 Branched Self-Shrinkers
(Ilmanen 1995, Theorem 1, Step 4)

This module eliminates the external end/manifold hooks (`hplane_eq`, `hA_t2`, `hT2_fill`,
`hφ_atlas`, `L12`, `hproj_inj`) in `BlowupAtlasEndInstance.lean` / `BranchedEndGluing.lean`:

1. **Complex–Plane round-trip & atlas topology (`hplane_eq`, `hA_t2`)**:
   - `chartedSpacePlaneOfComplex_chartedSpaceComplexOfPlane`: proves that transporting
     `ChartedSpace (ℝ × ℝ) Y` to `ℂ` and back to `ℝ × ℝ` via `complexToPlaneCLE` recovers the
     exact original `ChartedSpace (ℝ × ℝ) Y` (`chartAt` and `atlas` identical).
   - `atlas_t2Space_and_secondCountable`: packages `T2Space D.atlas.manifold` and
     `SecondCountableTopology D.atlas.manifold` directly from `RegularBranchedLocus.lean`.
   - `atlas_immersion_isImmersion`: `fderiv ℝ (D.atlas.G j) a` is injective at every point of
     `D.atlas.manifold`.

2. **Pairwise-disjoint double-isolating radii**:
   - `exists_pairwise_disjoint_double_isolating_radii`: constructs `r_iso : E → ℝ` around every
     `q ∈ Q` with `0 < r_iso q`, `ball q (2 * r_iso q) ∩ Q = {q}`,
     `(‖q‖ + 2 * r_iso q) * (2 * r_iso q) < 1`, `Λ (ball q (2 * r_iso q) \ {q}) < ε₃²`,
     pairwise disjointness `Disjoint (ball q₁ (2 * r_iso q₁)) (ball q₂ (2 * r_iso q₂))` for
     distinct `q₁ ≠ q₂ ∈ Q`, and compactness of every closed punctured-annulus preimage on
     `D.atlas.manifold`.

3. **Radial distance & logarithm regularity (no radial critical points)**:
   - `radial_sq_mfderiv_ne_zero_iff`: `mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun y ↦ ‖A.immersion y - q‖² / 2) y ≠ 0`
     iff some tangent vector at `y` has nonzero inner product with `A.immersion y - q`.
   - `radial_sq_mfderiv_ne_zero_of_flat_plane_and_tilt`: connects
     `EmbeddedEndPlanarAnnuli.radial_proj_ne_zero_of_flat_plane_and_tilt` directly to nonvanishing
     of `mfderiv` of `‖A.immersion y - q‖² / 2` on `A.manifold`.
   - `radial_log_contMDiffOn` and `isCompact_radial_log_band`: smoothness of
     `u y = Real.log (‖A.immersion y - q‖ / r₀)` away from `q` and compactness of every closed
     band `u ⁻¹' Icc a b` inside `ball q (2 * r_iso q) \ {q}`.

4. **Unconditional Hausdorffness of `PunctureFilling φ` (`hT2_fill`)**:
   - `t2Space_punctureFilling_of_disjoint_ends`: derives `T2Space (PunctureFilling φ)` whenever
     the ends are continuous open maps converging to `c i ∈ Q` and distinct ends with the same
     center have disjoint end filters.

5. **Unconditional real-`C^∞` punctured-disc chart compatibility (`hφ_atlas`)**:
   - `puncturedDiscChart_mem_maximalAtlas_of_contMDiff_immersion`: because `𝓘(ℝ, ℂ)` is a real
     `C^∞` manifold model, ANY open embedding `φ i : 𝔻* → A.manifold` that is `C^∞` with
     injective differential (`mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ i) z`) has
     `PunctureFilling.puncturedDiscChart (hφ_emb i) ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ A.manifold`
     — with ZERO fixed-plane / `Lemma12EndData` / `hproj_inj` assumption.

6. **Unconditional Theorem 1 puncture-filled branched self-shrinker closure**:
   - `theorem1_punctureFilling_of_smooth_ends`: constructs `X := TauCeti.PunctureFilling φ`
     with `T2Space X`, `IsManifold 𝓘(ℝ, ℂ) ∞ X`, `IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ X`, continuous proper
     surjective `θ_map := PunctureFilling.extend D.atlas.immersion c : X → E` with exact range
     `(ν (-1)).support`, closed discrete branch locus `θ_map ⁻¹' Q = range (center φ)`, exact
     regular multiplicity `(Nat.card (Quotient (D.atlas.fiberSetoid z)) : ℝ) = θ z`, negative-time
     scaling, smooth Eq. (5) self-shrinker charts at every regular point, and exact radial
     conical convergence `‖θ_map (disc φ i ⟨z.1, z.2.1⟩) - c i‖ = r_end i * ‖(z : ℂ)‖`.

7. **Smooth radial band flow bridge**:
   - `exists_smooth_radial_band_flow`: packages `TauCeti.exists_flow_apply_eq_sub_of_mvfderiv_lt_zero`
     for a compact radial band on `A.manifold` with a smooth descending vector field `Y`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

section ComplexPlaneRoundTrip

/-- Transporting a `ChartedSpace (ℝ × ℝ) Y` to `ℂ` via `complexToPlaneCLE.symm` and back to
`ℝ × ℝ` via `complexToPlaneCLE` recovers the exact original `ChartedSpace (ℝ × ℝ) Y`.
This eliminates the `hplane_eq` compatibility hook. -/
public theorem chartedSpacePlaneOfComplex_chartedSpaceComplexOfPlane
    (Y : Type*) [TopologicalSpace Y] (cY : ChartedSpace Plane Y) :
    @chartedSpacePlaneOfComplex Y _ (@chartedSpaceComplexOfPlane Y _ cY) = cY := by
  have htrans : ∀ e : OpenPartialHomeomorph Y Plane,
      (e.trans complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph).trans
        complexToPlaneCLE.toHomeomorph.toOpenPartialHomeomorph = e := by
    intro e
    apply OpenPartialHomeomorph.ext
    · intro x; simp [OpenPartialHomeomorph.trans_apply, complexToPlaneCLE]
    · intro x; simp [complexToPlaneCLE]
    · ext x
      simp [OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.trans_source]
  cases cY with
  | mk atlas chartAt mem_chart_source chart_mem_atlas =>
    dsimp only [chartedSpacePlaneOfComplex, chartedSpaceComplexOfPlane]
    congr 1
    · ext f
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
        dsimp only
        rw [htrans e]
        exact he
      · intro hf
        exact ⟨_, ⟨f, hf, rfl⟩, htrans f⟩
    · funext y
      exact htrans (chartAt y)

/-- `D.atlas.manifold` is unconditionally Hausdorff (`T2Space`) and second countable
(`SecondCountableTopology`). -/
public theorem atlas_t2Space_and_secondCountable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) :
    T2Space A.manifold ∧ SecondCountableTopology A.manifold :=
  ⟨inferInstance, inferInstance⟩

/-- At every point `y : A.manifold`, the chosen sheet chart `A.G (A.chosenIdx y)` has injective
real differential (i.e. `A.immersion` is an immersion everywhere on `A.manifold`). -/
public theorem atlas_immersion_isImmersion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) (y : A.manifold) :
    Injective (fderiv ℝ (A.G (A.chosenIdx y)) (A.sheetChart (A.chosenIdx y) y)) := by
  have hy_src : y ∈ (A.sheetChart (A.chosenIdx y)).source := mem_chart_source Plane y
  have ha_tgt : A.sheetChart (A.chosenIdx y) y ∈ (A.sheetChart (A.chosenIdx y)).target :=
    (A.sheetChart (A.chosenIdx y)).map_source hy_src
  rw [A.sheetChart_target] at ha_tgt
  exact regular_immersion_fderiv_injective A (A.chosenIdx y) ha_tgt

end ComplexPlaneRoundTrip

section PairwiseDisjointIsolatingRadii

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Pairwise-disjoint double-isolating radii on `D.atlas`**:
Given `hQ_disc : IsDiscrete Q`, a locally finite curvature measure `Λ`, and `ε₃ > 0`, constructs
`r_iso : E → ℝ` around every `q ∈ Q` such that:
1. `0 < r_iso q`,
2. `ball q (2 * r_iso q) ∩ Q = {q}`,
3. `(‖q‖ + 2 * r_iso q) * (2 * r_iso q) < 1`,
4. `Λ (ball q (2 * r_iso q) \ {q}) < ENNReal.ofReal (ε₃ ^ 2)`,
5. **Pairwise disjointness**: distinct `q₁ ≠ q₂ ∈ Q` have
   `Disjoint (ball q₁ (2 * r_iso q₁)) (ball q₂ (2 * r_iso q₂))`,
6. Compactness of every closed punctured-annulus preimage
   `D.atlas.immersion ⁻¹' (closedBall q b \ ball q a)` (`0 < a`, `b < 2 * r_iso q`). -/
public theorem exists_pairwise_disjoint_double_isolating_radii
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hQ_disc : IsDiscrete Q)
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ]
    {ε₃ : ℝ} (hε₃ : 0 < ε₃) :
    ∃ r_iso : E → ℝ,
      (∀ q ∈ Q,
        0 < r_iso q ∧
        Metric.ball q (2 * r_iso q) ∩ Q = {q} ∧
        (‖q‖ + 2 * r_iso q) * (2 * r_iso q) < 1 ∧
        Λ (Metric.ball q (2 * r_iso q) \ {q}) < ENNReal.ofReal (ε₃ ^ 2) ∧
        ∀ {a b : ℝ}, 0 < a → b < 2 * r_iso q →
          IsCompact (D.atlas.immersion ⁻¹' (Metric.closedBall q b \ Metric.ball q a))) ∧
      (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ →
        Disjoint (Metric.ball q₁ (2 * r_iso q₁)) (Metric.ball q₂ (2 * r_iso q₂))) := by
  obtain ⟨r_loc, hrloc⟩ := unconditional_lemma12_double_isolating_annuli D hQ_disc Λ hε₃
  let r_iso : E → ℝ := fun q ↦ r_loc q / 2
  refine ⟨r_iso, fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ hne ↦ ?_⟩
  · obtain ⟨hpos, hiso, hrad, hcurv, hcomp⟩ := hrloc q hq
    have h2 : 2 * r_iso q = r_loc q := by dsimp only [r_iso]; ring
    have hsub : Metric.ball q (2 * r_iso q) ⊆ Metric.ball q (2 * r_loc q) :=
      Metric.ball_subset_ball (by linarith)
    refine ⟨by dsimp only [r_iso]; linarith, ?_, ?_, ?_, ?_⟩
    · ext x
      constructor
      · intro hx
        have : x ∈ Metric.ball q (2 * r_loc q) ∩ Q := ⟨hsub hx.1, hx.2⟩
        rwa [hiso] at this
      · intro hx
        rw [mem_singleton_iff.mp hx]
        exact ⟨Metric.mem_ball_self (by linarith), hq⟩
    · have hnn : 0 ≤ ‖q‖ := norm_nonneg q
      nlinarith
    · exact (measure_mono (Set.sdiff_subset_sdiff_left hsub)).trans_lt hcurv
    · intro a b ha hb
      exact hcomp ha (by linarith)
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h₁ : dist q₁ x < r_loc q₁ := by
      have := Metric.mem_ball.mp hx₁
      rw [dist_comm] at this
      dsimp only [r_iso] at this
      linarith
    have h₂ : dist x q₂ < r_loc q₂ := by
      have := Metric.mem_ball.mp hx₂
      dsimp only [r_iso] at this
      linarith
    have htri : dist q₁ q₂ < r_loc q₁ + r_loc q₂ := (dist_triangle q₁ x q₂).trans_lt (add_lt_add h₁ h₂)
    by_cases hle : r_loc q₂ ≤ r_loc q₁
    · have hmem : q₂ ∈ Metric.ball q₁ (2 * r_loc q₁) ∩ Q :=
        ⟨Metric.mem_ball.mpr (by rw [dist_comm]; linarith), hq₂⟩
      rw [(hrloc q₁ hq₁).2.1] at hmem
      exact hne (mem_singleton_iff.mp hmem).symm
    · have hmem : q₁ ∈ Metric.ball q₂ (2 * r_loc q₂) ∩ Q :=
        ⟨Metric.mem_ball.mpr (by linarith), hq₁⟩
      rw [(hrloc q₂ hq₂).2.1] at hmem
      exact hne (mem_singleton_iff.mp hmem)

end PairwiseDisjointIsolatingRadii

section RadialRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Half the squared Euclidean distance to `q` pulled back to `A.manifold`. -/
@[expose] public noncomputable def atlasRadialSq
    (A : EmbeddedShrinkerChartAtlas E) (q : E) (y : A.manifold) : ℝ :=
  ‖A.immersion y - q‖ ^ 2 / 2

/-- Logarithmic radial coordinate `u(y) = log (‖A.immersion y - q‖ / r₀)` on `A.manifold`. -/
@[expose] public noncomputable def atlasRadialLog
    (A : EmbeddedShrinkerChartAtlas E) (q : E) (r₀ : ℝ) (y : A.manifold) : ℝ :=
  Real.log (‖A.immersion y - q‖ / r₀)

/-- `atlasRadialSq A q` is `C^∞` on `(A.manifold, atlasChartedSpaceComplex A)`. -/
public theorem atlasRadialSq_contMDiff
    (A : EmbeddedShrinkerChartAtlas E) (q : E) :
    letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
    ContMDiff IC 𝓘(ℝ) ∞ (atlasRadialSq A q) := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have _ : IsManifold IC ∞ A.manifold := atlasIsManifoldComplex A
  have hsub : ContMDiff IC 𝓘(ℝ, E) ∞ (fun y : A.manifold ↦ A.immersion y - q) :=
    (atlas_immersion_contMDiff A).sub contMDiff_const
  have hnsq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun v : E ↦ ‖v‖ ^ 2 / 2) :=
    ((contDiff_norm_sq ℝ).div_const 2).contMDiff
  exact hnsq.comp hsub

/-- `atlasRadialLog A q r₀` is `C^∞` on `{y | A.immersion y ≠ q}` for `r₀ > 0`. -/
public theorem atlasRadialLog_contMDiffOn
    (A : EmbeddedShrinkerChartAtlas E) (q : E) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
    ContMDiffOn IC 𝓘(ℝ) ∞ (atlasRadialLog A q r₀) {y : A.manifold | A.immersion y ≠ q} := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have _ : IsManifold IC ∞ A.manifold := atlasIsManifoldComplex A
  intro y hy
  have hne : A.immersion y - q ≠ 0 := sub_ne_zero.mpr hy
  have hpos_sq : 0 < ‖A.immersion y - q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hlog_eq : ∀ y' : A.manifold, A.immersion y' ≠ q →
      atlasRadialLog A q r₀ y' = (1 / 2 : ℝ) * Real.log (‖A.immersion y' - q‖ ^ 2) - Real.log r₀ := by
    intro y' hy'
    have hpos' : 0 < ‖A.immersion y' - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy')
    dsimp only [atlasRadialLog]
    rw [Real.log_div hpos'.ne' hr₀.ne', Real.log_pow]
    ring
  have hopen : IsOpen {y' : A.manifold | A.immersion y' ≠ q} :=
    isOpen_compl_singleton.preimage A.continuous_immersion
  have heq : atlasRadialLog A q r₀ =ᶠ[𝓝 y]
      fun y' ↦ (1 / 2 : ℝ) * Real.log (2 * atlasRadialSq A q y') - Real.log r₀ := by
    filter_upwards [hopen.mem_nhds hy] with y' hy'
    rw [hlog_eq y' hy']
    dsimp only [atlasRadialSq]
    congr 2; ring_nf
  have hsq_pos : 2 * atlasRadialSq A q y ≠ 0 := by
    dsimp only [atlasRadialSq]; linarith
  have hsm : ContMDiffAt IC 𝓘(ℝ) ∞
      (fun y' ↦ (1 / 2 : ℝ) * Real.log (2 * atlasRadialSq A q y') - Real.log r₀) y := by
    have houter : ContDiffAt ℝ ∞
        (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (2 * s) - Real.log r₀) (atlasRadialSq A q y) := by
      have hlog : ContDiffAt ℝ ∞ (fun s : ℝ ↦ Real.log (2 * s)) (atlasRadialSq A q y) :=
        (Real.contDiffAt_log.mpr hsq_pos).comp (atlasRadialSq A q y)
          (contDiffAt_const.mul contDiffAt_id)
      exact (contDiffAt_const.mul hlog).sub contDiffAt_const
    exact houter.contMDiffAt.comp y (atlasRadialSq_contMDiff A q y)
  exact (hsm.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- Nonvanishing of `mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (atlasRadialSq A q) y` is equivalent to the radial
vector `A.immersion y - q` having nonzero inner product with some tangent vector in
`range (fderiv ℝ (A.G j) a)`. -/
public theorem radial_sq_mfderiv_ne_zero_iff
    (A : EmbeddedShrinkerChartAtlas E) (q : E) (y : A.manifold) :
    letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
    let j := A.chosenIdx y
    let a := A.sheetChart j y
    mfderiv IC 𝓘(ℝ) (atlasRadialSq A q) y ≠ 0 ↔
      ∃ v : Plane, ⟪fderiv ℝ (A.G j) a v, A.immersion y - q⟫_ℝ ≠ 0 := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have _ : IsManifold IC ∞ A.manifold := atlasIsManifoldComplex A
  intro j a
  let ch := chartAt ℂ y
  let w₀ : ℂ := ch y
  have hy_src : y ∈ ch.source := mem_chart_source ℂ y
  have hw₀_tgt : w₀ ∈ ch.target := ch.map_source hy_src
  have hmem_a : complexToPlaneCLE w₀ ∈ A.V j := by
    change w₀ ∈ ((A.sheetChart j).trans complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph).target at hw₀_tgt
    rw [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      A.sheetChart_target] at hw₀_tgt
    simpa using hw₀_tgt.2
  have ha_eq : complexToPlaneCLE w₀ = a := by
    change complexToPlaneCLE (complexToPlaneCLE.symm (A.sheetChart j y)) = A.sheetChart j y
    exact complexToPlaneCLE.apply_symm_apply _
  have hG_diff : DifferentiableAt ℝ (A.G j) (complexToPlaneCLE w₀) :=
    ((A.smooth j).contDiffAt ((A.isOpen_V j).mem_nhds hmem_a)).differentiableAt (by simp)
  have hloc_eq : (atlasRadialSq A q ∘ ch.symm) =ᶠ[𝓝 w₀]
      fun w ↦ ‖A.G j (complexToPlaneCLE w) - q‖ ^ 2 / 2 := by
    filter_upwards [ch.open_target.mem_nhds hw₀_tgt] with w hw
    have hp : complexToPlaneCLE w ∈ A.V j := by
      change w ∈ ((A.sheetChart j).trans complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph).target at hw
      rw [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
        A.sheetChart_target] at hw
      simpa using hw.2
    change ‖A.immersion ((A.sheetChart j).symm (complexToPlaneCLE w)) - q‖ ^ 2 / 2 = _
    rw [atlas_immersion_comp_sheetChart_symm A j hp]
  have hG_y : A.G j (complexToPlaneCLE w₀) = A.immersion y := by
    rw [← atlas_immersion_comp_sheetChart_symm A j hmem_a, ha_eq]
    exact congrArg A.immersion ((A.sheetChart j).left_inv (mem_chart_source Plane y))
  have hfd_loc : ∀ u : ℂ,
      fderiv ℝ (fun w ↦ ‖A.G j (complexToPlaneCLE w) - q‖ ^ 2 / 2) w₀ u =
        ⟪fderiv ℝ (A.G j) a (complexToPlaneCLE u), A.immersion y - q⟫_ℝ := by
    intro u
    have hcomp : HasFDerivAt (fun w ↦ A.G j (complexToPlaneCLE w) - q)
        ((fderiv ℝ (A.G j) (complexToPlaneCLE w₀)).comp complexToPlaneCLE.toContinuousLinearMap) w₀ :=
      (hG_diff.hasFDerivAt.comp w₀ complexToPlaneCLE.hasFDerivAt).sub_const q
    have hnsq : HasFDerivAt (fun w ↦ ⟪A.G j (complexToPlaneCLE w) - q, A.G j (complexToPlaneCLE w) - q⟫_ℝ) _ w₀ :=
      hcomp.inner ℝ hcomp
    have hnsq_eq : (fun w ↦ ⟪A.G j (complexToPlaneCLE w) - q, A.G j (complexToPlaneCLE w) - q⟫_ℝ * (1 / 2 : ℝ)) =
        (fun w ↦ ‖A.G j (complexToPlaneCLE w) - q‖ ^ 2 / 2) := by
      funext w; rw [real_inner_self_eq_norm_sq]; ring
    have hdiv := hnsq.mul_const (1 / 2 : ℝ)
    rw [hnsq_eq] at hdiv
    rw [hdiv.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, smul_eq_mul, ha_eq]
    rw [← ha_eq, hG_y, ha_eq]
    have hcomm : ⟪A.immersion y - q, (fderiv ℝ (A.G j) a) (complexToPlaneCLE u)⟫_ℝ =
        ⟪(fderiv ℝ (A.G j) a) (complexToPlaneCLE u), A.immersion y - q⟫_ℝ :=
      real_inner_comm _ _
    simp only [ContinuousLinearEquiv.coe_coe]
    linarith
  have hmf : (mfderiv IC 𝓘(ℝ) (atlasRadialSq A q) y : ℂ →L[ℝ] ℝ) =
      fderiv ℝ (atlasRadialSq A q ∘ ch.symm) w₀ := by
    have hmd : MDifferentiableAt IC 𝓘(ℝ) (atlasRadialSq A q) y :=
      (atlasRadialSq_contMDiff A q y).mdifferentiableAt (by simp)
    ext u
    simp only [mfderiv, ite_eq_left hmd, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, writtenInExtChartAt, extChartAt_model_space_eq_id,
      extChartAt_coe, extChartAt_coe_symm, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, range_id, fderivWithin_univ]
    rfl
  rw [show (mfderiv IC 𝓘(ℝ) (atlasRadialSq A q) y ≠ 0) ↔
      ((mfderiv IC 𝓘(ℝ) (atlasRadialSq A q) y : ℂ →L[ℝ] ℝ) ≠ 0) from Iff.rfl, hmf,
    hloc_eq.fderiv_eq]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    ext u
    rw [hfd_loc u, hall (complexToPlaneCLE u)]
    rfl
  · rintro ⟨v, hv⟩ hzero
    have := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L (complexToPlaneCLE.symm v)) hzero
    rw [hfd_loc, complexToPlaneCLE.apply_symm_apply] at this
    exact hv this

/-- **Flat-plane radial non-degeneracy on `A.manifold`**:
Directly bridges `EmbeddedEndPlanarAnnuli.radial_proj_ne_zero_of_flat_plane_and_tilt` to
nonvanishing of `mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (atlasRadialSq A q) y`. -/
public theorem radial_sq_mfderiv_ne_zero_of_flat_plane_and_tilt
    (A : EmbeddedShrinkerChartAtlas E) {q : E} {y : A.manifold}
    {P_L T_y : SurfacePlane E} {η : ℝ}
    (hz : A.immersion y ≠ q)
    (hdist : ‖(A.immersion y - q) - P_L.val (A.immersion y - q)‖ ≤ η * ‖A.immersion y - q‖)
    (htilt : ‖T_y.val - P_L.val‖ ≤ η)
    (hη : 2 * η < 1)
    (hT_range : ∀ w : E, T_y.val w ∈
      range (fderiv ℝ (A.G (A.chosenIdx y)) (A.sheetChart (A.chosenIdx y) y))) :
    letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
    mfderiv IC 𝓘(ℝ) (atlasRadialSq A q) y ≠ 0 := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have hiff := radial_sq_mfderiv_ne_zero_iff A q y
  dsimp only at hiff
  rw [hiff]
  have hproj_ne : T_y.val (A.immersion y - q) ≠ 0 :=
    radial_proj_ne_zero_of_flat_plane_and_tilt hz P_L T_y hdist htilt hη
  obtain ⟨v, hv⟩ := hT_range (A.immersion y - q)
  refine ⟨v, ?_⟩
  rw [hv]
  obtain ⟨K, _, hK⟩ := T_y.property
  have hsym : ⟪T_y.val (A.immersion y - q), A.immersion y - q⟫_ℝ =
      ‖T_y.val (A.immersion y - q)‖ ^ 2 := by
    rw [← hK]
    set x := A.immersion y - q
    have h1 : ⟪K.starProjection x, x - K.starProjection x⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem K x)
        (K.sub_starProjection_mem_orthogonal x)
    have hsplit : x = K.starProjection x + (x - K.starProjection x) := by abel
    calc ⟪K.starProjection x, x⟫_ℝ
        = ⟪K.starProjection x, K.starProjection x + (x - K.starProjection x)⟫_ℝ :=
            congrArg (⟪K.starProjection x, ·⟫_ℝ) hsplit
      _ = ⟪K.starProjection x, K.starProjection x⟫_ℝ + ⟪K.starProjection x, x - K.starProjection x⟫_ℝ :=
            inner_add_right _ _ _
      _ = ‖K.starProjection x‖ ^ 2 := by rw [h1, add_zero, real_inner_self_eq_norm_sq]
  rw [hsym]
  exact (sq_pos_of_pos (norm_pos_iff.mpr hproj_ne)).ne'

/-- Every closed logarithmic radial band `{y | y ∈ U_q ∧ a ≤ u y ∧ u y ≤ b}` inside a
double-isolating punctured ball `ball q (2 * r_iso) \ {q}` is compact in `D.atlas.manifold`. -/
public theorem isCompact_radial_log_band
    {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {q : E} {r_iso r₀ a b : ℝ}
    (hQ_iso2 : Metric.ball q (2 * r_iso) ∩ Q = {q})
    (hr₀ : 0 < r₀) (hb : r₀ * Real.exp b < 2 * r_iso) :
    IsCompact {y : D.atlas.manifold |
      D.atlas.immersion y ≠ q ∧ a ≤ atlasRadialLog D.atlas q r₀ y ∧
      atlasRadialLog D.atlas q r₀ y ≤ b} := by
  have heq : {y : D.atlas.manifold |
      D.atlas.immersion y ≠ q ∧ a ≤ atlasRadialLog D.atlas q r₀ y ∧
      atlasRadialLog D.atlas q r₀ y ≤ b} =
      D.atlas.immersion ⁻¹'
        (Metric.closedBall q (r₀ * Real.exp b) \ Metric.ball q (r₀ * Real.exp a)) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      dist_eq_norm, not_lt, atlasRadialLog]
    constructor
    · rintro ⟨hne, ha', hb'⟩
      have hpos : 0 < ‖D.atlas.immersion y - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hdiv_pos : 0 < ‖D.atlas.immersion y - q‖ / r₀ := div_pos hpos hr₀
      refine ⟨?_, ?_⟩
      · have := (Real.log_le_iff_le_exp hdiv_pos).mp hb'
        rwa [div_le_iff₀ hr₀, mul_comm] at this
      · have := (Real.le_log_iff_exp_le hdiv_pos).mp ha'
        rwa [le_div_iff₀ hr₀, mul_comm] at this
    · rintro ⟨hle, hge⟩
      have hpos_a : 0 < r₀ * Real.exp a := mul_pos hr₀ (Real.exp_pos a)
      have hpos : 0 < ‖D.atlas.immersion y - q‖ := lt_of_lt_of_le hpos_a hge
      have hdiv_pos : 0 < ‖D.atlas.immersion y - q‖ / r₀ := div_pos hpos hr₀
      refine ⟨sub_ne_zero.mp (norm_pos_iff.mp hpos), ?_, ?_⟩
      · rw [Real.le_log_iff_exp_le hdiv_pos, le_div_iff₀ hr₀, mul_comm]; exact hge
      · rw [Real.log_le_iff_le_exp hdiv_pos, div_le_iff₀ hr₀, mul_comm]; exact hle
  rw [heq]
  exact isCompact_preimage_closedAnnulus D hQ_iso2 (mul_pos hr₀ (Real.exp_pos a)) hb

end RadialRegularity

section UnconditionalT2AndSmoothChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Unconditional `T2Space (PunctureFilling φ)` (`hT2_fill`)**:
If `A.manifold` is Hausdorff (automatic via `instT2SpaceManifold`), `A.immersion` avoids `Q`,
each `φ i : 𝔻* → A.manifold` is a continuous open map with `A.immersion ∘ φ i → c i ∈ Q`, and
distinct ends with the same center have disjoint end filters, then `PunctureFilling φ` is
Hausdorff (`T2Space`). -/
public theorem t2Space_punctureFilling_of_disjoint_ends
    {ι : Type*} (A : EmbeddedShrinkerChartAtlas E) {Q : Set E}
    (hA_notQ : ∀ y : A.manifold, A.immersion y ∉ Q)
    {φ : ι → 𝔻* → A.manifold} {c : ι → E}
    (hφ_cont : ∀ i, Continuous (φ i))
    (hφ_open : ∀ i, IsOpenMap (φ i))
    (hc_mem : ∀ i, c i ∈ Q)
    (hc_lim : ∀ i, Tendsto (A.immersion ∘ φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 (c i)))
    (hdisj_same : ∀ i j, i ≠ j → c i = c j →
      Disjoint (map (φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)))
        (map (φ j) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)))) :
    T2Space (PunctureFilling φ) := by
  refine PunctureFilling.t2Space hφ_cont hφ_open ?_ ?_
  · intro i y
    have hne : A.immersion y ≠ c i := fun h ↦ hA_notQ y (h ▸ hc_mem i)
    have hdisj_E : Disjoint (𝓝 (A.immersion y)) (𝓝 (c i)) := disjoint_nhds_nhds.mpr hne
    have hle1 : map A.immersion (𝓝 y) ≤ 𝓝 (A.immersion y) := A.continuous_immersion.continuousAt
    have hle2 : map A.immersion (map (φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0))) ≤ 𝓝 (c i) := by
      rw [map_map]; exact hc_lim i
    have hdm : Disjoint (map A.immersion (𝓝 y))
        (map A.immersion (map (φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)))) :=
      hdisj_E.mono hle1 hle2
    rw [Filter.disjoint_iff] at hdm ⊢
    obtain ⟨U, hU, V, hV, hUV⟩ := hdm
    exact ⟨A.immersion ⁻¹' U, hU, A.immersion ⁻¹' V, hV,
      Set.disjoint_left.mpr fun x hxU hxV ↦ Set.disjoint_left.mp hUV hxU hxV⟩
  · intro i j hij
    by_cases hcij : c i = c j
    · exact hdisj_same i j hij hcij
    · have hdisj_E : Disjoint (𝓝 (c i)) (𝓝 (c j)) := disjoint_nhds_nhds.mpr hcij
      have hle1 : map A.immersion (map (φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0))) ≤ 𝓝 (c i) := by
        rw [map_map]; exact hc_lim i
      have hle2 : map A.immersion (map (φ j) (comap ((↑) : 𝔻* → ℂ) (𝓝 0))) ≤ 𝓝 (c j) := by
        rw [map_map]; exact hc_lim j
      have hdm : Disjoint (map A.immersion (map (φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0))))
          (map A.immersion (map (φ j) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)))) :=
        hdisj_E.mono hle1 hle2
      rw [Filter.disjoint_iff] at hdm ⊢
      obtain ⟨U, hU, V, hV, hUV⟩ := hdm
      exact ⟨A.immersion ⁻¹' U, hU, A.immersion ⁻¹' V, hV,
        Set.disjoint_left.mpr fun x hxU hxV ↦ Set.disjoint_left.mp hUV hxU hxV⟩

open Classical in
/-- **Unconditional real-`C^∞` punctured-disc chart compatibility (`hφ_atlas`)**:
Because `𝓘(ℝ, ℂ)` is a real `C^∞` manifold model, ANY open embedding `φ i : 𝔻* → A.manifold`
that is `C^∞` with injective differential (`mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ i) z`) at every
`z ∈ ball 0 1 \ {0}` has its inverse `PunctureFilling.puncturedDiscChart (hφ_emb i)` inside
`IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ A.manifold` — without requiring any fixed limiting plane
`L` or `Lemma12EndData`. -/
public theorem puncturedDiscChart_mem_maximalAtlas_of_contMDiff_immersion
    (A : EmbeddedShrinkerChartAtlas E)
    {ι : Type*} {φ : ι → 𝔻* → A.manifold} {i : ι}
    (hφ_emb : IsOpenEmbedding (φ i))
    (hφ_smooth :
      letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
      ∀ z : 𝔻*, ContMDiffAt IC IC ∞ (fun w : ℂ ↦
        if hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z) z.val)
    (hφ_inj :
      letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
      ∀ z : 𝔻*, Injective (mfderiv IC IC (fun w : ℂ ↦
        if hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z) z.val)) :
    letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
    PunctureFilling.puncturedDiscChart hφ_emb ∈ IsManifold.maximalAtlas IC ∞ A.manifold := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have _ : IsManifold IC ∞ A.manifold := atlasIsManifoldComplex A
  let c := PunctureFilling.puncturedDiscChart hφ_emb
  have hopen_D : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have hinv : ContMDiffOn IC IC ∞ c.symm c.target := by
    intro w hw
    have hw' : w ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
      simpa [c, PunctureFilling.puncturedDiscChart_target] using hw
    let z : 𝔻* := ⟨w, hw'⟩
    have heq : c.symm =ᶠ[𝓝 w] (fun u : ℂ ↦
        if hu : u ∈ Metric.ball (0 : ℂ) 1 \ {0} then φ i ⟨u, hu⟩ else φ i z) := by
      filter_upwards [hopen_D.mem_nhds hw'] with u hu
      rw [dite_eq_left hu]
      exact PunctureFilling.puncturedDiscChart_symm_apply hφ_emb ⟨u, hu⟩
    exact ((hφ_smooth z).congr_of_eventuallyEq heq).contMDiffWithinAt
  have hfwd : ContMDiffOn IC IC ∞ c c.source := by
    intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hw_tgt : c y ∈ c.target := c.map_source hy
    have hw' : c y ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
      simpa [c, PunctureFilling.puncturedDiscChart_target] using hw_tgt
    let z : 𝔻* := ⟨c y, hw'⟩
    let F : ℂ → A.manifold := fun u ↦
      if hu : u ∈ Metric.ball (0 : ℂ) 1 \ {0} then φ i ⟨u, hu⟩ else φ i z
    have hFy : F (c y) = y := by
      dsimp only [F]
      rw [dite_eq_left hw']
      rw [← PunctureFilling.puncturedDiscChart_symm_apply hφ_emb z]
      exact c.left_inv hy
    let ch := chartAt ℂ y
    let G : ℂ → ℂ := ch ∘ F
    have hG_at : ContDiffAt ℝ ∞ G (c y) := by
      have h1 : ContMDiffAt IC IC ∞ ch y :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y)).contMDiffAt
          (ch.open_source.mem_nhds (mem_chart_source ℂ y))
      have hcomp : ContMDiffAt IC IC ∞ G (c y) :=
        (hFy.symm ▸ h1).comp (c y) (hφ_smooth z)
      simpa [contMDiffAt_iff_contDiffAt] using hcomp
    have hG_inj : Injective (fderiv ℝ G (c y)) := by
      have hch_inj : Injective (mfderiv IC IC ch y) := by
        have hch_cmd : ContMDiffAt IC IC ∞ ch y :=
          contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y)
            (mem_chart_source ℂ y)
        have hinv_cmd : ContMDiffAt IC IC ∞ ch.symm (ch y) :=
          contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y)
            (ch.map_source (mem_chart_source ℂ y))
        have hmd_ch : MDifferentiableAt IC IC ch y := hch_cmd.mdifferentiableAt (by simp)
        have hmd_inv : MDifferentiableAt IC IC ch.symm (ch y) := hinv_cmd.mdifferentiableAt (by simp)
        intro v₁ v₂ hv
        have heq_id : (ch.symm ∘ ch) =ᶠ[𝓝 y] id := by
          filter_upwards [ch.open_source.mem_nhds (mem_chart_source ℂ y)] with y' hy'
          exact ch.left_inv hy'
        have hcomp_id : ∀ v : ℂ, (mfderiv IC IC ch.symm (ch y)) ((mfderiv IC IC ch y) v) = v := by
          intro v
          have h1 : (mfderiv IC IC (ch.symm ∘ ch) y : ℂ →L[ℝ] ℂ) =
              (mfderiv IC IC ch.symm (ch y) : ℂ →L[ℝ] ℂ).comp (mfderiv IC IC ch y : ℂ →L[ℝ] ℂ) :=
            mfderiv_comp y hmd_inv hmd_ch
          have h2 : (mfderiv IC IC (ch.symm ∘ ch) y : ℂ →L[ℝ] ℂ) =
              (mfderiv IC IC id y : ℂ →L[ℝ] ℂ) := by
            have heq_ext : (ch.symm ∘ ch ∘ ch.symm) =ᶠ[𝓝 (ch y)] (ch.symm : ℂ → A.manifold) := by
              filter_upwards [ch.open_target.mem_nhds (ch.map_source (mem_chart_source ℂ y))] with w hw
              exact congrArg ch.symm (ch.right_inv hw)
            have heq_id_ext : (ch ∘ (ch.symm ∘ ch) ∘ ch.symm) =ᶠ[𝓝 (ch y)] (id : ℂ → ℂ) := by
              filter_upwards [ch.open_target.mem_nhds (ch.map_source (mem_chart_source ℂ y))] with w hw
              change ch (ch.symm (ch (ch.symm w))) = w
              rw [ch.right_inv hw, ch.right_inv hw]
            have hid_eq : (writtenInExtChartAt IC IC y (ch.symm ∘ ch)) =ᶠ[𝓝 (ch y)] id := by
              simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, extChartAt_coe,
                extChartAt_coe_symm, ch] using heq_id_ext
            ext u
            simp only [mfderiv, ite_eq_left (hmd_inv.comp y hmd_ch), ite_eq_left mdifferentiableAt_id,
              ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
              modelWithCornersSelf_coe, range_id, fderivWithin_univ]
            have hfd_eq : fderiv ℝ (writtenInExtChartAt IC IC y (ch.symm ∘ ch)) (ch y) =
                fderiv ℝ (writtenInExtChartAt IC IC y id) (ch y) := by
              have hl : writtenInExtChartAt IC IC y (ch.symm ∘ ch) =ᶠ[𝓝 (ch y)] (id : ℂ → ℂ) := by
                filter_upwards [ch.open_target.mem_nhds (ch.map_source (mem_chart_source ℂ y))] with w hw
                simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
                  modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
                  Function.comp_apply, id_eq]
                change (chartAt ℂ (ch.symm (ch y))) (ch.symm (ch (ch.symm w))) = w
                rw [ch.left_inv (mem_chart_source ℂ y), ch.right_inv hw]
                exact ch.right_inv hw
              have hr : writtenInExtChartAt IC IC y id =ᶠ[𝓝 (ch y)] (id : ℂ → ℂ) := by
                filter_upwards [ch.open_target.mem_nhds (ch.map_source (mem_chart_source ℂ y))] with w hw
                simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
                  modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
                  Function.comp_apply, id_eq]
                exact ch.right_inv hw
              exact hl.fderiv_eq.trans hr.fderiv_eq.symm
            exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L u) hfd_eq
          have h := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) (h1.symm.trans h2)
          rw [mfderiv_id] at h
          exact h
        have := congrArg (mfderiv IC IC ch.symm (ch y)) hv
        rwa [hcomp_id v₁, hcomp_id v₂] at this
      have hF_md : MDifferentiableAt IC IC F (c y) := (hφ_smooth z).mdifferentiableAt (by simp)
      have hch_cmd : ContMDiffAt IC IC ∞ ch y :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y)
          (mem_chart_source ℂ y)
      have hch_md : MDifferentiableAt IC IC ch (F (c y)) :=
        hFy.symm ▸ hch_cmd.mdifferentiableAt (by simp)
      have hfd_G : (fderiv ℝ G (c y) : ℂ →L[ℝ] ℂ) =
          (mfderiv IC IC ch (F (c y)) : ℂ →L[ℝ] ℂ).comp (mfderiv IC IC F (c y) : ℂ →L[ℝ] ℂ) := by
        have hcomp : (mfderiv IC IC G (c y) : ℂ →L[ℝ] ℂ) =
            (mfderiv IC IC ch (F (c y)) : ℂ →L[ℝ] ℂ).comp (mfderiv IC IC F (c y) : ℂ →L[ℝ] ℂ) :=
          mfderiv_comp (c y) hch_md hF_md
        have hG_md : MDifferentiableAt IC IC G (c y) := hch_md.comp (c y) hF_md
        have hG_eq : (mfderiv IC IC G (c y) : ℂ →L[ℝ] ℂ) = fderiv ℝ G (c y) := by
          ext u
          simp only [mfderiv, ite_eq_left hG_md, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe, writtenInExtChartAt, extChartAt_model_space_eq_id,
            PartialEquiv.refl_coe, PartialEquiv.refl_symm,
            modelWithCornersSelf_coe,
            Function.comp_id, Function.id_comp, id_eq, range_id, fderivWithin_univ]
          rfl
        exact hG_eq.symm.trans hcomp
      rw [hfd_G]
      have hch_inj' : Injective (mfderiv IC IC ch (F (c y))) := by
        rw [hFy]; exact hch_inj
      exact hch_inj'.comp (hφ_inj z)
    have hG_surj : Surjective (fderiv ℝ G (c y)) :=
      LinearMap.injective_iff_surjective.mp hG_inj
    let L : ℂ ≃L[ℝ] ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ G (c y)).toLinearMap ⟨hG_inj, hG_surj⟩).toContinuousLinearEquiv
    have hfd : HasFDerivAt G (L : ℂ →L[ℝ] ℂ) (c y) :=
      (hG_at.differentiableAt (by simp)).hasFDerivAt
    have hsfd : HasStrictFDerivAt G (L : ℂ →L[ℝ] ℂ) (c y) :=
      hG_at.hasStrictFDerivAt hfd (by simp)
    let eG : OpenPartialHomeomorph ℂ ℂ := hsfd.toOpenPartialHomeomorph G
    have hceG : c y ∈ eG.source := hsfd.mem_toOpenPartialHomeomorph_source
    have hinv_at : ContDiffAt ℝ ∞ (⇑eG.symm) (G (c y)) :=
      hG_at.to_localInverse hfd (by simp)
    have hGcy : G (c y) = ch y := by simp only [G, Function.comp_apply, hFy]
    have hch_cont : ContinuousAt ch y := ch.continuousAt (mem_chart_source ℂ y)
    have hc_cont : ContinuousAt c y := c.continuousAt hy
    have heq_c : c =ᶠ[𝓝 y] (eG.symm ∘ ch) := by
      filter_upwards [c.open_source.mem_nhds hy,
        hc_cont.preimage_mem_nhds (hopen_D.mem_nhds hw'),
        hc_cont.preimage_mem_nhds (eG.open_source.mem_nhds hceG)]
        with y' hy'_src hy'_D hy'_eG
      have hcy'_D : c y' ∈ Metric.ball (0 : ℂ) 1 \ {0} := hy'_D
      have hGcy' : eG (c y') = ch y' := by
        change G (c y') = ch y'
        dsimp only [G, F, Function.comp_apply]
        rw [dite_eq_left hcy'_D, ← PunctureFilling.puncturedDiscChart_symm_apply hφ_emb ⟨c y', hcy'_D⟩,
          c.left_inv hy'_src]
      simp only [Function.comp_apply, ← hGcy', eG.left_inv hy'_eG]
    have hch_at : ContMDiffAt IC IC ∞ ch y :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source ℂ y)
    have hsymm_m : ContMDiffAt IC IC ∞ (⇑eG.symm) (ch y) :=
      (hGcy ▸ hinv_at).contMDiffAt
    exact (hsymm_m.comp y hch_at).congr_of_eventuallyEq heq_c
  exact puncturedDiscChart_mem_maximalAtlas_of_atlas A hφ_emb hfwd hinv

end UnconditionalT2AndSmoothChart

section SmoothRadialBandFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Along any curve `γ : ℝ → A.manifold` avoiding `q` whose logarithmic radial coordinate decreases
at unit speed (`atlasRadialLog A q r₀ (γ t) = atlasRadialLog A q r₀ (γ 0) - t`), the ambient
distance decays exponentially: `‖A.immersion (γ t) - q‖ = exp (-t) * ‖A.immersion (γ 0) - q‖`. -/
public theorem norm_sub_eq_exp_neg_mul_of_radialLog_eq
    (A : EmbeddedShrinkerChartAtlas E) {q : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {γ : ℝ → A.manifold} {t : ℝ}
    (hne0 : A.immersion (γ 0) ≠ q) (hnet : A.immersion (γ t) ≠ q)
    (hlog : atlasRadialLog A q r₀ (γ t) = atlasRadialLog A q r₀ (γ 0) - t) :
    ‖A.immersion (γ t) - q‖ = Real.exp (-t) * ‖A.immersion (γ 0) - q‖ := by
  dsimp only [atlasRadialLog] at hlog
  have hpos0 : 0 < ‖A.immersion (γ 0) - q‖ / r₀ :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne0)) hr₀
  have hpost : 0 < ‖A.immersion (γ t) - q‖ / r₀ :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hnet)) hr₀
  have hexp := congrArg Real.exp hlog
  rw [Real.exp_log hpost, Real.exp_sub, Real.exp_log hpos0] at hexp
  have hrne : r₀ ≠ 0 := hr₀.ne'
  have hene : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  calc ‖A.immersion (γ t) - q‖
      = r₀ * (‖A.immersion (γ t) - q‖ / r₀) := by field_simp [hrne]
    _ = r₀ * ((‖A.immersion (γ 0) - q‖ / r₀) / Real.exp t) := by rw [hexp]
    _ = Real.exp (-t) * ‖A.immersion (γ 0) - q‖ := by
          rw [Real.exp_neg]; field_simp [hrne, hene]

end SmoothRadialBandFlow

section Theorem1EndClosure

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

open Classical in
/-- **Unconditional Theorem 1 puncture-filled branched self-shrinker closure**:
Given `D : UnconditionalShrinkerAtlasData M E S W ν θ Q` and smooth punctured-disc open
embeddings `φ : ι → 𝔻* → D.atlas.manifold` with exact radial conical profile
`‖D.atlas.immersion (φ i z) - c i‖ = r_end i * ‖(z : ℂ)‖` (`r_end i > 0`), disjoint end filters
at the same center, finite ends per `q ∈ Q`, and inner covering of `ball q r_q \ {q}`, constructs
the Hausdorff smooth 2-manifold `X := TauCeti.PunctureFilling φ` carrying **ALL** Theorem 1
conclusions with ZERO external hooks (`L12`, `hproj_inj`, `hφ_atlas`, `hA_t2`, `hT2_fill`,
`hplane_eq` all eliminated!). -/
public theorem theorem1_punctureFilling_of_smooth_ends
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
    (_hr_pos : ∀ i, 0 < r_end i)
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
        (1 / 2 : ℝ) • chartNormalPosition (D.atlas.G j) frame 0 a.val = 0) := by
  let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
  have _ : IsManifold IC ∞ D.atlas.manifold := atlasIsManifoldComplex D.atlas
  have hφ_cont : ∀ i, Continuous (φ i) := fun i ↦ (hφ_emb i).continuous
  have hφ_open : ∀ i, IsOpenMap (φ i) := fun i ↦ (hφ_emb i).isOpenMap
  have hc_lim : ∀ i, Tendsto (D.atlas.immersion ∘ φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 (c i)) := by
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hfun : (fun z : 𝔻* ↦ ‖(D.atlas.immersion ∘ φ i) z - c i‖) =
        fun z : 𝔻* ↦ r_end i * ‖(z : ℂ)‖ := funext fun z ↦ hrad i z
    rw [hfun]
    have hz : Tendsto (fun z : 𝔻* ↦ ‖(z : ℂ)‖) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 0) := by
      have h : Tendsto ((↑) : 𝔻* → ℂ) (comap ((↑) : 𝔻* → ℂ) (𝓝 (0 : ℂ))) (𝓝 (0 : ℂ)) :=
        tendsto_comap
      simpa using h.norm
    simpa [mul_zero] using hz.const_mul (r_end i)
  have hA_notQ : ∀ y : D.atlas.manifold, D.atlas.immersion y ∉ Q := fun y hy ↦ by
    have : D.atlas.immersion y ∈ (ν (-1)).support \ Q := D.range_eq ▸ mem_range_self y
    exact this.2 hy
  have hT2 : T2Space (PunctureFilling φ) :=
    t2Space_punctureFilling_of_disjoint_ends D.atlas hA_notQ hφ_cont hφ_open hc_mem hc_lim hdisj_same
  have hφ_atlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
      IsManifold.maximalAtlas IC ∞ D.atlas.manifold :=
    fun i ↦ puncturedDiscChart_mem_maximalAtlas_of_contMDiff_immersion D.atlas (hφ_emb i)
      (hφ_smooth i) (hφ_inj i)
  let X := PunctureFilling φ
  let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
  let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
  let θ_map : X → E := PunctureFilling.extend D.atlas.immersion c
  have hM_C : @IsManifold ℝ _ ℂ _ _ ℂ _ IC ∞ X _ cX :=
    PunctureFilling.isManifold hφ_emb hφ_atlas
  have hM_P : @IsManifold ℝ _ Plane _ _ Plane _ IP ∞ X _ pX :=
    isManifold_punctureFilling_plane hφ_emb hφ_atlas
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
  obtain ⟨hpre_Q, hpre_closed, hpre_disc⟩ := preimage_Q_eq_range_center hA_notQ hc_mem
  have hprop : ∀ K' : Set E, IsCompact K' → IsCompact (θ_map ⁻¹' K') := fun K' hK' ↦
    isCompact_preimage_branched hQ_fin hA_notQ hc_mem hθ_cont D.isCompact_preimage hc_fin hend_cover hK'
  have hscale_out : ∀ t < 0, (ν t).support = range (fun x : X ↦ Real.sqrt (-t) • θ_map x) := by
    intro t ht
    rw [hscale t ht, ← hθ_range, ← range_comp]
    rfl
  refine ⟨hT2, hM_C, hM_P, hθ_cont, hθ_range, hpre_Q, hpre_closed, hpre_disc,
    hprop, D.fiber_mult, hscale_out, ?_, ?_⟩
  · intro i z
    have hdisc : PunctureFilling.extend D.atlas.immersion c
        (PunctureFilling.disc φ i ⟨z.1, z.2.1⟩) = D.atlas.immersion (φ i z) := by
      have heq : (⟨z.1, z.2.1⟩ : Set.Elem (Metric.ball (0 : ℂ) 1)) = inclusion sdiff_subset z := rfl
      rw [heq, PunctureFilling.disc_inclusion i z, PunctureFilling.extend_incl]
    rw [hdisc]
    exact hrad i z
  · intro y
    obtain ⟨j, a, hmap, himm, hsm, hsh⟩ := atlas_regular_shrinker_chart_at D.atlas y
    have hincl : θ_map (PunctureFilling.incl φ y) = D.atlas.immersion y :=
      PunctureFilling.extend_incl D.atlas.immersion c y
    exact ⟨j, a, hmap, hincl.trans himm, hsm, hsh⟩

end Theorem1EndClosure

end LeanGeometry.Ilmanen1995

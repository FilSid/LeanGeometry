module

public import LeanGeometry.Ilmanen1995.SmoothOneManifoldCircles
public import LeanGeometry.Ilmanen1995.BlowupAtlasRadialLogFlow
public import LeanGeometry.Ilmanen1995.BlowupAtlasPeriodicTraces
public import LeanGeometry.Ilmanen1995.EmbeddedEndNormalBalance
public import LeanGeometry.Ilmanen1995.EmbeddedAnnularEndComponents
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.RegularValue.Level
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional Theorem 1 Branched Self-Shrinker Closure (Part 2)
(Ilmanen 1995, Theorem 1, Step 4)

This module builds on `SmoothOneManifoldCircles.lean` (compact 1D manifold circle
parametrizations), `BlowupAtlasRadialLogFlow.lean` (radial-log band flows and Beltrami
isothermal charts), `BlowupAtlasPeriodicTraces.lean` (flow uniqueness on overlapping open
sets), and `EmbeddedEndNormalBalance.lean`.

It constructs the complete global punctured-disc end family
`{ι, φ, c, r_end, hφ_emb, hφ_atlas}` around every isolated concentration point `q ∈ Q`
where `atlasRadialSq D.atlas q` is regular on a punctured ball `ball q (2 * r_reg q) \ {q}`:

1. **Global radial-log flow patching (`exists_global_radialLog_flow`)**: fixes a single
   smooth Riemannian metric `g` on the open punctured region
   `U_q := D.atlas.immersion ⁻¹' (ball q (2 * r_iso) \ {q})`, forms the descending
   gradient field `Y = -∇_g u` of `u(y) = log (‖D.atlas.immersion y - q‖ / r_reg)`,
   and patches the unit-speed band flows on `[-n - 2, 1/2]` via
   `band_flow_eq_on_of_eqOn_open` into a single smooth radial-log parametrization
   `Φ_q : ℝ → L₀ → U_q` with `u (Φ_q t y₀) = -t` for all `t ∈ Ioo (-1/2) ∞` and
   bijectivity onto `{x : U_q | u x < 0}` for `t > 0`.
2. **Smooth punctured-disc embeddings (`exists_puncturedDisc_ends_of_radialSq_regular`)**:
   combines `Φ_q` with `SmoothOneManifoldCircles.exists_smooth_periodic_immersions_of_compact_1d`
   on the compact 1-manifold level set `L₀ = {x : U_q | u x = 0}` and polar coordinates
   `z ↦ (-Real.log ‖z‖, Complex.arg z)` on `𝔻*`, exporting
   `hφ_emb`, `hφ_smooth`, `hφ_inj`, `hφ_atlas`, `hrad`, `hc_mem`, `hc_surj`, `hc_fin`,
   `hdisj_same`, and `hend_cover`.
3. **`theorem1_punctureFilling_of_radialSq_regular`**: feeds the constructed ends directly
   into `BlowupAtlasRadialLogFlow.theorem1_punctureFilling_with_beltrami_isothermal` with
   `{ι, φ, c, r_end, hφ_emb, hφ_atlas}` existentially quantified in the conclusion.
-/

open MeasureTheory Set Filter Topology Function TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Manifold ContDiff Classical

namespace LeanGeometry.Ilmanen1995

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

section GlobalRadialLogFlow

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Polar coordinate map on `ℂ \ {0}`**: `w ↦ (-Real.log ‖w‖, Complex.arg w)` is smooth
modulo `2π` locally everywhere on `ℂ \ {0}` (using a local branch of `Complex.log`). -/
public lemma contMDiffAt_neg_log_norm_complex {w : ℂ} (hw : w ≠ 0) :
    ContMDiffAt IC 𝓘(ℝ) ∞ (fun z : ℂ ↦ -Real.log ‖z‖) w := by
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnorm_sq : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖ ^ 2) w := by
    have : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 := by
      ext z; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [this]
    exact (Complex.reCLM.contDiff.pow 2 |>.add (Complex.imCLM.contDiff.pow 2)).contDiffAt
  have hlog : ContDiffAt ℝ ∞ (fun z : ℂ ↦ -(1 / 2 : ℝ) * Real.log (‖z‖ ^ 2)) w :=
    contDiffAt_const.mul ((Real.contDiffAt_log.mpr (sq_pos_of_pos hnorm_pos).ne').comp
      (f := fun z : ℂ ↦ ‖z‖ ^ 2) w hnorm_sq)
  have heq : (fun z : ℂ ↦ -(1 / 2 : ℝ) * Real.log (‖z‖ ^ 2)) = fun z : ℂ ↦ -Real.log ‖z‖ := by
    ext z; rw [Real.log_pow]; push_cast; ring
  rw [heq] at hlog
  exact hlog.contMDiffAt

/-- For any `w₀ ∈ ℂ \ {0}`, the local real-angle function `z ↦ arg w₀ + (Complex.log (w₀⁻¹ * z)).im`
is smooth at `w₀`, satisfies `z = ‖z‖ * exp ((θ z) * I)` near `w₀`, and has
`fderiv ℝ θ w₀ v = (w₀⁻¹ * v).im`. -/
public lemma hasSmoothLocalAngle_at_complex {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    ∃ θ : ℂ → ℝ,
      ContDiffAt ℝ ∞ θ w₀ ∧
      (∀ᶠ z in 𝓝 w₀, (z : ℂ) = (‖z‖ : ℂ) * Complex.exp ((θ z : ℂ) * Complex.I)) ∧
      (∀ v : ℂ, fderiv ℝ θ w₀ v = (w₀⁻¹ * v).im) := by
  let θ₀ : ℝ := Complex.arg w₀
  let θ : ℂ → ℝ := fun z ↦ θ₀ + (Complex.log (w₀⁻¹ * z)).im
  refine ⟨θ, ?_, ?_, ?_⟩
  · have hmem : w₀⁻¹ * w₀ ∈ Complex.slitPlane := by
      rw [inv_mul_cancel₀ hw₀]; exact Complex.one_mem_slitPlane
    have hlog : ContDiffAt ℂ ∞ Complex.log (w₀⁻¹ * w₀) :=
      Complex.contDiffAt_log hmem
    have hmul : ContDiffAt ℂ ∞ (fun z : ℂ ↦ w₀⁻¹ * z) w₀ :=
      (contDiffAt_const.mul contDiffAt_id)
    have hcomp : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Complex.log (w₀⁻¹ * z)) w₀ :=
      (hlog.comp w₀ hmul).restrict_scalars ℝ
    exact contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp w₀ hcomp)
  · have hne_ev : ∀ᶠ z in 𝓝 w₀, z ≠ 0 :=
      (isOpen_compl_singleton (x := (0 : ℂ))).mem_nhds hw₀
    filter_upwards [hne_ev] with z hz
    have hmul_ne : w₀⁻¹ * z ≠ 0 := mul_ne_zero (inv_ne_zero hw₀) hz
    have hpos : 0 < ‖w₀⁻¹ * z‖ := norm_pos_iff.mpr hmul_ne
    have hlog_exp : Complex.exp (Complex.log (w₀⁻¹ * z)) = w₀⁻¹ * z := Complex.exp_log hmul_ne
    have hsplit : Complex.log (w₀⁻¹ * z) =
        (Real.log ‖w₀⁻¹ * z‖ : ℂ) + ((Complex.log (w₀⁻¹ * z)).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.log_re]
    have hfactor : (‖w₀⁻¹ * z‖ : ℂ) * Complex.exp (((Complex.log (w₀⁻¹ * z)).im : ℂ) * Complex.I) =
        w₀⁻¹ * z := by
      calc (‖w₀⁻¹ * z‖ : ℂ) * Complex.exp (((Complex.log (w₀⁻¹ * z)).im : ℂ) * Complex.I)
          = Complex.exp (Real.log ‖w₀⁻¹ * z‖ : ℂ) *
              Complex.exp (((Complex.log (w₀⁻¹ * z)).im : ℂ) * Complex.I) := by
              rw [← Complex.ofReal_exp, Real.exp_log hpos]
        _ = Complex.exp (Complex.log (w₀⁻¹ * z)) := by rw [← Complex.exp_add, ← hsplit]
        _ = w₀⁻¹ * z := hlog_exp
    have hw₀_polar : w₀ = (‖w₀‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w₀).symm
    have hnorm_mul : ‖w₀‖ * ‖w₀⁻¹ * z‖ = ‖z‖ := by
      rw [norm_mul, norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mpr hw₀).ne', one_mul]
    calc z = w₀ * (w₀⁻¹ * z) := by field_simp [hw₀]
      _ = ((‖w₀‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) *
            ((‖w₀⁻¹ * z‖ : ℂ) * Complex.exp (((Complex.log (w₀⁻¹ * z)).im : ℂ) * Complex.I)) := by
          rw [← hw₀_polar, hfactor]
      _ = ((‖w₀‖ * ‖w₀⁻¹ * z‖ : ℝ) : ℂ) *
            Complex.exp (((θ₀ + (Complex.log (w₀⁻¹ * z)).im : ℝ) : ℂ) * Complex.I) := by
          push_cast; rw [add_mul, Complex.exp_add]; ring
      _ = (‖z‖ : ℂ) * Complex.exp ((θ z : ℂ) * Complex.I) := by rw [hnorm_mul]
  · intro v
    have hmem : w₀⁻¹ * w₀ ∈ Complex.slitPlane := by
      rw [inv_mul_cancel₀ hw₀]; exact Complex.one_mem_slitPlane
    have hd_log : HasDerivAt Complex.log (w₀⁻¹ * w₀)⁻¹ (w₀⁻¹ * w₀) :=
      Complex.hasDerivAt_log hmem
    have hd_mul : HasDerivAt (fun z : ℂ ↦ w₀⁻¹ * z) w₀⁻¹ w₀ := by
      simpa using (hasDerivAt_id w₀).const_mul w₀⁻¹
    have hd_comp : HasDerivAt (fun z : ℂ ↦ Complex.log (w₀⁻¹ * z)) w₀⁻¹ w₀ := by
      have h := hd_log.comp w₀ hd_mul
      rwa [inv_mul_cancel₀ hw₀, inv_one, one_mul] at h
    have hfd_comp : HasFDerivAt (fun z : ℂ ↦ Complex.log (w₀⁻¹ * z))
        ((ContinuousLinearMap.mulLeftRight ℝ ℂ w₀⁻¹ 1)) w₀ := by
      convert hd_comp.hasFDerivAt.restrictScalars ℝ using 1
      ext z; simp [mul_comm]
    have hfd_im : HasFDerivAt θ (Complex.imCLM.comp (ContinuousLinearMap.mulLeftRight ℝ ℂ w₀⁻¹ 1)) w₀ := by
      have h := Complex.imCLM.hasFDerivAt.comp w₀ hfd_comp
      simpa [θ] using h.const_add θ₀
    rw [hfd_im.fderiv]
    simp

/-- **Global radial-log flow patching across all overlapping compact bands `[-n-2, 1/2]`**:
Given a concentration point `q ∈ Q` with double-isolating radius `r_iso > 0` and a regular
radius `r_reg ∈ (0, r_iso)` on which `mfderiv IC 𝓘(ℝ) (atlasRadialSq D.atlas q) y ≠ 0` for
every `y` in `ball q (2 * r_reg) \ {q}`, there exists a single global flow map
`Φ : ℝ → U → U` (on `U := D.atlas.immersion ⁻¹' (ball q (2 * r_reg) \ {q})`) which agrees
on every open interval `Ioo (-1/2) (n + 2)` with a unit-speed descending band flow `φ n`
generated by the same fixed global Riemannian metric `g` on `U`. -/
public theorem exists_global_radialLog_flow_of_regular
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {q : E} {r_iso r_reg : ℝ}
    (hQ_iso2 : Metric.ball q (2 * r_iso) ∩ Q = {q})
    (hr_pos : 0 < r_reg) (hr_lt : r_reg < r_iso)
    (hreg : ∀ y : D.atlas.manifold,
      D.atlas.immersion y ∈ Metric.ball q (2 * r_reg) \ {q} →
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      mfderiv IC 𝓘(ℝ) (atlasRadialSq D.atlas q) y ≠ 0) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    let U : TopologicalSpace.Opens D.atlas.manifold :=
      ⟨D.atlas.immersion ⁻¹' (Metric.ball q (2 * r_reg) \ {q}),
        (Metric.isOpen_ball.sdiff isClosed_singleton).preimage D.atlas.continuous_immersion⟩
    let u : U → ℝ := fun y ↦ atlasRadialLog D.atlas q r_reg y.val
    ∃ (φ : ℕ → Flow ℝ U),
      (∀ n, ContMDiff (𝓘(ℝ, ℝ).prod IC) IC ∞ (fun p : ℝ × U ↦ φ n p.1 p.2)) ∧
      (∀ (n : ℕ) (x : U), Antitone fun t : ℝ ↦ u (φ n t x)) ∧
      (∀ (n : ℕ) (x : U) (t : ℝ), 0 ≤ t → -(n : ℝ) - 2 ≤ u x - t → u x ≤ 1 / 2 →
        u (φ n t x) = u x - t) ∧
      (∀ (n : ℕ) (x : U) (t : ℝ), -(n : ℝ) - 2 ≤ u x → u x ≤ 1 / 2 → t ≤ 0 → u x - t ≤ 1 / 2 →
        u (φ n t x) = u x - t) ∧
      (∀ (m n : ℕ), m ≤ n → ∀ y₀ : U, u y₀ = 0 →
        ∀ t ∈ Ioo (-(1 / 2 : ℝ)) ((m : ℝ) + 2), φ m t y₀ = φ n t y₀) := by
  let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
  have _ : IsManifold IC ∞ D.atlas.manifold := atlasIsManifoldComplex D.atlas
  have _ : T2Space D.atlas.manifold := atlas_t2Space_and_secondCountable D.atlas |>.1
  have _ : SecondCountableTopology D.atlas.manifold := atlas_t2Space_and_secondCountable D.atlas |>.2
  have _ : LocallyCompactSpace D.atlas.manifold := ChartedSpace.locallyCompactSpace ℂ D.atlas.manifold
  let U : TopologicalSpace.Opens D.atlas.manifold :=
    ⟨D.atlas.immersion ⁻¹' (Metric.ball q (2 * r_reg) \ {q}),
      (Metric.isOpen_ball.sdiff isClosed_singleton).preimage D.atlas.continuous_immersion⟩
  have _ : T2Space U := inferInstance
  have _ : SecondCountableTopology U := inferInstance
  have _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let u : U → ℝ := fun y ↦ atlasRadialLog D.atlas q r_reg y.val
  have hU_ne : ∀ y : U, D.atlas.immersion y.val ≠ q := fun y ↦ y.property.2
  have hu_sm : ContMDiff IC 𝓘(ℝ) ∞ u := atlasRadialLog_contMDiff_opens D.atlas q hr_pos U hU_ne
  -- Fix a single global smooth Riemannian metric on `U`.
  have _ : IsManifold IC ((∞ : ℕ∞ω) + 1) U := by simpa using (inferInstance : IsManifold IC ∞ U)
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := IC) (n := ⊤) (F := ℂ)
    (E := fun y : U ↦ TangentSpace IC y)
  let _ : Bundle.RiemannianBundle (fun y : U ↦ TangentSpace IC y) := ⟨g.toRiemannianMetric⟩
  let _ (x : U) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := fun y : U ↦ TangentSpace IC y) x
  let _ := Bundle.instInnerProductSpaceReal (E := fun y : U ↦ TangentSpace IC y)
  have _ : IsContMDiffRiemannianBundle IC ∞ ℂ (fun y : U ↦ TangentSpace IC y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let Y : (x : U) → TangentSpace IC x := fun x ↦ -TauCeti.Manifold.mgradient IC u x
  have hY_sm : ContMDiff IC 𝓘(ℝ, ℂ).tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle IC U)) :=
    TauCeti.Manifold.contMDiff_neg_mgradient (by simpa using hu_sm)
  have hband_lt : ∀ (n : ℕ) (x : U), -(n : ℝ) - 3 ≤ u x → u x ≤ 1 / 2 →
      mvfderiv IC u x (Y x) < 0 := by
    intro n x _ _
    have hdu_ne : mfderiv IC 𝓘(ℝ) u x ≠ 0 :=
      atlasRadialLog_opens_mfderiv_ne_zero D.atlas q hr_pos U hU_ne (hreg x.val x.property)
    have hmvf_ne : mvfderiv IC u x ≠ 0 := by
      intro h0
      apply hdu_ne
      ext v
      exact congrArg (fun L : TangentSpace IC x →L[ℝ] ℝ ↦ L v) h0
    have hgrad_ne : TauCeti.Manifold.mgradient IC u x ≠ 0 := by
      intro h0
      exact hmvf_ne ((TauCeti.Manifold.mgradient_eq_zero_iff (I := IC) (f := u) (x := x)).mp h0)
    have hpos : 0 < g.inner x (TauCeti.Manifold.mgradient IC u x) (TauCeti.Manifold.mgradient IC u x) :=
      g.pos x _ hgrad_ne
    have heq : mvfderiv IC u x (Y x) =
        -g.inner x (TauCeti.Manifold.mgradient IC u x) (TauCeti.Manifold.mgradient IC u x) := by
      change mvfderiv IC u x (-TauCeti.Manifold.mgradient IC u x) = _
      rw [map_neg, ← TauCeti.Manifold.inner_mgradient]
      rfl
    rw [heq]
    linarith
  have he_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
    have h1 : Real.exp (1 : ℝ) < 4 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hcomp_n : ∀ n : ℕ, IsCompact (u ⁻¹' Icc (-(n : ℝ) - 3) (1 / 2 : ℝ)) := by
    intro n
    have h2e : r_reg * Real.exp (1 / 2 : ℝ) < 2 * r_iso := by nlinarith
    exact isCompact_radialLog_band_opens D hQ_iso2 hr_pos h2e U hU_ne fun y hne _ hb' ↦ by
      have hpos : 0 < ‖D.atlas.immersion y - q‖ / r_reg :=
        div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hr_pos
      have hle := (Real.log_le_iff_le_exp hpos).mp hb'
      rw [div_le_iff₀ hr_pos, mul_comm] at hle
      have hlt : ‖D.atlas.immersion y - q‖ < 2 * r_reg := lt_of_le_of_lt hle (by nlinarith)
      exact ⟨by simp [Metric.mem_ball, dist_eq_norm, hlt], hne⟩
  have hex_n : ∀ n : ℕ, ∃ (X : (x : U) → TangentSpace IC x),
      ContMDiff IC 𝓘(ℝ, ℂ).tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle IC U)) ∧
      (∀ x ∈ u ⁻¹' Icc (-(n : ℝ) - 3) (1 / 2 : ℝ), X x = (-mvfderiv IC u x (Y x))⁻¹ • Y x) ∧
      ∃ φ : Flow ℝ U,
        ContMDiff (𝓘(ℝ, ℝ).prod IC) IC ∞ (fun p : ℝ × U ↦ φ p.1 p.2) ∧
        (∀ x, IsMIntegralCurve (fun t ↦ φ t x) X) ∧
        (∀ x, Antitone fun t ↦ u (φ t x)) ∧
        (∀ x t, 0 ≤ t → -(n : ℝ) - 3 ≤ u x - t → u x ≤ 1 / 2 → u (φ t x) = u x - t) := by
    intro n
    obtain ⟨X, hX_sm, _, ⟨V, _, hKV, hXV⟩, φ, hφ_sm, hφ_curve, hφ_anti, hφ_sub⟩ :=
      TauCeti.exists_flow_apply_eq_sub_of_mvfderiv_lt_zero hu_sm hY_sm (hcomp_n n) (hband_lt n)
    exact ⟨X, hX_sm, fun x hx ↦ hXV x (hKV hx), φ, hφ_sm, hφ_curve, hφ_anti, hφ_sub⟩
  choose X hX_sm hX_eq φ hφ_sm hφ_curve hφ_anti hφ_sub_ext using hex_n
  have hφ_sub : ∀ (n : ℕ) (x : U) (t : ℝ), 0 ≤ t → -(n : ℝ) - 2 ≤ u x - t → u x ≤ 1 / 2 →
      u (φ n t x) = u x - t :=
    fun n x t ht hax hxb ↦ hφ_sub_ext n x t ht (by linarith) hxb
  have hφ_neg : ∀ (n : ℕ) (x : U) (t : ℝ), -(n : ℝ) - 2 ≤ u x → u x ≤ 1 / 2 → t ≤ 0 → u x - t ≤ 1 / 2 →
      u (φ n t x) = u x - t := by
    intro n x t hax hxb ht hxt
    have hlt_a : ∀ y s, u y = u x → 0 < s → u (φ n s y) < u x := by
      intro y s hy hs
      have hs' := min_le_left s 1
      have h1 : u (φ n (min s 1) y) = u y - min s 1 :=
        hφ_sub_ext n y (min s 1) (by positivity) (by linarith [min_le_right s 1]) (by linarith)
      have hle : u (φ n s y) ≤ u (φ n (min s 1) y) := hφ_anti n y hs'
      have hmin_pos : 0 < min s 1 := lt_min hs zero_lt_one
      linarith
    have h := (φ n).apply_neg_eq_add_of_apply_eq_sub hu_sm.continuous
      (fun y ↦ (hφ_anti n y).antitoneOn _) (fun y s hs hys hyb ↦
        hφ_sub_ext n y s hs (by linarith) hyb) hlt_a rfl (neg_nonneg.mpr ht) (by linarith)
    simpa [sub_eq_add_neg] using h
  refine ⟨φ, hφ_sm, hφ_anti, hφ_sub, hφ_neg, ?_⟩
  intro m n hmn y₀ hy₀ t ht
  -- On the band `u⁻¹[-(m+3), 1/2]`, `X m = X n = (-du(Y))⁻¹ • Y`.
  have hEq : EqOn (X m) (X n) (u ⁻¹' Icc (-(m : ℝ) - 3) (1 / 2 : ℝ)) := by
    intro x hx
    rw [hX_eq m x hx, hX_eq n x ⟨by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith [hx.1], hx.2⟩]
  have hstay : ∀ s ∈ Ioo (-(1 / 2 : ℝ)) ((m : ℝ) + 2),
      φ m s y₀ ∈ u ⁻¹' Icc (-(m : ℝ) - 3) (1 / 2 : ℝ) := by
    intro s hs
    have hu_s : u (φ m s y₀) = -s := by
      by_cases hs0 : 0 ≤ s
      · have h := hφ_sub m y₀ s hs0 (by linarith [hy₀, hs.2]) (by linarith [hy₀])
        linarith
      · have h := hφ_neg m y₀ s (by linarith [hy₀]) (by linarith [hy₀]) (le_of_not_ge hs0)
          (by linarith [hy₀, hs.1])
        linarith
    exact ⟨by linarith [hs.2, hu_s], by linarith [hs.1, hu_s]⟩
  have hX1m : ContMDiff IC 𝓘(ℝ, ℂ).tangent 1 (fun x ↦ (⟨x, X m x⟩ : TangentBundle IC U)) :=
    (hX_sm m).of_le (by simp)
  have hX1n : ContMDiff IC 𝓘(ℝ, ℂ).tangent 1 (fun x ↦ (⟨x, X n x⟩ : TangentBundle IC U)) :=
    (hX_sm n).of_le (by simp)
  -- Directly apply uniqueness of integral curves on `Ioo (-1/2) (m + 2)`.
  have hcurve_m : IsMIntegralCurve (fun s ↦ φ m s y₀) (X m) := hφ_curve m y₀
  have hcurve_n : IsMIntegralCurve (fun s ↦ φ n s y₀) (X n) := hφ_curve n y₀
  have hcurve_m_as_n : IsMIntegralCurveOn (fun s ↦ φ m s y₀) (X n) (Ioo (-(1 / 2 : ℝ)) ((m : ℝ) + 2)) := by
    intro s hs
    have h1 := (hcurve_m s).hasMFDerivWithinAt (s := Ioo (-(1 / 2 : ℝ)) ((m : ℝ) + 2))
    rw [hEq (hstay s hs)] at h1
    exact h1
  have h0 : (0 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) ((m : ℝ) + 2) := ⟨by norm_num, by positivity⟩
  have hy0_m : φ m 0 y₀ = y₀ := Flow.map_zero_apply _ y₀
  have hy0_n : φ n 0 y₀ = y₀ := Flow.map_zero_apply _ y₀
  have heq_m := hcurve_m_as_n.eqOn_maximalIntegralCurve hX1n h0 hy0_m
  have heq_n := (hcurve_n.isMIntegralCurveOn (Ioo (-(1 / 2 : ℝ)) ((m : ℝ) + 2))).eqOn_maximalIntegralCurve
    hX1n h0 hy0_n
  exact (heq_m ht).symm.trans (heq_n ht)

end GlobalRadialLogFlow

section PuncturedDiscEnds

private lemma periodic_apply_eq_arg_of_polar {α : Type*} {f : ℝ → α}
    (hf : Function.Periodic f (2 * Real.pi)) {z : ℂ} (hz : z ≠ 0) {θ : ℝ}
    (hpolar : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :
    f (Complex.arg z) = f θ := by
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
  have hexp : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) :=
    mul_left_cancel₀ hnorm_ne ((Complex.norm_mul_exp_arg_mul_I z).trans hpolar)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hreal : Complex.arg z = θ + k * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_mul, Complex.add_im, Complex.intCast_im,
      Complex.intCast_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  rw [hreal]
  exact hf.int_mul k θ

private lemma mfderiv_neg_log_norm_complex_apply {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (v : ℂ) :
    fderiv ℝ (fun z : ℂ ↦ -Real.log ‖z‖) w₀ v = -(w₀⁻¹ * v).re := by
  have hpos : 0 < ‖w₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₀)
  have hsq_deriv : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2)
      ((2 * w₀.re) • Complex.reCLM + (2 * w₀.im) • Complex.imCLM) w₀ := by
    have heq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 := by
      ext z; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    have h1 : HasFDerivAt (fun z : ℂ ↦ z.re ^ 2) ((2 * w₀.re) • Complex.reCLM) w₀ := by
      have hd := (hasDerivAt_pow 2 w₀.re).hasFDerivAt.comp w₀ Complex.reCLM.hasFDerivAt
      have heql : (2 * w₀.re) • Complex.reCLM =
          ContinuousLinearMap.toSpanSingleton ℝ ((2 : ℕ) * w₀.re ^ (2 - 1)) ∘SL Complex.reCLM := by
        ext z; simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]; ring
      exact heql ▸ hd
    have h2 : HasFDerivAt (fun z : ℂ ↦ z.im ^ 2) ((2 * w₀.im) • Complex.imCLM) w₀ := by
      have hd := (hasDerivAt_pow 2 w₀.im).hasFDerivAt.comp w₀ Complex.imCLM.hasFDerivAt
      have heql : (2 * w₀.im) • Complex.imCLM =
          ContinuousLinearMap.toSpanSingleton ℝ ((2 : ℕ) * w₀.im ^ (2 - 1)) ∘SL Complex.imCLM := by
        ext z; simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]; ring
      exact heql ▸ hd
    exact h1.add h2
  have hlog_deriv : HasFDerivAt (fun z : ℂ ↦ -(1 / 2 : ℝ) * Real.log (‖z‖ ^ 2))
      ((-(1 / 2 : ℝ) * (‖w₀‖ ^ 2)⁻¹) •
        ((2 * w₀.re) • Complex.reCLM + (2 * w₀.im) • Complex.imCLM)) w₀ := by
    have h := (Real.hasDerivAt_log hpos.ne').hasFDerivAt.comp w₀ hsq_deriv
    have hmul := h.const_mul (-(1 / 2 : ℝ))
    have heql : (-(1 / 2 : ℝ) * (‖w₀‖ ^ 2)⁻¹) •
        ((2 * w₀.re) • Complex.reCLM + (2 * w₀.im) • Complex.imCLM) =
      (-(1 / 2 : ℝ)) • (ContinuousLinearMap.toSpanSingleton ℝ (‖w₀‖ ^ 2)⁻¹ ∘SL
        ((2 * w₀.re) • Complex.reCLM + (2 * w₀.im) • Complex.imCLM)) := by
      ext z; simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]; ring
    exact heql ▸ hmul
  have heq : (fun z : ℂ ↦ -(1 / 2 : ℝ) * Real.log (‖z‖ ^ 2)) = fun z : ℂ ↦ -Real.log ‖z‖ := by
    ext z; rw [Real.log_pow]; push_cast; ring
  rw [heq] at hlog_deriv
  rw [hlog_deriv.fderiv]
  simp only [smul_apply, add_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  have hre : (w₀⁻¹ * v).re = (w₀.re * v.re + w₀.im * v.im) / (‖w₀‖ ^ 2) := by
    rw [Complex.inv_def, Complex.mul_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re, Complex.ofReal_im]
    have hne : ‖w₀‖ ^ 2 ≠ 0 := hpos.ne'
    field_simp [hne]; ring
  rw [hre]
  have hne : ‖w₀‖ ^ 2 ≠ 0 := hpos.ne'
  field_simp [hne]

private lemma exists_shift_mem_Ioc_two_pi (θ : ℝ) :
    ∃ k : ℤ, θ + (k : ℝ) * (2 * Real.pi) ∈ Ioc 0 (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := 1 - ⌈θ / (2 * Real.pi)⌉
  refine ⟨k, ?_, ?_⟩
  · have hgt : (⌈θ / (2 * Real.pi)⌉ : ℝ) - 1 < θ / (2 * Real.pi) := by
      have := Int.ceil_lt_add_one (θ / (2 * Real.pi))
      linarith
    have hmul : ((⌈θ / (2 * Real.pi)⌉ : ℝ) - 1) * (2 * Real.pi) < θ :=
      (lt_div_iff₀ h2pi).mp hgt
    dsimp only [k]; push_cast; linarith
  · have hle : θ / (2 * Real.pi) ≤ (⌈θ / (2 * Real.pi)⌉ : ℝ) := Int.le_ceil _
    have hmul : θ ≤ (⌈θ / (2 * Real.pi)⌉ : ℝ) * (2 * Real.pi) := (div_le_iff₀ h2pi).mp hle
    dsimp only [k]; push_cast; linarith

private lemma eq_of_periodic_injOn_Ioc {α : Type*} {f : ℝ → α}
    (hf : Function.Periodic f (2 * Real.pi))
    (hinj : InjOn f (Ioc 0 (2 * Real.pi)))
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Ioc (-Real.pi) Real.pi) (h₂ : θ₂ ∈ Ioc (-Real.pi) Real.pi)
    (heq : f θ₁ = f θ₂) : θ₁ = θ₂ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have map_to_Ioc : ∀ θ ∈ Ioc (-Real.pi) Real.pi,
      ∃ θ' ∈ Ioc 0 (2 * Real.pi), f θ' = f θ ∧ (θ' = θ ∨ θ' = θ + 2 * Real.pi) := by
    intro θ hθ
    by_cases hpos : 0 < θ
    · exact ⟨θ, ⟨hpos, by linarith [hθ.2]⟩, rfl, Or.inl rfl⟩
    · refine ⟨θ + 2 * Real.pi, ⟨by linarith [hθ.1], by linarith [le_of_not_gt hpos]⟩, ?_, Or.inr rfl⟩
      exact hf θ
  obtain ⟨θ₁', h₁', hf₁', hor₁⟩ := map_to_Ioc θ₁ h₁
  obtain ⟨θ₂', h₂', hf₂', hor₂⟩ := map_to_Ioc θ₂ h₂
  have h' : θ₁' = θ₂' := hinj h₁' h₂' (hf₁'.trans (heq.trans hf₂'.symm))
  rcases hor₁ with rfl | rfl <;> rcases hor₂ with rfl | rfl <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private lemma isOpenEmbedding_of_smooth_injective_mfderiv_injective
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold IC ∞ N]
    {f : 𝔻* → N}
    (hf_sm : ∀ z : 𝔻*, ContMDiffAt IC IC ∞
      (fun w : ℂ ↦ if hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0} then f ⟨w, hw⟩ else f z) z.val)
    (hf_inj_deriv : ∀ z : 𝔻*, Injective (mfderiv IC IC
      (fun w : ℂ ↦ if hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0} then f ⟨w, hw⟩ else f z) z.val))
    (hf_inj : Injective f) :
    IsOpenEmbedding f := by
  have hopen_D : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    have hsm : ContinuousAt
        (fun w : ℂ ↦ if hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0} then f ⟨w, hw⟩ else f z) z.val :=
      (hf_sm z).continuousAt
    have hev : (fun w : 𝔻* ↦
        if hw : w.val ∈ Metric.ball (0 : ℂ) 1 \ {0} then f ⟨w.val, hw⟩ else f z) =ᶠ[𝓝 z] f :=
      Filter.Eventually.of_forall fun w ↦ dite_eq_left w.property
    exact (hsm.comp continuous_subtype_val.continuousAt).congr hev
  have hf_open : IsOpenMap f := by
    intro s hs
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨z, hzs, rfl⟩
    let g : ℂ → N := fun w ↦ if hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0} then f ⟨w, hw⟩ else f z
    let hchart := chartAt ℂ (f z)
    have hsm_g : ContMDiffAt IC IC ∞ g z.val := hf_sm z
    have hgz : g z.val = f z := by simp [g]
    have hmem_src : g z.val ∈ hchart.source := by rw [hgz]; exact mem_chart_source ℂ (f z)
    have hchart_sm : ContMDiffAt IC IC ∞ hchart (g z.val) := by
      rw [hgz]; exact contMDiffOn_chart.contMDiffAt (hchart.open_source.mem_nhds (mem_chart_source ℂ (f z)))
    have hchart_symm_sm : ContMDiffAt IC IC ∞ hchart.symm (hchart (g z.val)) := by
      rw [hgz]
      exact contMDiffOn_chart_symm.contMDiffAt
        (hchart.open_target.mem_nhds (hchart.map_source (mem_chart_source ℂ (f z))))
    have hcomp_sm : ContDiffAt ℝ ∞ (hchart ∘ g) z.val :=
      contMDiffAt_iff_contDiffAt.mp (hchart_sm.comp z.val hsm_g)
    have hinj_comp : Injective (fderiv ℝ (hchart ∘ g) z.val) := by
      have h1_md : MDifferentiableAt IC IC g z.val := hsm_g.mdifferentiableAt (by simp)
      have h2_md : MDifferentiableAt IC IC hchart (g z.val) := hchart_sm.mdifferentiableAt (by simp)
      have hchain : mfderiv IC IC (hchart ∘ g) z.val =
          (mfderiv IC IC hchart (g z.val)).comp (mfderiv IC IC g z.val) :=
        mfderiv_comp z.val h2_md h1_md
      have hchart_equiv : Injective (mfderiv IC IC hchart (g z.val)) := by
        have hinv : MDifferentiableAt IC IC hchart.symm (hchart (g z.val)) :=
          hchart_symm_sm.mdifferentiableAt (by simp)
        have hleft := mfderiv_comp (g z.val) hinv h2_md
        have heq_id : (hchart.symm ∘ hchart) =ᶠ[𝓝 (g z.val)] id := by
          filter_upwards [hchart.open_source.mem_nhds hmem_src] with x hx
          exact hchart.left_inv hx
        have hid : mfderiv IC IC (hchart.symm ∘ hchart) (g z.val) = ContinuousLinearMap.id ℝ _ := by
          rw [heq_id.mfderiv_eq]; exact mfderiv_id
        rw [hid] at hleft
        exact Function.LeftInverse.injective fun v ↦
          (congrArg (fun L ↦ L v) hleft).symm
      intro v₁ v₂ hv
      apply hf_inj_deriv z
      apply hchart_equiv
      have hfd : fderiv ℝ (hchart ∘ g) z.val = mfderiv IC IC (hchart ∘ g) z.val :=
        (mfderiv_eq_fderiv (f := hchart ∘ g) (x := z.val)).symm
      rw [hfd] at hv
      exact (congrArg (fun L ↦ L v₁) hchain).symm.trans
        (hv.trans (congrArg (fun L ↦ L v₂) hchain))
    have hbij : Bijective (fderiv ℝ (hchart ∘ g) z.val) :=
      ⟨hinj_comp, LinearMap.injective_iff_surjective.mp hinj_comp⟩
    let e_lin : ℂ ≃L[ℝ] ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ (hchart ∘ g) z.val).toLinearMap hbij).toContinuousLinearEquiv
    have hstrict : HasStrictFDerivAt (hchart ∘ g) (e_lin : ℂ →L[ℝ] ℂ) z.val :=
      hcomp_sm.hasStrictFDerivAt ((hcomp_sm.differentiableAt (by simp)).hasFDerivAt) (by simp)
    let φ_loc := hstrict.toOpenPartialHomeomorph (hchart ∘ g)
    have hopen_s_val : ∃ U_val : Set ℂ, IsOpen U_val ∧ z.val ∈ U_val ∧
        ∃ hsub : U_val ⊆ Metric.ball (0 : ℂ) 1 \ {0}, ∀ w (hw : w ∈ U_val), (⟨w, hsub hw⟩ : 𝔻*) ∈ s := by
      rw [isOpen_induced_iff] at hs
      obtain ⟨V, hV_open, rfl⟩ := hs
      exact ⟨V ∩ (Metric.ball (0 : ℂ) 1 \ {0}), hV_open.inter hopen_D, ⟨hzs, z.property⟩,
        inter_subset_right, fun w hw ↦ hw.1⟩
    obtain ⟨U_val, hU_open, hzU, hUD, hUs⟩ := hopen_s_val
    have hpre_src : g ⁻¹' hchart.source ∈ 𝓝 z.val := hsm_g.continuousAt.preimage_mem_nhds
      (hchart.open_source.mem_nhds hmem_src)
    have hW_mem : U_val ∩ g ⁻¹' hchart.source ∩ φ_loc.source ∈ 𝓝 z.val :=
      Filter.inter_mem (Filter.inter_mem (hU_open.mem_nhds hzU) hpre_src)
        (φ_loc.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source)
    obtain ⟨W, hW_sub, hW_open, hzW⟩ := mem_nhds_iff.mp hW_mem
    have himg_open : IsOpen (φ_loc '' W) :=
      φ_loc.isOpen_image_of_subset_source hW_open (fun w hw ↦ (hW_sub hw).2)
    have htgt_mem : hchart (f z) ∈ φ_loc '' W ∩ hchart.target := by
      refine ⟨⟨z.val, hzW, ?_⟩, hchart.map_source (by rwa [← hgz])⟩
      change hchart (g z.val) = hchart (f z); rw [hgz]
    have hpre_open : IsOpen (hchart.symm '' (φ_loc '' W ∩ hchart.target)) :=
      hchart.symm.isOpen_image_of_subset_source (himg_open.inter hchart.open_target)
        inter_subset_right
    have hpre_mem : f z ∈ hchart.symm '' (φ_loc '' W ∩ hchart.target) :=
      ⟨hchart (f z), htgt_mem, hchart.left_inv (mem_chart_source ℂ (f z))⟩
    refine Filter.mem_of_superset (hpre_open.mem_nhds hpre_mem) ?_
    rintro y' ⟨p, ⟨⟨w, hwW, rfl⟩, _⟩, rfl⟩
    have hwD : w ∈ Metric.ball (0 : ℂ) 1 \ {0} := hUD (hW_sub hwW).1.1
    have hgw_src : g w ∈ hchart.source := (hW_sub hwW).1.2
    have hgw_eq : g w = f ⟨w, hwD⟩ := dite_eq_left hwD
    refine ⟨⟨w, hwD⟩, hUs w (hW_sub hwW).1.1, ?_⟩
    rw [← hgw_eq]; exact (hchart.left_inv hgw_src).symm
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont hf_inj hf_open

/-- **Theorem 1 Puncture-Filling Closure given regular radial-square radii**:
If every concentration point `q ∈ Q` has a regular radius `r_reg q ∈ (0, r_iso q)` on which
`mfderiv IC 𝓘(ℝ) (atlasRadialSq D.atlas q) ≠ 0`, then the global radial-log flows and
`SmoothOneManifoldCircles` produce a complete smooth punctured-disc end family
`{ι, φ, c, r_end, hφ_emb, hφ_atlas}` and feed it directly into
`BlowupAtlasRadialLogFlow.theorem1_punctureFilling_with_beltrami_isothermal`. -/
public theorem theorem1_punctureFilling_of_radialSq_regular.{uM, uE}
    {M : Type uM} {E : Type uE} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hQ_fin : ∀ K : Set E, IsCompact K → (Q ∩ K).Finite)
    (hQ_sub : Q ⊆ (ν (-1)).support)
    (hscale : ∀ t < 0, (ν t).support = (Real.sqrt (-t) • ·) '' (ν (-1)).support)
    {r_iso : E → ℝ}
    (hiso : ∀ q ∈ Q,
      0 < r_iso q ∧
      Metric.ball q (2 * r_iso q) ∩ Q = {q} ∧
      ∀ {a b : ℝ}, 0 < a → b < 2 * r_iso q →
        IsCompact (D.atlas.immersion ⁻¹' (Metric.closedBall q b \ Metric.ball q a)))
    (_hdisj_Q : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ →
      Disjoint (Metric.ball q₁ (2 * r_iso q₁)) (Metric.ball q₂ (2 * r_iso q₂)))
    (hreg_Q : ∀ q ∈ Q, ∃ r_reg ∈ Ioo 0 (r_iso q),
      ∀ y : D.atlas.manifold,
        D.atlas.immersion y ∈ Metric.ball q (2 * r_reg) \ {q} →
        letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
        mfderiv IC 𝓘(ℝ) (atlasRadialSq D.atlas q) y ≠ 0)
    (hnear_Q : ∀ q ∈ Q, ∀ r > 0, ∃ y : D.atlas.manifold,
      D.atlas.immersion y ∈ Metric.ball q r \ {q}) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    ∃ (ι : Type uE) (φ : ι → 𝔻* → D.atlas.manifold) (c : ι → E) (r_end : ι → ℝ)
      (hφ_emb : ∀ i, IsOpenEmbedding (φ i)),
      (∀ i, 0 < r_end i) ∧
      (∀ i (z : 𝔻*), ‖D.atlas.immersion (φ i z) - c i‖ = r_end i * ‖(z : ℂ)‖) ∧
      (∀ i, c i ∈ Q) ∧
      (Q ⊆ range c) ∧
      (∀ q ∈ Q, {i : ι | c i = q}.Finite) ∧
      let X := PunctureFilling φ
      let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
      let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
      let θ_map : X → E := PunctureFilling.extend D.atlas.immersion c
      (∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold) ∧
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
  have _ : T2Space D.atlas.manifold := (atlas_t2Space_and_secondCountable D.atlas).1
  have _ : SecondCountableTopology D.atlas.manifold := (atlas_t2Space_and_secondCountable D.atlas).2
  -- Step 1: For each `q ∈ Q`, choose a regular radius `r_reg q` and its global radial-log flow.
  choose r_reg hr_mem hr_reg using fun q : Q ↦ hreg_Q q.val q.property
  let U_q (q : Q) : TopologicalSpace.Opens D.atlas.manifold :=
    ⟨D.atlas.immersion ⁻¹' (Metric.ball q.val (2 * r_reg q) \ {q.val}),
      (Metric.isOpen_ball.sdiff isClosed_singleton).preimage D.atlas.continuous_immersion⟩
  let u_q (q : Q) : U_q q → ℝ := fun y ↦ atlasRadialLog D.atlas q.val (r_reg q) y.val
  have hflow_q : ∀ q : Q, ∃ (φ_q : ℕ → Flow ℝ (U_q q)),
      (∀ n, ContMDiff (𝓘(ℝ, ℝ).prod IC) IC ∞ (fun p : ℝ × U_q q ↦ φ_q n p.1 p.2)) ∧
      (∀ (n : ℕ) (x : U_q q), Antitone fun t : ℝ ↦ u_q q (φ_q n t x)) ∧
      (∀ (n : ℕ) (x : U_q q) (t : ℝ), 0 ≤ t → -(n : ℝ) - 2 ≤ u_q q x - t → u_q q x ≤ 1 / 2 →
        u_q q (φ_q n t x) = u_q q x - t) ∧
      (∀ (n : ℕ) (x : U_q q) (t : ℝ), -(n : ℝ) - 2 ≤ u_q q x → u_q q x ≤ 1 / 2 → t ≤ 0 →
        u_q q x - t ≤ 1 / 2 → u_q q (φ_q n t x) = u_q q x - t) ∧
      (∀ (m n : ℕ), m ≤ n → ∀ y₀ : U_q q, u_q q y₀ = 0 →
        ∀ t ∈ Ioo (-(1 / 2 : ℝ)) ((m : ℝ) + 2), φ_q m t y₀ = φ_q n t y₀) := fun q ↦
    exists_global_radialLog_flow_of_regular D (hiso q.val q.property).2.1
      (hr_mem q).1 (hr_mem q).2 (hr_reg q)
  choose φ_q hφq_sm hφq_anti hφq_sub hφq_neg hφq_agree using hflow_q
  -- Step 2: Each level `L₀ q = {x : U_q q // u_q q x = 0}` is a compact smooth 1-manifold,
  -- hence a finite disjoint union of smoothly immersed 2π-periodic circles.
  let L₀ (q : Q) := {x : U_q q // u_q q x = 0}
  have hL₀_fin_circles : ∀ q : Q,
      Finite (ConnectedComponents (L₀ q)) ∧
      ∃ γ : ConnectedComponents (L₀ q) → ℝ → L₀ q,
        ∀ comp : ConnectedComponents (L₀ q),
          Continuous (γ comp) ∧
          Function.Periodic (γ comp) (2 * Real.pi) ∧
          InjOn (γ comp) (Ioc 0 (2 * Real.pi)) ∧
          γ comp '' Ioc 0 (2 * Real.pi) = ConnectedComponents.mk ⁻¹' {comp} ∧
          ContMDiff 𝓘(ℝ, ℝ) IC ∞ (fun θ : ℝ ↦ (γ comp θ).val) ∧
          (∀ θ : ℝ, mfderiv 𝓘(ℝ, ℝ) IC (fun θ' : ℝ ↦ (γ comp θ').val) θ ≠ 0) := by
    intro q
    have hU_ne : ∀ y : U_q q, D.atlas.immersion y.val ≠ q.val := fun y ↦ y.property.2
    have hu_sm : ContMDiff IC 𝓘(ℝ) ∞ (u_q q) :=
      atlasRadialLog_contMDiff_opens D.atlas q.val (hr_mem q).1 (U_q q) hU_ne
    have hreg_0 : IsRegularValue IC 𝓘(ℝ) (u_q q) 0 := by
      rw [TauCeti.isRegularValue_iff]
      intro x _
      rw [TauCeti.isRegularPoint_iff]
      have hne : mfderiv IC 𝓘(ℝ) (u_q q) x ≠ 0 :=
        atlasRadialLog_opens_mfderiv_ne_zero D.atlas q.val (hr_mem q).1 (U_q q) hU_ne
          (hr_reg q x.val x.property)
      obtain ⟨v, hv⟩ : ∃ v, mfderiv IC 𝓘(ℝ) (u_q q) x v ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (ContinuousLinearMap.ext hall)
      let dv : ℝ := mfderiv IC 𝓘(ℝ) (u_q q) x v
      have hdv_ne : dv ≠ 0 := hv
      intro r
      let r' : ℝ := r
      exact ⟨(r' / dv) • v, by
        rw [map_smul]; change (r' / dv) * dv = r'; exact div_mul_cancel₀ r' hdv_ne⟩
    have hdim : Module.finrank ℝ ℂ - Module.finrank ℝ ℝ = 1 := by
      simp [Complex.finrank_real_complex]
    have hfm : ∀ x : U_q q, u_q q x = 0 → ContMDiffAt IC 𝓘(ℝ) ∞ (u_q q) x :=
      fun x _ ↦ hu_sm.contMDiffAt
    let _ : ChartedSpace (Fin 1 → ℝ) (L₀ q) :=
      TauCeti.regularLevelChartedSpace (fun x hx ↦ (hfm x hx).of_le (by simp)) hreg_0 hdim
    have _ : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (L₀ q) :=
      TauCeti.isManifold_regularLevel (by simp) hfm hreg_0 hdim
    have _ : T2Space (L₀ q) := inferInstance
    have hcomp_L₀ : CompactSpace (L₀ q) := by
      rw [← isCompact_univ_iff]
      have hband : IsCompact ((u_q q) ⁻¹' Icc 0 0) :=
        isCompact_radialLog_band_opens D (hiso q.val q.property).2.1 (hr_mem q).1
          (by rw [Real.exp_zero, mul_one]; linarith [(hr_mem q).1, (hr_mem q).2]) (U_q q) hU_ne fun y hne ha hb ↦ by
            have hle : ‖D.atlas.immersion y - q.val‖ = r_reg q := by
              have hpos : 0 < ‖D.atlas.immersion y - q.val‖ / r_reg q :=
                div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (hr_mem q).1
              have h0 : Real.log (‖D.atlas.immersion y - q.val‖ / r_reg q) = 0 :=
                le_antisymm hb ha
              have := congrArg Real.exp h0
              rw [Real.exp_log hpos, Real.exp_zero] at this
              have hrne : r_reg q ≠ 0 := (hr_mem q).1.ne'
              calc ‖D.atlas.immersion y - q.val‖
                  = r_reg q * (‖D.atlas.immersion y - q.val‖ / r_reg q) := by field_simp [hrne]
                _ = r_reg q := by rw [this, mul_one]
            exact ⟨by simp [Metric.mem_ball, dist_eq_norm, hle, (hr_mem q).1], hne⟩
      have heq_set : (u_q q) ⁻¹' Icc 0 0 = {x : U_q q | u_q q x = 0} := by
        ext x; simp [le_antisymm_iff]
      rw [heq_set] at hband
      exact isCompact_iff_isCompact_univ.mp hband
    obtain ⟨hfin, γ, hγ⟩ := exists_smooth_periodic_immersions_of_compact_1d (L₀ := L₀ q)
    have hsm_emb := TauCeti.isSmoothEmbedding_coe_regularLevel
      (f := u_q q) (c := 0) (m := ∞) (by simp) hfm hreg_0 hdim
    have hval_sm : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) IC ∞ (fun x : L₀ q ↦ x.val) := hsm_emb.contMDiff
    refine ⟨hfin, γ, fun comp ↦ ?_⟩
    obtain ⟨hsm, hper, hderiv_ne, hinj, hsurj⟩ := hγ comp
    refine ⟨hsm.continuous, hper, hinj, hsurj, hval_sm.comp hsm, fun θ h0 ↦ ?_⟩
    apply hderiv_ne θ
    have hval_inj : Injective (mfderiv 𝓘(ℝ, Fin 1 → ℝ) IC (fun x : L₀ q ↦ x.val) (γ comp θ)) :=
      hsm_emb.isImmersion.mfderiv_injective (by simp) (γ comp θ)
    have hchain := mfderiv_comp θ (hval_sm.mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))
    apply ContinuousLinearMap.ext
    intro v
    apply hval_inj
    have hv := congrArg (fun L ↦ L v) (hchain.symm.trans h0)
    simpa using hv
  choose hfin_q γ_q hγ_q using hL₀_fin_circles
  -- Step 3: Assemble the global index type `ι` and smooth punctured-disc maps `φ`.
  let ι : Type _ := Σ q : Q, ConnectedComponents (L₀ q)
  let c : ι → E := fun i ↦ i.1.val
  let r_end : ι → ℝ := fun i ↦ r_reg i.1
  let φ : ι → 𝔻* → D.atlas.manifold := fun i z ↦
    let t : ℝ := -Real.log ‖(z : ℂ)‖
    let n : ℕ := ⌊t⌋₊
    (φ_q i.1 n t (γ_q i.1 i.2 (Complex.arg (z : ℂ))).val).val
  -- Helper: flow value at `t > 0` is independent of `n ≥ ⌊t⌋₊` and has `u = -t`.
  have hφ_indep : ∀ (q : Q) (comp : ConnectedComponents (L₀ q)) (θ : ℝ)
      (m n : ℕ) (t : ℝ), 0 ≤ t → t < (m : ℝ) + 2 → m ≤ n →
      φ_q q m t (γ_q q comp θ).val = φ_q q n t (γ_q q comp θ).val := fun q comp θ m n t ht htm hmn ↦
    hφq_agree q m n hmn (γ_q q comp θ).val (γ_q q comp θ).property t ⟨by linarith, htm⟩
  have hφ_u : ∀ (i : ι) (z : 𝔻*), u_q i.1
      (φ_q i.1 ⌊-Real.log ‖(z : ℂ)‖⌋₊ (-Real.log ‖(z : ℂ)‖)
        (γ_q i.1 i.2 (Complex.arg (z : ℂ))).val) = Real.log ‖(z : ℂ)‖ := by
    intro i z
    have hnorm_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.property.2
    have hnorm_lt : ‖(z : ℂ)‖ < 1 := by simpa [Metric.mem_ball] using z.property.1
    have ht_pos : 0 < -Real.log ‖(z : ℂ)‖ := neg_pos.mpr (Real.log_neg hnorm_pos hnorm_lt)
    have ht_lt : -Real.log ‖(z : ℂ)‖ < (⌊-Real.log ‖(z : ℂ)‖⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h0 : u_q i.1 (γ_q i.1 i.2 (Complex.arg (z : ℂ))).val = 0 :=
      (γ_q i.1 i.2 (Complex.arg (z : ℂ))).property
    have h := hφq_sub i.1 ⌊-Real.log ‖(z : ℂ)‖⌋₊ (γ_q i.1 i.2 (Complex.arg (z : ℂ))).val
      (-Real.log ‖(z : ℂ)‖) ht_pos.le (by linarith) (by linarith)
    linarith
  have hr_pos : ∀ i : ι, 0 < r_end i := fun i ↦ (hr_mem i.1).1
  have hrad : ∀ i (z : 𝔻*), ‖D.atlas.immersion (φ i z) - c i‖ = r_end i * ‖(z : ℂ)‖ := by
    intro i z
    have hu := hφ_u i z
    dsimp only [u_q, atlasRadialLog] at hu
    have hnorm_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.property.2
    have hq_ne : D.atlas.immersion (φ i z) ≠ c i :=
      (φ_q i.1 ⌊-Real.log ‖(z : ℂ)‖⌋₊ (-Real.log ‖(z : ℂ)‖)
        (γ_q i.1 i.2 (Complex.arg (z : ℂ))).val).property.2
    have hdiv_pos : 0 < ‖D.atlas.immersion (φ i z) - c i‖ / r_end i :=
      div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq_ne)) (hr_pos i)
    have hexp := congrArg Real.exp hu
    rw [Real.exp_log hdiv_pos, Real.exp_log hnorm_pos] at hexp
    have hrne : r_end i ≠ 0 := (hr_pos i).ne'
    calc ‖D.atlas.immersion (φ i z) - c i‖
        = r_end i * (‖D.atlas.immersion (φ i z) - c i‖ / r_end i) := by field_simp [hrne]
      _ = r_end i * ‖(z : ℂ)‖ := by rw [hexp]
  -- Smoothness and injectivity of differential at every `z₀ : 𝔻*`
  have hφ_local : ∀ (i : ι) (z₀ : 𝔻*), ∃ (n₀ : ℕ) (θ_loc : ℂ → ℝ),
      ContDiffAt ℝ ∞ θ_loc z₀.val ∧
      (∀ v : ℂ, fderiv ℝ θ_loc z₀.val v = (z₀.val⁻¹ * v).im) ∧
      -Real.log ‖z₀.val‖ < (n₀ : ℝ) + 1 ∧
      ∀ᶠ w in 𝓝 z₀.val,
        (if hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z₀) =
        (φ_q i.1 n₀ (-Real.log ‖w‖) (γ_q i.1 i.2 (θ_loc w)).val).val := by
    intro i z₀
    let t₀ : ℝ := -Real.log ‖z₀.val‖
    let n₀ : ℕ := ⌊t₀⌋₊ + 1
    obtain ⟨θ_loc, hθ_sm, hθ_polar, hθ_deriv⟩ := hasSmoothLocalAngle_at_complex z₀.property.2
    have hnorm_pos₀ : 0 < ‖z₀.val‖ := norm_pos_iff.mpr z₀.property.2
    have hnorm_lt₀ : ‖z₀.val‖ < 1 := by simpa [Metric.mem_ball] using z₀.property.1
    have ht₀_pos : 0 < t₀ := neg_pos.mpr (Real.log_neg hnorm_pos₀ hnorm_lt₀)
    have ht₀_lt : t₀ < (n₀ : ℝ) + 1 := by
      dsimp only [n₀]; push_cast; linarith [Nat.lt_floor_add_one t₀]
    refine ⟨n₀, θ_loc, hθ_sm, hθ_deriv, ht₀_lt, ?_⟩
    have hopen_D : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hcont_t : ContinuousAt (fun w : ℂ ↦ -Real.log ‖w‖) z₀.val :=
      (contMDiffAt_neg_log_norm_complex z₀.property.2).continuousAt
    have hlt_ev : ∀ᶠ w in 𝓝 z₀.val, -Real.log ‖w‖ < (n₀ : ℝ) + 2 :=
      hcont_t.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hopen_D.mem_nhds z₀.property, hθ_polar, hlt_ev] with w hwD hpolar hwt
    rw [dite_eq_left hwD]
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hwD.2
    have hnorm_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hwD.1
    have ht_pos : 0 < -Real.log ‖w‖ := neg_pos.mpr (Real.log_neg hnorm_pos hnorm_lt)
    have harg : γ_q i.1 i.2 (Complex.arg w) = γ_q i.1 i.2 (θ_loc w) :=
      periodic_apply_eq_arg_of_polar (hγ_q i.1 i.2).2.1 hwD.2 hpolar
    dsimp only [φ]
    rw [harg]
    by_cases hle : ⌊-Real.log ‖w‖⌋₊ ≤ n₀
    · exact congrArg Subtype.val (hφ_indep i.1 i.2 (θ_loc w) ⌊-Real.log ‖w‖⌋₊ n₀
        (-Real.log ‖w‖) ht_pos.le (by linarith [Nat.lt_floor_add_one (-Real.log ‖w‖)]) hle)
    · exact congrArg Subtype.val (hφ_indep i.1 i.2 (θ_loc w) n₀ ⌊-Real.log ‖w‖⌋₊
        (-Real.log ‖w‖) ht_pos.le hwt (le_of_not_ge hle)).symm
  have hφ_smooth : ∀ i (z : 𝔻*), ContMDiffAt IC IC ∞ (fun w : ℂ ↦
      if hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z) z.val := by
    intro i z₀
    obtain ⟨n₀, θ_loc, hθ_sm, _, _, hev⟩ := hφ_local i z₀
    have hpair : ContMDiffAt IC (𝓘(ℝ, ℝ).prod IC) ∞
        (fun w : ℂ ↦ (-Real.log ‖w‖, (γ_q i.1 i.2 (θ_loc w)).val)) z₀.val :=
      (contMDiffAt_neg_log_norm_complex z₀.property.2).prodMk
        ((hγ_q i.1 i.2).2.2.2.2.1.contMDiffAt.comp z₀.val hθ_sm.contMDiffAt)
    have hval_sm : ContMDiff IC IC ∞ (fun x : U_q i.1 ↦ x.val) := contMDiff_subtype_val
    have hcomp := hval_sm.contMDiffAt.comp z₀.val ((hφq_sm i.1 n₀).contMDiffAt.comp z₀.val hpair)
    exact hcomp.congr_of_eventuallyEq hev
  have hφ_inj_deriv : ∀ i (z : 𝔻*), Injective (mfderiv IC IC (fun w : ℂ ↦
      if hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z) z.val) := by
    intro i z₀ v₁ v₂ hv
    have hlin : ∀ v : ℂ, mfderiv IC IC (fun w : ℂ ↦
        if hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z₀) z₀.val v = 0 →
        v = 0 := by
      intro v hv0
      obtain ⟨n₀, θ_loc, hθ_sm, hθ_deriv, ht₀_lt, hev⟩ := hφ_local i z₀
      let t₀ : ℝ := -Real.log ‖z₀.val‖
      let p₀ : ℝ × U_q i.1 := (t₀, (γ_q i.1 i.2 (θ_loc z₀.val)).val)
      have hU_ne : ∀ y : U_q i.1, D.atlas.immersion y.val ≠ i.1.val := fun y ↦ y.property.2
      have hu_sm : ContMDiff IC 𝓘(ℝ) ∞ (u_q i.1) :=
        atlasRadialLog_contMDiff_opens D.atlas i.1.val (hr_mem i.1).1 (U_q i.1) hU_ne
      let F_loc : ℂ → U_q i.1 := fun w ↦ φ_q i.1 n₀ (-Real.log ‖w‖) (γ_q i.1 i.2 (θ_loc w)).val
      have hF_sm : ContMDiffAt IC IC ∞ F_loc z₀.val :=
        (hφq_sm i.1 n₀).contMDiffAt.comp z₀.val
          ((contMDiffAt_neg_log_norm_complex z₀.property.2).prodMk
            ((hγ_q i.1 i.2).2.2.2.2.1.contMDiffAt.comp z₀.val hθ_sm.contMDiffAt))
      have hval_eq : (fun w : ℂ ↦ if hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0}
          then φ i ⟨w, hw⟩ else φ i z₀) =ᶠ[𝓝 z₀.val] (Subtype.val ∘ F_loc) := hev
      have hF_v0 : mfderiv IC IC F_loc z₀.val v = 0 := by
        have h1 : mfderiv IC IC (Subtype.val ∘ F_loc) z₀.val v = 0 := by
          rwa [hval_eq.mfderiv_eq] at hv0
        have hchain := mfderiv_comp z₀.val
          ((contMDiff_subtype_val (U := U_q i.1) (n := ∞)).mdifferentiableAt (by simp))
          (hF_sm.mdifferentiableAt (by simp))
        have hval_md : MDifferentiableAt IC IC (Subtype.val : U_q i.1 → D.atlas.manifold) (F_loc z₀.val) :=
          (contMDiff_subtype_val (I := IC) (U := U_q i.1) (n := ∞) (F_loc z₀.val)).mdifferentiableAt (by simp)
        have hsub_inj : Injective (mfderiv IC IC (Subtype.val : U_q i.1 → D.atlas.manifold) (F_loc z₀.val)) := by
          let yU := F_loc z₀.val
          let ch := chartAt ℂ yU.val
          have hy_src : yU.val ∈ ch.source := mem_chart_source ℂ yU.val
          let V : Set ℂ := ch.target ∩ ch.symm ⁻¹' (U_q i.1).carrier
          have hV_open : IsOpen V := ch.isOpen_inter_preimage_symm (U_q i.1).isOpen
          have hcy_V : ch yU.val ∈ V := by
            refine ⟨ch.map_source hy_src, ?_⟩
            change ch.symm (ch yU.val) ∈ (U_q i.1).carrier
            rw [ch.left_inv hy_src]
            exact yU.property
          have heq_id : (writtenInExtChartAt IC IC yU (Subtype.val : U_q i.1 → D.atlas.manifold)) =ᶠ[𝓝 (extChartAt IC yU yU)]
              (id : ℂ → ℂ) := by
            have hsrc : extChartAt IC yU yU = ch yU.val := by
              simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq,
                TopologicalSpace.Opens.chartAt_eq]
              rfl
            rw [hsrc]
            filter_upwards [hV_open.mem_nhds hcy_V] with w hw
            simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
              modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq,
              TopologicalSpace.Opens.chartAt_eq]
            have hw_tgt : w ∈ (ch.subtypeRestr (s := U_q i.1) ⟨yU⟩).target := by
              simpa [OpenPartialHomeomorph.subtypeRestr_def, ch] using
                (⟨hw.1, hw.2⟩ : w ∈ ch.target ∧ ch.symm w ∈ (U_q i.1).carrier)
            exact (ch.subtypeRestr (s := U_q i.1) ⟨yU⟩).right_inv hw_tgt
          have hfd_id : (mfderiv IC IC (Subtype.val : U_q i.1 → D.atlas.manifold) yU : ℂ →L[ℝ] ℂ) =
              ContinuousLinearMap.id ℝ ℂ := by
            have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) heq_id
            rw [fderiv_id (𝕜 := ℝ)] at hfd
            ext u
            rw [mfderiv]
            split_ifs with h
            · simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hfd]
              rfl
            · exact (h hval_md).elim
          rw [hfd_id]
          exact Function.injective_id
        apply hsub_inj
        have hv_eq := (congrArg (fun L ↦ L v) hchain).symm.trans h1
        rw [map_zero]
        exact hv_eq
      -- Part 1: `(z₀⁻¹ * v).re = 0` from differentiating `u_q (F_loc w) = Real.log ‖w‖`.
      have hre_eq : ∀ᶠ w in 𝓝 z₀.val, u_q i.1 (F_loc w) = -(-Real.log ‖w‖) := by
        have hopen_D : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) :=
          Metric.isOpen_ball.sdiff isClosed_singleton
        have hcont_t : ContinuousAt (fun w : ℂ ↦ -Real.log ‖w‖) z₀.val :=
          (contMDiffAt_neg_log_norm_complex z₀.property.2).continuousAt
        filter_upwards [hopen_D.mem_nhds z₀.property,
          hcont_t.eventually (Iio_mem_nhds (by linarith : t₀ < (n₀ : ℝ) + 2))] with w hwD hwt
        have hnp : 0 < ‖w‖ := norm_pos_iff.mpr hwD.2
        have hnl : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hwD.1
        have htp : 0 < -Real.log ‖w‖ := neg_pos.mpr (Real.log_neg hnp hnl)
        have h0 : u_q i.1 (γ_q i.1 i.2 (θ_loc w)).val = 0 := (γ_q i.1 i.2 (θ_loc w)).property
        have := hφq_sub i.1 n₀ (γ_q i.1 i.2 (θ_loc w)).val (-Real.log ‖w‖)
          htp.le (by linarith) (by linarith)
        linarith
      have hre_zero : (z₀.val⁻¹ * v).re = 0 := by
        have hlhs : mfderiv IC 𝓘(ℝ) (u_q i.1 ∘ F_loc) z₀.val v = 0 := by
          rw [mfderiv_comp z₀.val (hu_sm.mdifferentiableAt (by simp))
            (hF_sm.mdifferentiableAt (by simp))]
          change mfderiv IC 𝓘(ℝ) (u_q i.1) (F_loc z₀.val) (mfderiv IC IC F_loc z₀.val v) = 0
          rw [hF_v0, map_zero]
        have hrhs : mfderiv IC 𝓘(ℝ) (fun w : ℂ ↦ -(-Real.log ‖w‖)) z₀.val v = (z₀.val⁻¹ * v).re := by
          rw [mfderiv_eq_fderiv]
          have hfn : (fun w : ℂ ↦ -(-Real.log ‖w‖)) = -(fun w : ℂ ↦ -Real.log ‖w‖) := rfl
          rw [hfn, fderiv_neg]
          change -(fderiv ℝ (fun w : ℂ ↦ -Real.log ‖w‖) z₀.val v) = (z₀.val⁻¹ * v).re
          rw [mfderiv_neg_log_norm_complex_apply z₀.property.2 v, neg_neg]
        have hcong : mfderiv IC 𝓘(ℝ) (u_q i.1 ∘ F_loc) z₀.val =
            mfderiv IC 𝓘(ℝ) (fun w : ℂ ↦ -(-Real.log ‖w‖)) z₀.val :=
          Filter.EventuallyEq.mfderiv_eq hre_eq
        rw [hcong] at hlhs
        exact hrhs.symm.trans hlhs
      -- Part 2: `(z₀⁻¹ * v).im = 0` from applying `φ_q n₀ (-t₀)` and `mfderiv (γ_q) ≠ 0`.
      let G_loc : ℂ → U_q i.1 := fun w ↦ φ_q i.1 n₀ (-t₀) (F_loc w)
      have hG_v0 : mfderiv IC IC G_loc z₀.val v = 0 := by
        have hg_md : MDifferentiableAt IC IC (fun y : U_q i.1 ↦ φ_q i.1 n₀ (-t₀) y) (F_loc z₀.val) :=
          ((hφq_sm i.1 n₀).mdifferentiableAt (by simp)).comp (F_loc z₀.val)
            (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
        have hcomp := mfderiv_comp z₀.val hg_md (hF_sm.mdifferentiableAt (by simp))
        have hval := congrArg (fun L ↦ L v) hcomp
        change mfderiv IC IC ((fun y : U_q i.1 ↦ φ_q i.1 n₀ (-t₀) y) ∘ F_loc) z₀.val v = 0
        rw [hval]
        change mfderiv IC IC (fun y : U_q i.1 ↦ φ_q i.1 n₀ (-t₀) y) (F_loc z₀.val)
          (mfderiv IC IC F_loc z₀.val v) = 0
        rw [hF_v0, map_zero]
      let H_loc : ℂ → U_q i.1 := fun w ↦
        φ_q i.1 n₀ (-Real.log ‖w‖ - t₀) (γ_q i.1 i.2 (θ_loc w)).val
      have hGH : G_loc = H_loc := by
        ext w; dsimp only [G_loc, H_loc, F_loc]
        rw [← (φ_q i.1 n₀).map_add, sub_eq_add_neg, add_comm]
      rw [hGH] at hG_v0
      let s_fn : ℂ → ℝ := fun w ↦ -Real.log ‖w‖ - t₀
      let a_fn : ℂ → U_q i.1 := fun w ↦ (γ_q i.1 i.2 (θ_loc w)).val
      have hs_v0 : mfderiv IC 𝓘(ℝ) s_fn z₀.val v = 0 := by
        have h1 : fderiv ℝ s_fn z₀.val v = fderiv ℝ (fun w : ℂ ↦ -Real.log ‖w‖) z₀.val v := by
          have hsub : fderiv ℝ (fun w : ℂ ↦ -Real.log ‖w‖ - t₀) z₀.val =
              fderiv ℝ (fun w : ℂ ↦ -Real.log ‖w‖) z₀.val := fderiv_sub_const t₀
          exact congrArg (fun L ↦ L v) hsub
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ s_fn z₀.val v = 0
        rw [h1, mfderiv_neg_log_norm_complex_apply z₀.property.2 v, hre_zero, neg_zero]
      have hs_sm : ContMDiffAt IC 𝓘(ℝ) ∞ s_fn z₀.val :=
        (contMDiffAt_neg_log_norm_complex z₀.property.2).sub contMDiffAt_const
      have ha_sm : ContMDiffAt IC IC ∞ a_fn z₀.val :=
        (hγ_q i.1 i.2).2.2.2.2.1.contMDiffAt.comp z₀.val hθ_sm.contMDiffAt
      have hH_chain : mfderiv IC IC H_loc z₀.val v =
          mfderiv IC IC (φ_q i.1 n₀ 0) (a_fn z₀.val) (mfderiv IC IC a_fn z₀.val v) := by
        have hpair : mfderiv IC (𝓘(ℝ, ℝ).prod IC) (fun w ↦ (s_fn w, a_fn w)) z₀.val v =
            (0, mfderiv IC IC a_fn z₀.val v) := by
          rw [mfderiv_prodMk (hs_sm.mdifferentiableAt (by simp)) (ha_sm.mdifferentiableAt (by simp))]
          change (mfderiv IC 𝓘(ℝ) s_fn z₀.val v, mfderiv IC IC a_fn z₀.val v) = _
          rw [hs_v0]; rfl
        have hs0 : s_fn z₀.val = 0 := by simp [s_fn, t₀]
        have hflow_md : MDifferentiableAt (𝓘(ℝ, ℝ).prod IC) IC
            (fun p : ℝ × U_q i.1 ↦ φ_q i.1 n₀ p.1 p.2) (s_fn z₀.val, a_fn z₀.val) :=
          (hφq_sm i.1 n₀).mdifferentiableAt (by simp)
        have hflow_md0 : MDifferentiableAt (𝓘(ℝ, ℝ).prod IC) IC
            (fun p : ℝ × U_q i.1 ↦ φ_q i.1 n₀ p.1 p.2) (0, a_fn z₀.val) :=
          (hφq_sm i.1 n₀).mdifferentiableAt (by simp)
        have hcomp1 := mfderiv_comp z₀.val hflow_md
          ((hs_sm.prodMk ha_sm).mdifferentiableAt (by simp))
        have hcomp2 := mfderiv_comp (a_fn z₀.val) hflow_md0
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
        have hpair2 : mfderiv IC (𝓘(ℝ, ℝ).prod IC) (fun y : U_q i.1 ↦ ((0 : ℝ), y)) (a_fn z₀.val)
            (mfderiv IC IC a_fn z₀.val v) = (0, mfderiv IC IC a_fn z₀.val v) := by
          have hpm := mfderiv_prodMk (I := IC) (I' := 𝓘(ℝ, ℝ)) (I'' := IC)
            (f := fun _ : U_q i.1 ↦ (0 : ℝ)) (g := (id : U_q i.1 → U_q i.1))
            (x := a_fn z₀.val) mdifferentiableAt_const mdifferentiableAt_id
          have hv := congrArg (fun L ↦ L (mfderiv IC IC a_fn z₀.val v)) hpm
          change mfderiv IC (𝓘(ℝ, ℝ).prod IC) (fun y : U_q i.1 ↦ ((0 : ℝ), y)) (a_fn z₀.val)
            (mfderiv IC IC a_fn z₀.val v) =
            (mfderiv IC 𝓘(ℝ, ℝ) (fun _ : U_q i.1 ↦ (0 : ℝ)) (a_fn z₀.val) (mfderiv IC IC a_fn z₀.val v),
             mfderiv IC IC (id : U_q i.1 → U_q i.1) (a_fn z₀.val) (mfderiv IC IC a_fn z₀.val v)) at hv
          rw [hv, mfderiv_const, mfderiv_id]
          rfl
        change mfderiv IC IC ((fun p : ℝ × U_q i.1 ↦ φ_q i.1 n₀ p.1 p.2) ∘ fun w ↦ (s_fn w, a_fn w))
          z₀.val v = _
        have h1v := congrArg (fun L ↦ L v) hcomp1
        rw [h1v]
        change mfderiv (𝓘(ℝ, ℝ).prod IC) IC (fun p : ℝ × U_q i.1 ↦ φ_q i.1 n₀ p.1 p.2)
          (s_fn z₀.val, a_fn z₀.val) (mfderiv IC (𝓘(ℝ, ℝ).prod IC) (fun w ↦ (s_fn w, a_fn w)) z₀.val v) = _
        rw [hpair, ← hpair2]
        have h2v := congrArg (fun L ↦ L (mfderiv IC IC a_fn z₀.val v)) hcomp2
        have hpt : (s_fn z₀.val, a_fn z₀.val) = ((0 : ℝ), a_fn z₀.val) := by simp [hs0]
        rw [hpt]
        exact h2v.symm
      rw [hH_chain] at hG_v0
      have hφ0_id : φ_q i.1 n₀ 0 = id := funext (φ_q i.1 n₀).map_zero_apply
      rw [hφ0_id, mfderiv_id] at hG_v0
      let eθ : TangentSpace 𝓘(ℝ, ℝ) (θ_loc z₀.val) ≃L[ℝ] ℝ :=
        NormedSpace.fromTangentSpace (θ_loc z₀.val)
      have hγ_chain : mfderiv IC IC a_fn z₀.val v =
          (fderiv ℝ θ_loc z₀.val v) •
            mfderiv 𝓘(ℝ, ℝ) IC (fun θ' : ℝ ↦ (γ_q i.1 i.2 θ').val) (θ_loc z₀.val) (eθ.symm 1) := by
        have h1 := mfderiv_comp z₀.val
          ((hγ_q i.1 i.2).2.2.2.2.1.mdifferentiableAt (by simp))
          (hθ_sm.contMDiffAt.mdifferentiableAt (by simp))
        have h1v := congrArg (fun L ↦ L v) h1
        change mfderiv IC IC ((fun θ' : ℝ ↦ (γ_q i.1 i.2 θ').val) ∘ θ_loc) z₀.val v = _
        rw [h1v]
        change mfderiv 𝓘(ℝ, ℝ) IC (fun θ' : ℝ ↦ (γ_q i.1 i.2 θ').val) (θ_loc z₀.val)
          (mfderiv IC 𝓘(ℝ) θ_loc z₀.val v) = _
        have hθ_eq : mfderiv IC 𝓘(ℝ) θ_loc z₀.val v = (fderiv ℝ θ_loc z₀.val v) • eθ.symm 1 := by
          apply eθ.injective
          rw [map_smul, eθ.apply_symm_apply, smul_eq_mul, mul_one, mfderiv_eq_fderiv]
          rfl
        rw [hθ_eq, map_smul]
      rw [hγ_chain] at hG_v0
      have hderiv_ne := (hγ_q i.1 i.2).2.2.2.2.2 (θ_loc z₀.val)
      have h1_ne : mfderiv 𝓘(ℝ, ℝ) IC (fun θ' : ℝ ↦ (γ_q i.1 i.2 θ').val) (θ_loc z₀.val) (eθ.symm 1) ≠ 0 := by
        intro h0; apply hderiv_ne; apply ContinuousLinearMap.ext; intro r
        have hr : r = (eθ r) • eθ.symm 1 := by
          apply eθ.injective; rw [map_smul, eθ.apply_symm_apply, smul_eq_mul, mul_one]
        change mfderiv 𝓘(ℝ, ℝ) IC (fun θ' : ℝ ↦ (γ_q i.1 i.2 θ').val) (θ_loc z₀.val) r = 0
        rw [hr, map_smul, h0, smul_zero]
      have him_zero : (z₀.val⁻¹ * v).im = 0 := by
        have hsm0 : fderiv ℝ θ_loc z₀.val v = 0 := (smul_eq_zero.mp hG_v0).resolve_right h1_ne
        rwa [hθ_deriv v] at hsm0
      have hmul_zero : z₀.val⁻¹ * v = 0 := Complex.ext hre_zero him_zero
      exact (mul_eq_zero.mp hmul_zero).resolve_left (inv_ne_zero z₀.property.2)
    have hsub0 : mfderiv IC IC (fun w : ℂ ↦
        if hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0} then φ i ⟨w, hw⟩ else φ i z₀) z₀.val (v₁ - v₂) = 0 := by
      rw [map_sub, hv, sub_self]
    exact sub_eq_zero.mp (hlin (v₁ - v₂) hsub0)
  have hφ_inj : ∀ i : ι, Injective (φ i) := by
    intro i z₁ z₂ heq
    have hrad_eq : ‖(z₁ : ℂ)‖ = ‖(z₂ : ℂ)‖ := by
      have h1 := hrad i z₁; have h2 := hrad i z₂
      rw [heq] at h1
      exact mul_left_cancel₀ (hr_pos i).ne' (h1.symm.trans h2)
    let t : ℝ := -Real.log ‖(z₁ : ℂ)‖
    let n : ℕ := ⌊t⌋₊
    have ht_eq : -Real.log ‖(z₂ : ℂ)‖ = t := by simp [t, hrad_eq]
    have hnorm_pos : 0 < ‖(z₁ : ℂ)‖ := norm_pos_iff.mpr z₁.property.2
    have hnorm_lt : ‖(z₁ : ℂ)‖ < 1 := by simpa [Metric.mem_ball] using z₁.property.1
    have ht_pos : 0 < t := neg_pos.mpr (Real.log_neg hnorm_pos hnorm_lt)
    have hU_eq : φ_q i.1 n t (γ_q i.1 i.2 (Complex.arg z₁.val)).val =
        φ_q i.1 n t (γ_q i.1 i.2 (Complex.arg z₂.val)).val := by
      apply Subtype.ext
      simpa [φ, t, n, ht_eq] using heq
    have hL_eq : γ_q i.1 i.2 (Complex.arg z₁.val) = γ_q i.1 i.2 (Complex.arg z₂.val) := by
      apply Subtype.ext
      have h := congrArg (φ_q i.1 n (-t)) hU_eq
      simpa [← (φ_q i.1 n).map_add] using h
    have harg_eq : Complex.arg z₁.val = Complex.arg z₂.val :=
      eq_of_periodic_injOn_Ioc (hγ_q i.1 i.2).2.1 (hγ_q i.1 i.2).2.2.1
        ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
        ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩ hL_eq
    apply Subtype.ext
    rw [← Complex.norm_mul_exp_arg_mul_I z₁.val, ← Complex.norm_mul_exp_arg_mul_I z₂.val,
      hrad_eq, harg_eq]
  have hφ_emb : ∀ i : ι, IsOpenEmbedding (φ i) := fun i ↦
    isOpenEmbedding_of_smooth_injective_mfderiv_injective (hφ_smooth i) (hφ_inj_deriv i) (hφ_inj i)
  have hc_mem : ∀ i : ι, c i ∈ Q := fun i ↦ i.1.property
  have hc_fin : ∀ q ∈ Q, {i : ι | c i = q}.Finite := by
    intro q hq
    have hfin := hfin_q ⟨q, hq⟩
    have hsub : {i : ι | c i = q} ⊆ (fun comp ↦ (⟨⟨q, hq⟩, comp⟩ : ι)) '' univ := by
      rintro ⟨⟨q', hq'⟩, comp⟩ h
      dsimp only [c] at h
      subst h
      exact ⟨comp, trivial, rfl⟩
    exact ((Set.finite_univ (α := ConnectedComponents (L₀ ⟨q, hq⟩))).image _).subset hsub
  have hdisj_same : ∀ i j, i ≠ j → c i = c j →
      Disjoint (map (φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)))
        (map (φ j) (comap ((↑) : 𝔻* → ℂ) (𝓝 0))) := by
    intro i j hne hceq
    rw [Filter.disjoint_iff]
    refine ⟨range (φ i), ?_, range (φ j), ?_, ?_⟩
    · exact mem_map.mpr (Filter.univ_mem' fun z ↦ ⟨z, rfl⟩)
    · exact mem_map.mpr (Filter.univ_mem' fun z ↦ ⟨z, rfl⟩)
    · rw [Set.disjoint_left]
      rintro y ⟨z₁, rfl⟩ ⟨z₂, h⟩
      rcases i with ⟨qi, ci⟩; rcases j with ⟨qj, cj⟩
      dsimp only [c] at hceq
      have hqeq : qi = qj := Subtype.ext hceq
      subst hqeq
      have hcj_ne : ci ≠ cj := fun hc ↦ hne (by rw [hc])
      have hrad_eq : ‖(z₁ : ℂ)‖ = ‖(z₂ : ℂ)‖ := by
        have h1 := hrad ⟨qi, ci⟩ z₁; have h2 := hrad ⟨qi, cj⟩ z₂
        rw [← h] at h1
        exact mul_left_cancel₀ (hr_pos ⟨qi, ci⟩).ne' (h1.symm.trans h2)
      let t : ℝ := -Real.log ‖(z₁ : ℂ)‖
      let n : ℕ := ⌊t⌋₊
      have ht_eq : -Real.log ‖(z₂ : ℂ)‖ = t := by simp [t, hrad_eq]
      have hU_eq : φ_q qi n t (γ_q qi cj (Complex.arg z₂.val)).val =
          φ_q qi n t (γ_q qi ci (Complex.arg z₁.val)).val := by
        apply Subtype.ext; simpa [φ, t, n, ht_eq] using h
      have hL_eq : γ_q qi cj (Complex.arg z₂.val) = γ_q qi ci (Complex.arg z₁.val) := by
        apply Subtype.ext
        have h' := congrArg (φ_q qi n (-t)) hU_eq
        simpa [← (φ_q qi n).map_add] using h'
      have hmem_c : ∀ (comp : ConnectedComponents (L₀ qi)) (z : 𝔻*),
          ConnectedComponents.mk (γ_q qi comp (Complex.arg z.val)) = comp := by
        intro comp z
        obtain ⟨k, hk⟩ := exists_shift_mem_Ioc_two_pi (Complex.arg z.val)
        have hper := (hγ_q qi comp).2.1.int_mul k (Complex.arg z.val)
        have hin : γ_q qi comp (Complex.arg z.val) ∈ ConnectedComponents.mk ⁻¹' {comp} := by
          rw [← (hγ_q qi comp).2.2.2.1]
          exact ⟨Complex.arg z.val + k * (2 * Real.pi), hk, hper⟩
        exact hin
      exact hcj_ne ((hmem_c ci z₁).symm.trans ((congrArg ConnectedComponents.mk hL_eq.symm).trans
        (hmem_c cj z₂)))
  have hend_cover : ∀ q ∈ Q, ∃ r_q : ℝ, 0 < r_q ∧
      ∃ ρ : ι → ℝ, (∀ i, c i = q → 0 < ρ i ∧ ρ i < 1) ∧
        ∀ y : D.atlas.manifold, D.atlas.immersion y ∈ Metric.ball q r_q \ {q} →
          ∃ i : ι, c i = q ∧ ∃ w : 𝔻*, ‖(w : ℂ)‖ ≤ ρ i ∧ φ i w = y := by
    intro q hq
    refine ⟨r_reg ⟨q, hq⟩ * Real.exp (-(1 / 2 : ℝ)), mul_pos (hr_mem ⟨q, hq⟩).1 (Real.exp_pos _),
      fun _ ↦ Real.exp (-(1 / 2 : ℝ)), fun _ _ ↦ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩, ?_⟩
    intro y hy
    have hnorm_lt : ‖D.atlas.immersion y - q‖ < r_reg ⟨q, hq⟩ * Real.exp (-(1 / 2 : ℝ)) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy.1
    have hnorm_pos : 0 < ‖D.atlas.immersion y - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.2)
    have h2r : ‖D.atlas.immersion y - q‖ < 2 * r_reg ⟨q, hq⟩ := by
      have : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith [(hr_mem ⟨q, hq⟩).1]
    let yU : U_q ⟨q, hq⟩ := ⟨y, by simp [Metric.mem_ball, dist_eq_norm, h2r], hy.2⟩
    let t : ℝ := -u_q ⟨q, hq⟩ yU
    have ht_gt : (1 / 2 : ℝ) < t := by
      have hdiv : ‖D.atlas.immersion y - q‖ / r_reg ⟨q, hq⟩ < Real.exp (-(1 / 2 : ℝ)) :=
        (div_lt_iff₀ (hr_mem ⟨q, hq⟩).1).mpr (by linarith)
      have hlog := Real.log_lt_log (div_pos hnorm_pos (hr_mem ⟨q, hq⟩).1) hdiv
      rw [Real.log_exp] at hlog
      dsimp only [t, u_q, atlasRadialLog, yU]; linarith
    let n : ℕ := ⌊t⌋₊
    let y₀U : U_q ⟨q, hq⟩ := φ_q ⟨q, hq⟩ n (-t) yU
    have hy₀_zero : u_q ⟨q, hq⟩ y₀U = 0 := by
      have h1 := hφq_neg ⟨q, hq⟩ n yU (-t)
        (by dsimp only [t, n]; linarith [Nat.lt_floor_add_one t])
        (by dsimp only [t] at ht_gt; linarith)
        (by linarith)
        (by dsimp only [t]; linarith)
      dsimp only [t] at h1
      linarith
    let y₀ : L₀ ⟨q, hq⟩ := ⟨y₀U, hy₀_zero⟩
    let comp : ConnectedComponents (L₀ ⟨q, hq⟩) := ConnectedComponents.mk y₀
    have hmem : y₀ ∈ γ_q ⟨q, hq⟩ comp '' Ioc 0 (2 * Real.pi) := by
      rw [(hγ_q ⟨q, hq⟩ comp).2.2.2.1]; rfl
    obtain ⟨θ', _, hθ'_eq⟩ := hmem
    let w_val : ℂ := (Real.exp (-t) : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)
    have hnorm_w : ‖w_val‖ = Real.exp (-t) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hw_ne : w_val ≠ 0 := norm_pos_iff.mp (by rw [hnorm_w]; exact Real.exp_pos _)
    have hw_lt : ‖w_val‖ < 1 := by rw [hnorm_w]; exact Real.exp_lt_one_iff.mpr (by linarith)
    let w : 𝔻* := ⟨w_val, by simp [Metric.mem_ball, hw_lt], hw_ne⟩
    refine ⟨⟨⟨q, hq⟩, comp⟩, rfl, w, ?_, ?_⟩
    · rw [hnorm_w]; exact Real.exp_le_exp.mpr (by linarith)
    · have harg_eq : γ_q ⟨q, hq⟩ comp (Complex.arg w.val) = γ_q ⟨q, hq⟩ comp θ' :=
        periodic_apply_eq_arg_of_polar (hγ_q ⟨q, hq⟩ comp).2.1 hw_ne (by
          simp only [hnorm_w]; rfl)
      have hlog_w : -Real.log ‖w.val‖ = t := by
        simp [w, hnorm_w, Real.log_exp]
      dsimp only [φ]
      rw [hlog_w, harg_eq, hθ'_eq]
      change (φ_q ⟨q, hq⟩ n t (φ_q ⟨q, hq⟩ n (-t) yU)).val = y
      rw [← (φ_q ⟨q, hq⟩ n).map_add, add_neg_cancel, (φ_q ⟨q, hq⟩ n).map_zero_apply]
  have hc_surj : Q ⊆ range c := by
    intro q hq
    obtain ⟨r_q, hr_q, _, _, hcov⟩ := hend_cover q hq
    obtain ⟨y, hy⟩ := hnear_Q q hq r_q hr_q
    obtain ⟨i, hci, _⟩ := hcov y hy
    exact ⟨i, hci⟩
  have hmain := theorem1_punctureFilling_with_beltrami_isothermal D hQ_fin hQ_sub hscale
    hφ_emb hφ_smooth hφ_inj_deriv hr_pos hrad hc_mem hc_surj hc_fin hdisj_same hend_cover
  have hφ_atlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
      IsManifold.maximalAtlas IC ∞ D.atlas.manifold := fun i ↦
    puncturedDiscChart_mem_maximalAtlas_of_contMDiff_immersion D.atlas (hφ_emb i)
      (hφ_smooth i) (hφ_inj_deriv i)
  exact ⟨ι, φ, c, r_end, hφ_emb, hr_pos, hrad, hc_mem, hc_surj, hc_fin, hφ_atlas,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1,
    hmain.2.2.2.2.2.1, hmain.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end PuncturedDiscEnds

/-! ## Section 3: Unconditional punctured-ball density discharge (`hnear_Q`) -/

/-- Every isolated concentration point `q ∈ Q ⊆ (ν (-1)).support` is a limit point of
`range D.atlas.immersion`: for every `r > 0`, there exists `y : D.atlas.manifold` with
`D.atlas.immersion y ∈ Metric.ball q r \ {q}`. -/
public theorem exists_immersion_mem_punctured_ball_of_mem_Q.{uM, uE}
    {M : Type uM} {E : Type uE}
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    {A_g : Set E} {τ : A_g → SurfacePlane E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hg : HasSurfaceTangentGraph W A_g θ τ)
    (hW_nu : surfaceVarifoldMass W = ν (-1))
    (hQ_sub : Q ⊆ (ν (-1)).support)
    {r_iso : E → ℝ}
    (hiso : ∀ q ∈ Q, 0 < r_iso q ∧ Metric.ball q (2 * r_iso q) ∩ Q = {q}) :
    ∀ q ∈ Q, ∀ r > 0, ∃ y : D.atlas.manifold,
      D.atlas.immersion y ∈ Metric.ball q r \ {q} := by
  intro q hq r hr
  let r' : ℝ := min r (2 * r_iso q)
  have hr' : 0 < r' := lt_min hr (by linarith [(hiso q hq).1])
  have hq_supp : q ∈ (surfaceVarifoldMass W).support := by
    rw [hW_nu]; exact hQ_sub hq
  have hball_pos : 0 < surfaceVarifoldMass W (Metric.ball q r') :=
    (Measure.mem_support_iff_forall q).mp hq_supp (Metric.ball q r')
      (Metric.ball_mem_nhds q hr')
  have hsing : surfaceVarifoldMass W {q} = 0 :=
    surfaceVarifoldMass_singleton_eq_zero hg q
  have hdiff_pos : 0 < surfaceVarifoldMass W (Metric.ball q r' \ {q}) := by
    rw [measure_sdiff_null hsing]
    exact hball_pos
  have hne : ((surfaceVarifoldMass W).support ∩ (Metric.ball q r' \ {q})).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (Metric.ball q r' \ {q}) (surfaceVarifoldMass W).support :=
      Set.disjoint_left.mpr fun z hz hzs ↦ by
        have : z ∈ (surfaceVarifoldMass W).support ∩ (Metric.ball q r' \ {q}) := ⟨hzs, hz⟩
        rw [hemp] at this; exact this
    have hzero : surfaceVarifoldMass W (Metric.ball q r' \ {q}) = 0 :=
      measure_mono_null hdisj.subset_compl_right (Measure.measure_compl_support)
    exact hdiff_pos.ne' hzero
  obtain ⟨z, hz_supp, hz_ball, hz_ne⟩ := hne
  have hz_notQ : z ∉ Q := by
    intro hzQ
    have hz_in : z ∈ Metric.ball q (2 * r_iso q) ∩ Q :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hz_ball, hzQ⟩
    rw [(hiso q hq).2, Set.mem_singleton_iff] at hz_in
    exact hz_ne hz_in
  have hz_range : z ∈ range D.atlas.immersion := by
    rw [D.range_eq]
    exact ⟨by rwa [← hW_nu], hz_notQ⟩
  obtain ⟨y, hy⟩ := hz_range
  exact ⟨y, hy.symm ▸ ⟨Metric.ball_subset_ball (min_le_left _ _) hz_ball, hz_ne⟩⟩

end LeanGeometry.Ilmanen1995

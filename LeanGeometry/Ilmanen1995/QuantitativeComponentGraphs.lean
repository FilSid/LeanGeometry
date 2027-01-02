module

public import LeanGeometry.Ilmanen1995.ShrinkerChartClassical
public import LeanGeometry.Ilmanen1995.UnitComponentSmoothGraphs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative local `C^∞` orthogonal shrinker graphs in 3D

This module bridges `UnitComponentSmoothGraphs.lean` and `ShrinkerChartClassical.lean`
with explicit quantitative `C¹` and `C²` estimates for local tangent-adapted smooth
shrinker graphs in a 3-dimensional real inner product space `E`:

1. Explicit universal slope constant `quantitativeCGrad = 1 / 2` and scale-invariant
   component-height parameter `quantitativeSigmaScale = 1 / 8192` (matching
   `SurfaceHeight.s` in `LocalWeakShrinkerGraphs.lean`).
2. `quantitativeGraph_gradient_and_height_bounds`: Mean-Value-Theorem derivation of
   - `‖fderiv ℝ g y‖ ≤ C_grad` (`≤ 1 / 2`),
   - `|g y - g y₀| ≤ (1 / 2) * ‖y - y₀‖` (`LipschitzOnWith (1/2)` cone bound),
   - `|g y - g y₀| ≤ (C_hess / (2 * r₀)) * ‖y - y₀‖ ^ 2` (sharp quadratic Taylor height bound),
   from `fderiv ℝ g y₀ = 0` and `‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C_hess / r₀` on a ball of
   radius `R ≤ quantitativeSigmaOfHess C_hess * r₀`.
3. `quantitativeGraph_of_unitSmoothShrinkerGraphAt`: given any
   `HasUnitSmoothShrinkerGraphAt Z (Metric.ball p r₀) p` in `dim E = 3` and any
   tangent-adapted orthonormal basis `e : OrthonormalBasis (Fin 3) ℝ E`, produces a
   `C^∞` classical shrinker graph `g` on an open ball `Ω = Metric.ball (frameCoord e p) ρ`
   with `ρ ∈ Ioo 0 r₀` (chosen from the patch's local `C²` bound), `frameGraphParam e g (frameCoord e p) = p`,
   `fderiv ℝ g (frameCoord e p) = 0`, `‖fderiv ℝ g y‖ ≤ 1 / 2`,
   `‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C_hess / r₀`, sharp quadratic height bound
   `|g y - g (frameCoord e p)| ≤ (C_hess / (2 * r₀)) * ‖y - frameCoord e p‖ ^ 2`,
   inclusion of the graph image into `(surfaceVarifoldMass Z).support ∩ Metric.ball p r₀`,
   and `IsClassicalShrinkerGraphOn g Ω`.
4. `HasLocalUnitComponents.quantitative_center_graph`: direct specialization to every
   unit-density component limit `V j` of `HasLocalUnitComponents W θ p r₀ V`.

Note: Unlike Ilmanen (1995), equation (23), this local result picks `ρ` from the
patch's own `C²` bound (without a uniform lower bound decaying with `ε`) and gives
inclusion of the graph in the support rather than equality of sets inside `B_{σs}(p)`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

/-- Universal slope cap matching `C_grad ≤ 1 / 2`. -/
@[expose] public noncomputable def quantitativeCGrad : ℝ := 1 / 2

/-- Universal baseline scale factor matching `LocalWeakShrinkerGraphs` (`s = 1 / 8192`). -/
@[expose] public noncomputable def quantitativeSigmaScale : ℝ := 1 / 8192

/-- `quantitativeCGrad` lies in `(0, 1 / 2]`. -/
public theorem quantitativeCGrad_bounds :
    0 < quantitativeCGrad ∧ quantitativeCGrad ≤ 1 / 2 := by
  unfold quantitativeCGrad
  norm_num

/-- `quantitativeSigmaScale` lies in `(0, 1)`. -/
public theorem quantitativeSigmaScale_mem_Ioo :
    quantitativeSigmaScale ∈ Ioo (0 : ℝ) 1 := by
  unfold quantitativeSigmaScale
  norm_num

/-- Explicit universal graph radius factor given a dimensionless Hessian constant `C_hess > 0`:
`σ_graph C_hess = min (1 / 4) (1 / (2 * C_hess)) ∈ (0, 1)`. -/
@[expose] public noncomputable def quantitativeSigmaOfHess (C_hess : ℝ) : ℝ :=
  min (1 / 4) (1 / (2 * C_hess))

/-- For any `C_hess > 0`, `quantitativeSigmaOfHess C_hess ∈ (0, 1)`. -/
public theorem quantitativeSigmaOfHess_mem_Ioo {C_hess : ℝ} (hC : 0 < C_hess) :
    quantitativeSigmaOfHess C_hess ∈ Ioo (0 : ℝ) 1 := by
  unfold quantitativeSigmaOfHess
  constructor
  · exact lt_min (by norm_num) (by positivity)
  · exact (min_le_left _ _).trans_lt (by norm_num)

/-- Given a `C²` function `g : Plane → ℝ` on `Ω = Metric.ball y₀ R` with zero gradient at `y₀`
and Hessian bound `‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C_hess / r₀` for all `y ∈ Ω`, where
`0 < R ≤ quantitativeSigmaOfHess C_hess * r₀` and `0 < r₀`, `0 < C_hess`:
- `‖fderiv ℝ g y‖ ≤ (C_hess / r₀) * ‖y - y₀‖ ≤ quantitativeCGrad` (`= 1 / 2`),
- `|g y - g y₀| ≤ (1 / 2) * ‖y - y₀‖`,
- `|g y - g y₀| ≤ (C_hess / (2 * r₀)) * ‖y - y₀‖ ^ 2`. -/
public theorem quantitativeGraph_gradient_and_height_bounds
    {g : Plane → ℝ} {y₀ : Plane} {R r₀ C_hess : ℝ}
    (hr₀ : 0 < r₀) (hC : 0 < C_hess)
    (hR : R ≤ quantitativeSigmaOfHess C_hess * r₀)
    (hg : ContDiffOn ℝ 2 g (Metric.ball y₀ R))
    (hgrad0 : fderiv ℝ g y₀ = 0)
    (hhess : ∀ y ∈ Metric.ball y₀ R, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C_hess / r₀) :
    ∀ y ∈ Metric.ball y₀ R,
      ‖fderiv ℝ g y‖ ≤ (C_hess / r₀) * ‖y - y₀‖ ∧
      ‖fderiv ℝ g y‖ ≤ quantitativeCGrad ∧
      |g y - g y₀| ≤ quantitativeCGrad * ‖y - y₀‖ ∧
      |g y - g y₀| ≤ (C_hess / (2 * r₀)) * ‖y - y₀‖ ^ 2 := by
  set Ω := Metric.ball y₀ R
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hΩ_conv : Convex ℝ Ω := convex_ball y₀ R
  have hdiff_grad : ∀ z ∈ Ω, DifferentiableAt ℝ (fderiv ℝ g) z := fun z hz ↦
    ((hg.contDiffAt (hΩ_open.mem_nhds hz)).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hdiff_g : ∀ z ∈ Ω, DifferentiableAt ℝ g z := fun z hz ↦
    (hg.contDiffAt (hΩ_open.mem_nhds hz)).differentiableAt (by norm_num)
  have hσ_le : quantitativeSigmaOfHess C_hess ≤ 1 / (2 * C_hess) := min_le_right _ _
  have hR_bound : (C_hess / r₀) * R ≤ 1 / 2 := by
    calc (C_hess / r₀) * R
        ≤ (C_hess / r₀) * (quantitativeSigmaOfHess C_hess * r₀) :=
          mul_le_mul_of_nonneg_left hR (by positivity)
      _ ≤ (C_hess / r₀) * ((1 / (2 * C_hess)) * r₀) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hσ_le hr₀.le) (by positivity)
      _ = 1 / 2 := by field_simp [hC.ne', hr₀.ne']
  intro y hy
  have hdist : ‖y - y₀‖ < R := by simpa [Ω, Metric.mem_ball, dist_eq_norm] using hy
  have hy0_mem : y₀ ∈ Ω := Metric.mem_ball_self (by linarith [norm_nonneg (y - y₀)])
  have hgrad_le : ‖fderiv ℝ g y‖ ≤ (C_hess / r₀) * ‖y - y₀‖ := by
    have hmvt := hΩ_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hdiff_grad z hz) hhess hy0_mem hy
    simpa only [hgrad0, sub_zero] using hmvt
  have hgrad_half : ‖fderiv ℝ g y‖ ≤ quantitativeCGrad := by
    calc ‖fderiv ℝ g y‖
        ≤ (C_hess / r₀) * ‖y - y₀‖ := hgrad_le
      _ ≤ (C_hess / r₀) * R := mul_le_mul_of_nonneg_left hdist.le (by positivity)
      _ ≤ 1 / 2 := hR_bound
      _ = quantitativeCGrad := rfl
  have hht_lin : |g y - g y₀| ≤ quantitativeCGrad * ‖y - y₀‖ := by
    have hmvt := hΩ_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hdiff_g z hz)
      (fun z hz ↦ by
        have hzd : ‖z - y₀‖ < R := by simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz
        have hz_g : ‖fderiv ℝ g z‖ ≤ (C_hess / r₀) * ‖z - y₀‖ := by
          have := hΩ_conv.norm_image_sub_le_of_norm_fderiv_le
            (fun w hw ↦ hdiff_grad w hw) hhess hy0_mem hz
          simpa only [hgrad0, sub_zero] using this
        exact hz_g.trans ((mul_le_mul_of_nonneg_left hzd.le (by positivity)).trans hR_bound))
      hy0_mem hy
    simpa only [Real.norm_eq_abs, quantitativeCGrad] using hmvt
  have hht_quad : |g y - g y₀| ≤ (C_hess / (2 * r₀)) * ‖y - y₀‖ ^ 2 := by
    set v : Plane := y - y₀
    set M : ℝ := C_hess / r₀
    set h : ℝ → ℝ := fun t ↦ g (y₀ + t • v)
    set fpos : ℝ → ℝ := fun t ↦ (M * ‖v‖ ^ 2 / 2) * t ^ 2 - h t
    set fneg : ℝ → ℝ := fun t ↦ (M * ‖v‖ ^ 2 / 2) * t ^ 2 + h t
    have hmem_seg : ∀ t ∈ Icc (0 : ℝ) 1, y₀ + t • v ∈ Ω := by
      intro t ht
      have hconv : (1 - t) • y₀ + t • y ∈ Ω :=
        hΩ_conv hy0_mem hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have heq : (1 - t) • y₀ + t • y = y₀ + t • v := by
        simp only [v]
        module
      rwa [heq] at hconv
    have hderiv_h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h ((fderiv ℝ g (y₀ + t • v)) v) t := by
      intro t ht
      have hline : HasDerivAt (fun s : ℝ ↦ y₀ + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add y₀
      exact (hdiff_g (y₀ + t • v) (hmem_seg t ht)).hasFDerivAt.comp_hasDerivAt t hline
    have hderiv_bound : ∀ t ∈ Icc (0 : ℝ) 1,
        |(fderiv ℝ g (y₀ + t • v)) v| ≤ (M * ‖v‖ ^ 2) * t := by
      intro t ht
      have hmvt := hΩ_conv.norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ hdiff_grad w hw) hhess hy0_mem (hmem_seg t ht)
      have hgrad_t : ‖fderiv ℝ g (y₀ + t • v)‖ ≤ M * ‖t • v‖ := by
        simpa only [hgrad0, sub_zero, add_sub_cancel_left] using hmvt
      calc |(fderiv ℝ g (y₀ + t • v)) v|
          = ‖(fderiv ℝ g (y₀ + t • v)) v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ g (y₀ + t • v)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
        _ ≤ (M * ‖t • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hgrad_t (norm_nonneg v)
        _ = (M * (t * ‖v‖)) * ‖v‖ := by
            rw [norm_smul, Real.norm_of_nonneg ht.1]
        _ = (M * ‖v‖ ^ 2) * t := by ring
    have hderiv_quad : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ (M * ‖v‖ ^ 2 / 2) * s ^ 2) ((M * ‖v‖ ^ 2) * t) t := by
      intro t
      have := (hasDerivAt_pow 2 t).const_mul (M * ‖v‖ ^ 2 / 2)
      exact this.congr_deriv (by ring)
    have hpos_mono : MonotoneOn fpos (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact fun t ht ↦ ((hderiv_quad t).sub (hderiv_h t ht)).continuousAt.continuousWithinAt
      · intro t ht
        exact ((hderiv_quad t).sub (hderiv_h t (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
        have hd : HasDerivAt fpos ((M * ‖v‖ ^ 2) * t - (fderiv ℝ g (y₀ + t • v)) v) t :=
          (hderiv_quad t).sub (hderiv_h t ht')
        rw [hd.deriv]
        linarith [(abs_le.mp (hderiv_bound t ht')).2]
    have hneg_mono : MonotoneOn fneg (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact fun t ht ↦ ((hderiv_quad t).add (hderiv_h t ht)).continuousAt.continuousWithinAt
      · intro t ht
        exact ((hderiv_quad t).add (hderiv_h t (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
        have hd : HasDerivAt fneg ((M * ‖v‖ ^ 2) * t + (fderiv ℝ g (y₀ + t • v)) v) t :=
          (hderiv_quad t).add (hderiv_h t ht')
        rw [hd.deriv]
        linarith [(abs_le.mp (hderiv_bound t ht')).1]
    have h01_pos : fpos 0 ≤ fpos 1 := hpos_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have h01_neg : fneg 0 ≤ fneg 1 := hneg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hh0 : h 0 = g y₀ := by simp [h]
    have hh1 : h 1 = g y := by simp [h, v]
    have hcoeff : M * ‖v‖ ^ 2 / 2 = (C_hess / (2 * r₀)) * ‖y - y₀‖ ^ 2 := by
      simp only [M, v]; field_simp [hr₀.ne']
    rw [← hcoeff]
    exact abs_le.mpr ⟨by simp only [fneg, hh0, hh1] at h01_neg; linarith,
      by simp only [fpos, hh0, hh1] at h01_pos; linarith⟩
  exact ⟨hgrad_le, hgrad_half, hht_lin, hht_quad⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Ambient distance bound for a tangent-adapted orthonormal-frame graph with slope `≤ 1 / 2`. -/
public theorem norm_frameGraphParam_sub_le
    (e : OrthonormalBasis (Fin 3) ℝ E) {g : Plane → ℝ} {y y₀ : Plane}
    (hslope : |g y - g y₀| ≤ quantitativeCGrad * ‖y - y₀‖) :
    ‖frameGraphParam e g y - frameGraphParam e g y₀‖ ≤ 2 * ‖y - y₀‖ := by
  have hdiff : frameGraphParam e g y - frameGraphParam e g y₀ =
      (y.1 - y₀.1) • e 0 + (y.2 - y₀.2) • e 1 + (g y - g y₀) • e 2 := by
    simp only [frameGraphParam]
    module
  rw [hdiff]
  have h1 : |y.1 - y₀.1| ≤ ‖y - y₀‖ := by simp [Prod.norm_def]
  have h2 : |y.2 - y₀.2| ≤ ‖y - y₀‖ := by simp [Prod.norm_def]
  have h01 : ⟪e 0, e 1⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp e.orthonormal]
  have h02 : ⟪e 0, e 2⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp e.orthonormal]
  have h10 : ⟪e 1, e 0⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp e.orthonormal]
  have h12 : ⟪e 1, e 2⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp e.orthonormal]
  have h20 : ⟪e 2, e 0⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp e.orthonormal]
  have h21 : ⟪e 2, e 1⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp e.orthonormal]
  have hsq : ‖(y.1 - y₀.1) • e 0 + (y.2 - y₀.2) • e 1 + (g y - g y₀) • e 2‖ ^ 2 =
      (y.1 - y₀.1) ^ 2 + (y.2 - y₀.2) ^ 2 + (g y - g y₀) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h01, h02, h10, h12, h20, h21, real_inner_self_eq_norm_sq, e.orthonormal.1,
      norm_smul, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hg_sq : (g y - g y₀) ^ 2 ≤ (1 / 4 : ℝ) * ‖y - y₀‖ ^ 2 := by
    have habs : |g y - g y₀| ≤ (1 / 2 : ℝ) * ‖y - y₀‖ := hslope
    have := mul_self_le_mul_self (abs_nonneg _) habs
    simpa [sq_abs, sq] using this.trans_eq (by ring)
  have h1_sq : (y.1 - y₀.1) ^ 2 ≤ ‖y - y₀‖ ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) h1
    simpa [sq_abs, sq] using this
  have h2_sq : (y.2 - y₀.2) ^ 2 ≤ ‖y - y₀‖ ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) h2
    simpa [sq_abs, sq] using this
  have hsq_le : ‖(y.1 - y₀.1) • e 0 + (y.2 - y₀.2) • e 1 + (g y - g y₀) • e 2‖ ^ 2 ≤
      (2 * ‖y - y₀‖) ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg ‖y - y₀‖]
  nlinarith [norm_nonneg ((y.1 - y₀.1) • e 0 + (y.2 - y₀.2) • e 1 + (g y - g y₀) • e 2),
    norm_nonneg (y - y₀)]

omit [BorelSpace E] in
/-- Quantitative single-sheet `C^∞` orthogonal shrinker graph around `p` obtained from
`HasUnitSmoothShrinkerGraphAt Z (Metric.ball p r₀) p` in any tangent-adapted orthonormal
frame `e : OrthonormalBasis (Fin 3) ℝ E`: produces a radius `ρ ∈ Ioo 0 r₀`, a dimensionless
Hessian bound constant `C_hess > 0`, and a `C^∞` height function `g : Plane → ℝ` on
`Ω = Metric.ball (frameCoord e p) ρ` satisfying:
- `g` passes through `p` with zero gradient at `frameCoord e p`,
- `‖fderiv ℝ g y‖ ≤ quantitativeCGrad` (`= 1 / 2`) for all `y ∈ Ω`,
- `‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C_hess / r₀` for all `y ∈ Ω`,
- `|g y - g (frameCoord e p)| ≤ (C_hess / (2 * r₀)) * ‖y - frameCoord e p‖ ^ 2` for all `y ∈ Ω`,
- `IsClassicalShrinkerGraphOn g Ω`,
- `frameGraphParam e g y ∈ (surfaceVarifoldMass Z).support ∩ Metric.ball p r₀` for all `y ∈ Ω`. -/
public theorem quantitativeGraph_of_unitSmoothShrinkerGraphAt
    {Z : Measure (SurfaceVarifoldPoint E)} {p : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (e : OrthonormalBasis (Fin 3) ℝ E)
    (hpatch : HasUnitSmoothShrinkerGraphAt Z (Metric.ball p r₀) p)
    (hTan : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass Z).support p Q →
        ∀ v : E, ⟪Q.val v, e 2⟫_ℝ = 0) :
    ∃ (ρ C_hess : ℝ) (g : Plane → ℝ),
      let y₀ := frameCoord e p
      let Ω := Metric.ball y₀ ρ
      0 < ρ ∧ ρ < r₀ ∧ 0 < C_hess ∧
      ContDiffOn ℝ ∞ g Ω ∧
      frameGraphParam e g y₀ = p ∧
      fderiv ℝ g y₀ = 0 ∧
      IsClassicalShrinkerGraphOn g Ω ∧
      (∀ y ∈ Ω, ‖fderiv ℝ g y‖ ≤ quantitativeCGrad) ∧
      (∀ y ∈ Ω, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C_hess / r₀) ∧
      (∀ y ∈ Ω, |g y - g y₀| ≤ (C_hess / (2 * r₀)) * ‖y - y₀‖ ^ 2) ∧
      (∀ y ∈ Ω, frameGraphParam e g y ∈ (surfaceVarifoldMass Z).support ∩ Metric.ball p r₀) := by
  obtain ⟨U, proj, V, G, hchart, haV, _, hUU₀, hGa, hGsmooth, hGres, hTanEq, _⟩ :=
    hpatch.tangent_graph
  set a := proj p
  set y₀ := frameCoord e p
  have hImm : Injective (fderiv ℝ G a) := (hchart.regular.2.2 a haV).2.2.1
  have hTan_G : ∀ v : Plane, ⟪fderiv ℝ G a v, e 2⟫_ℝ = 0 := by
    let Q := chartSurfacePlane G a (hchart.regular.2.2 a haV).2.2.2
    have hQ : HasStrongSurfaceTangent (surfaceVarifoldMass Z).support p Q :=
      (hTanEq Q).mpr rfl
    intro v
    have hmem : fderiv ℝ G a v ∈ Submodule.span ℝ (range fun i ↦ fderiv ℝ G a (frame i)) := by
      have hv : v = v.1 • frame 0 + v.2 • frame 1 := by ext <;> simp
      rw [hv, map_add, map_smul, map_smul]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hproj : Q.val (fderiv ℝ G a v) = fderiv ℝ G a v :=
      Submodule.starProjection_eq_self_iff.mpr hmem
    rw [← hproj]
    exact hTan Q hQ (fderiv ℝ G a v)
  obtain ⟨Ω₀, φ, g, hΩ₀_open, hΩ₀_mem, hφ_mem, hmaps, _, hg_smooth,
    _, hgraph, _, hg_grad0, hClass⟩ :=
    exists_classicalShrinkerGraph_of_smooth_chart e hchart.2.1 haV hGa hGsmooth hImm hTan_G hGres
  -- Shrink `Ω₀` to a closed ball inside `Ω₀` to obtain a finite `C²` bound on `g`.
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hΩ₀_open y₀ hΩ₀_mem
  let δ₁ := δ / 2
  have hδ₁ : 0 < δ₁ := half_pos hδ
  have hcb_sub : Metric.closedBall y₀ δ₁ ⊆ Ω₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδ_sub
  have hcont_hess : ContinuousOn (fun y : Plane ↦ ‖fderiv ℝ (fderiv ℝ g) y‖)
      (Metric.closedBall y₀ δ₁) := by
    have hf1 : ContDiffOn ℝ 2 g Ω₀ := hg_smooth.of_le (by simp)
    have hf2 : ContDiffOn ℝ 1 (fderiv ℝ g) Ω₀ :=
      hf1.fderiv_of_isOpen hΩ₀_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hf3 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ g)) Ω₀ :=
      hf2.fderiv_of_isOpen hΩ₀_open (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
    convert (continuous_norm (E := Plane →L[ℝ] Plane →L[ℝ] ℝ)).comp_continuousOn
      (hf3.continuousOn.mono hcb_sub)
    rfl
  obtain ⟨y_max, _, hy_max⟩ :=
    (isCompact_closedBall y₀ δ₁).exists_isMaxOn (Metric.nonempty_closedBall.mpr hδ₁.le) hcont_hess
  let M : ℝ := max 1 (‖fderiv ℝ (fderiv ℝ g) y_max‖)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_hess : ℝ := M * r₀
  have hC_pos : 0 < C_hess := mul_pos hM_pos hr₀
  have hC_div : C_hess / r₀ = M := mul_div_cancel_right₀ M hr₀.ne'
  let ρ : ℝ := min δ₁ (min (quantitativeSigmaOfHess C_hess * r₀) (r₀ / 4))
  have hρ_pos : 0 < ρ :=
    lt_min hδ₁ (lt_min (mul_pos (quantitativeSigmaOfHess_mem_Ioo hC_pos).1 hr₀) (by linarith))
  have hρ_lt_r₀ : ρ < r₀ := by
    calc ρ ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
      _ < r₀ := by linarith
  have hρ_le_δ₁ : ρ ≤ δ₁ := min_le_left _ _
  have hρ_le_σ : ρ ≤ quantitativeSigmaOfHess C_hess * r₀ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hΩ_sub_cb : Metric.ball y₀ ρ ⊆ Metric.closedBall y₀ δ₁ :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hρ_le_δ₁)
  have hΩ_sub_Ω₀ : Metric.ball y₀ ρ ⊆ Ω₀ := hΩ_sub_cb.trans hcb_sub
  have hhess : ∀ y ∈ Metric.ball y₀ ρ, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C_hess / r₀ := by
    intro y hy
    rw [hC_div]
    exact (hy_max (hΩ_sub_cb hy)).trans (le_max_right _ _)
  have hbounds := quantitativeGraph_gradient_and_height_bounds hr₀ hC_pos hρ_le_σ
    ((hg_smooth.mono hΩ_sub_Ω₀).of_le (by simp)) hg_grad0 hhess
  have hg_y0 : frameGraphParam e g y₀ = p := by
    rw [hgraph y₀ hΩ₀_mem, hφ_mem, hGa]
  refine ⟨ρ, C_hess, g, hρ_pos, hρ_lt_r₀, hC_pos, hg_smooth.mono hΩ_sub_Ω₀, hg_y0, hg_grad0,
    ⟨(hg_smooth.mono hΩ_sub_Ω₀).of_le (by simp), fun y hy ↦ hClass.2 y (hΩ_sub_Ω₀ hy)⟩,
    fun y hy ↦ (hbounds y hy).2.1,
    hhess,
    fun y hy ↦ (hbounds y hy).2.2.2,
    fun y hy ↦ ?_⟩
  have hmem_supp : frameGraphParam e g y ∈ (surfaceVarifoldMass Z).support := by
    rw [hgraph y (hΩ_sub_Ω₀ hy)]
    exact (hchart.regular.2.2 (φ y) (hmaps (hΩ_sub_Ω₀ hy))).1.1
  have hmem_ball : frameGraphParam e g y ∈ Metric.ball p r₀ := by
    rw [Metric.mem_ball, dist_eq_norm, ← hg_y0]
    have hnorm := norm_frameGraphParam_sub_le e (hbounds y hy).2.2.1
    have hd : ‖y - y₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have : ρ ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  exact ⟨hmem_supp, hmem_ball⟩

/-- Specialization of `quantitativeGraph_of_unitSmoothShrinkerGraphAt` to every
unit-density component limit `V j` in `HasLocalUnitComponents W θ p r₀ V`. -/
public theorem HasLocalUnitComponents.quantitative_center_graph
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ}
    {τ : A → SurfacePlane E} {p : E} {r₀ : ℝ} {m : ℕ}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hc : HasLocalUnitComponents W θ p r₀ V)
    (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m)
    (e : OrthonormalBasis (Fin 3) ℝ E)
    (hTan : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass (V j)).support p Q →
        ∀ v : E, ⟪Q.val v, e 2⟫_ℝ = 0) :
    ∃ (ρ C_hess : ℝ) (g : Plane → ℝ),
      let y₀ := frameCoord e p
      let Ω := Metric.ball y₀ ρ
      0 < ρ ∧ ρ < r₀ ∧ 0 < C_hess ∧
      ContDiffOn ℝ ∞ g Ω ∧
      frameGraphParam e g y₀ = p ∧
      fderiv ℝ g y₀ = 0 ∧
      IsClassicalShrinkerGraphOn g Ω ∧
      (∀ y ∈ Ω, ‖fderiv ℝ g y‖ ≤ quantitativeCGrad) ∧
      (∀ y ∈ Ω, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C_hess / r₀) ∧
      (∀ y ∈ Ω, |g y - g y₀| ≤ (C_hess / (2 * r₀)) * ‖y - y₀‖ ^ 2) ∧
      (∀ y ∈ Ω, frameGraphParam e g y ∈ (surfaceVarifoldMass (V j)).support ∩ Metric.ball p r₀) :=
  quantitativeGraph_of_unitSmoothShrinkerGraphAt hc.1 e (hc.smooth_center_graph hg j) hTan

end LeanGeometry.Ilmanen1995

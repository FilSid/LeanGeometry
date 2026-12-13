module

public import LeanGeometry.Ilmanen1995.GaussianSquare
public import LeanGeometry.Ilmanen1995.LocalGaussianCutoff
import Mathlib.Tactic.Ring

/-! # Local Gaussian monotonicity at a material point

The cutoff multiplies the Gaussian position flux and adds the Gaussian
times its own gradient. The two mixed spatial derivatives cancel.
The remaining cutoff heat expression is nonpositive.
-/

namespace LeanGeometry.Ilmanen1995

open Huisken1990
open scoped InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The localized weight is jointly C¹ at every time before the pole. -/
public theorem contDiffAt_eckerGaussianWeight (k : ℕ) (R tRef t₀ : ℝ)
    {z : E × ℝ} (hz : z.2 < t₀) :
    ContDiffAt ℝ 1 (fun w : E × ℝ ↦
      eckerCutoff k R tRef w.1 w.2 * backwardGaussian k t₀ w.1 w.2) z := by
  have hd := sub_pos.mpr hz
  have hτ : ContDiffAt ℝ 1 (fun w : E × ℝ ↦ t₀ - w.2) z := contDiffAt_const.sub contDiffAt_snd
  have hA : ContDiffAt ℝ 1 (fun w : E × ℝ ↦ (4 * Real.pi * (t₀ - w.2)) ^ (-((k : ℝ) / 2))) z :=
    (contDiffAt_const.mul hτ).rpow_const_of_ne (by positivity)
  have hB : ContDiffAt ℝ 1 (fun w : E × ℝ ↦ Real.exp (-‖w.1‖ ^ 2 / (4 * (t₀ - w.2)))) z :=
    (((contDiffAt_fst.norm_sq ℝ).neg).div (contDiffAt_const.mul hτ) (by positivity)).exp
  exact (contDiff_eckerCutoff_spacetime k R tRef).contDiffAt.mul (hA.mul hB)

/-- The flux of the Gaussian weighted by the moving cutoff, evaluated in
spatial coordinates centered at the pole. -/
@[expose] public noncomputable def eckerGaussianFlux
    (k : ℕ) (R tRef t₀ t : ℝ) (x : E) : E :=
  eckerCutoff k R tRef x t • ((backwardGaussian k t₀ x t / (2 * (t₀ - t))) • x) +
    backwardGaussian k t₀ x t • eckerCutoffGradient k R tRef x t

/-- The localized flux is spatially C¹, as needed for first variation. -/
public theorem contDiff_eckerGaussianFlux (k : ℕ) (R tRef t₀ t : ℝ) :
    ContDiff ℝ 1 (eckerGaussianFlux k R tRef t₀ t : E → E) := by
  let ρ := fun z : E ↦ backwardGaussian k t₀ z t
  have hρ : ContDiff ℝ 1 ρ := by
    unfold ρ backwardGaussian
    exact contDiff_const.mul ((contDiff_id.norm_sq ℝ).neg.div_const _).exp
  have hQ : ContDiff ℝ 1 (fun z : E ↦ (ρ z / (2 * (t₀ - t))) • z) :=
    (hρ.div_const _).smul contDiff_id
  exact ((contDiff_eckerCutoff k R tRef t).smul hQ).add
    (hρ.smul (contDiff_eckerCutoffGradient k R tRef t))

/-- At or after the reference time the flux vanishes outside the spatial
radius, so its pullback has compact support on proper immersion slices. -/
public theorem eckerGaussianFlux_eq_zero_of_radius_le (k : ℕ)
    {R tRef t₀ t : ℝ} {x : E} (hR : 0 ≤ R) (ht : tRef ≤ t) (hx : R ≤ ‖x‖) :
    eckerGaussianFlux k R tRef t₀ t x = 0 := by
  obtain ⟨hφ, hG⟩ := eckerCutoff_and_gradient_eq_zero_of_radius_le k hR ht hx
  simp [eckerGaussianFlux, hφ, hG]

/-- The mixed tangential terms in the divergence of the localized Gaussian
flux cancel because the Gaussian gradient is minus the position flux. -/
public theorem frameTangentialDivergence_eckerGaussianFlux {k : ℕ}
    (b : Fin k → E) (R tRef t₀ t : ℝ) (x H : E) :
    let ρ := backwardGaussian k t₀ x t
    let Q := fun z : E ↦ (backwardGaussian k t₀ z t / (2 * (t₀ - t))) • z
    let Y : E → E := eckerGaussianFlux k R tRef t₀ t
    frameTangentialDivergence b Y x + ⟪Y x, H⟫_ℝ =
      eckerCutoff k R tRef x t * (frameTangentialDivergence b Q x + ⟪Q x, H⟫_ℝ) +
        ρ * eckerCutoffLaplacian R tRef b H x t := by
  dsimp only
  let ρ : E → ℝ := fun z ↦ backwardGaussian k t₀ z t
  let d := 2 * (t₀ - t)
  let Q : E → E := fun z ↦ (ρ z / d) • z
  let φ : E → ℝ := fun z ↦ eckerCutoff k R tRef z t
  let G : E → E := fun z ↦ eckerCutoffGradient k R tRef z t
  let Y : E → E := eckerGaussianFlux k R tRef t₀ t
  have hρ : HasFDerivAt ρ ((-ρ x / d) • innerSL ℝ x) x :=
    hasFDerivAt_backwardGaussian_space k t₀ t x
  have hφ : HasFDerivAt φ (innerSL ℝ (G x)) x := hasFDerivAt_eckerCutoff k R tRef t x
  have hG : DifferentiableAt ℝ G x := differentiableAt_eckerCutoffGradient k R tRef t x
  have hQ : DifferentiableAt ℝ Q x := by
    convert ((hρ.const_mul d⁻¹).smul (hasFDerivAt_id x)).differentiableAt using 1
    funext z
    simp [Q, div_eq_inv_mul]
  have hY := ((hφ.smul hQ.hasFDerivAt).add (hρ.smul hG.hasFDerivAt)).fderiv
  change fderiv ℝ Y x = _ at hY
  have hPair (v : E) : ⟪v, fderiv ℝ Y x v⟫_ℝ =
      φ x * ⟪v, fderiv ℝ Q x v⟫_ℝ + ρ x * ⟪v, fderiv ℝ G x v⟫_ℝ := by
    rw [hY]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_add_right, real_inner_smul_right, smul_eq_mul]
    rw [show Q x = (ρ x / d) • x from rfl, real_inner_smul_right, real_inner_comm (G x) v,
      real_inner_comm v x]
    ring
  change frameTangentialDivergence b Y x + ⟪Y x, H⟫_ℝ =
    φ x * (frameTangentialDivergence b Q x + ⟪Q x, H⟫_ℝ) +
      ρ x * eckerCutoffLaplacian R tRef b H x t
  have hYapply : Y x = φ x • Q x + ρ x • G x := rfl
  simp only [hYapply, inner_add_left, real_inner_smul_left]
  unfold frameTangentialDivergence eckerCutoffLaplacian
  simp_rw [hPair]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change _ = φ x * _ + ρ x * ((∑ i, ⟪b i, fderiv ℝ G x (b i)⟫_ℝ) + ⟪G x, H⟫_ℝ)
  ring

variable [FiniteDimensional ℝ E]

/-- The local Gaussian derivative with the exact cutoff heat remainder.
The normal shrinker defect and the tangential divergence are separated. -/
public theorem hasDerivAt_eckerCutoff_mul_backwardGaussian_mul_area_codim {k : ℕ}
    (L : Submodule ℝ E) (b : OrthonormalBasis (Fin k) ℝ L)
    (y : E) (R tRef : ℝ) {t₀ t : ℝ} (ht : t < t₀) {F : ℝ → E} {H : E}
    (hF : HasDerivAt F H t) (hH : H ∈ Lᗮ) {J : ℝ → ℝ}
    (hJ : HasDerivAt J (-(‖H‖ ^ 2) * J t) t) :
    let x := F t - y
    let ρ := backwardGaussian k t₀ x t
    let φ := eckerCutoff k R tRef x t
    let Y : E → E := eckerGaussianFlux k R tRef t₀ t
    let v : Fin k → E := fun i ↦ (b i : E)
    let Hdef := H + (2 * (t₀ - t))⁻¹ • Lᗮ.starProjection x
    let heat := deriv (fun u ↦ eckerCutoff k R tRef (F u - y) u) t -
      eckerCutoffLaplacian R tRef v H x t
    HasDerivAt
      (fun u ↦ eckerCutoff k R tRef (F u - y) u * (backwardGaussian k t₀ (F u - y) u * J u))
      (J t * (frameTangentialDivergence v Y x + ⟪Y x, H⟫_ℝ - φ * ρ * ‖Hdef‖ ^ 2 +
        ρ * heat)) t := by
  dsimp only
  have hφ := hasDerivAt_eckerCutoff_path k R tRef (hF.sub_const y)
  have hρ := hasDerivAt_backwardGaussian_mul_area_codim L b y ht hF hH hJ
  apply (hφ.mul hρ).congr_deriv
  rw [hφ.deriv, frameTangentialDivergence_eckerGaussianFlux]
  ring

/-- Pointwise local Gaussian differential inequality. On a slice whose
first variation of the flux is zero, the surviving term is the negative
cutoff-weighted normal shrinker defect. -/
public theorem deriv_eckerCutoff_mul_backwardGaussian_mul_area_le {k : ℕ}
    (L : Submodule ℝ E) (b : OrthonormalBasis (Fin k) ℝ L)
    (y : E) (R tRef : ℝ) {t₀ t : ℝ} (ht : t < t₀) {F : ℝ → E} {H : E}
    (hF : HasDerivAt F H t) (hH : H ∈ Lᗮ) {J : ℝ → ℝ}
    (hJ : HasDerivAt J (-(‖H‖ ^ 2) * J t) t) (hJ₀ : 0 ≤ J t) :
    let x := F t - y
    let ρ := backwardGaussian k t₀ x t
    let φ := eckerCutoff k R tRef x t
    let Y : E → E := eckerGaussianFlux k R tRef t₀ t
    deriv
      (fun u ↦ eckerCutoff k R tRef (F u - y) u * (backwardGaussian k t₀ (F u - y) u * J u)) t ≤
      J t * (frameTangentialDivergence (fun i ↦ (b i : E)) Y x + ⟪Y x, H⟫_ℝ -
        φ * ρ * ‖H + (2 * (t₀ - t))⁻¹ • Lᗮ.starProjection x‖ ^ 2) := by
  dsimp only
  rw [(hasDerivAt_eckerCutoff_mul_backwardGaussian_mul_area_codim L b y R tRef ht hF hH hJ).deriv]
  have hv : Orthonormal ℝ (fun i ↦ (b i : E)) :=
    b.orthonormal.comp_linearIsometry L.subtypeₗᵢ
  have hHeat := deriv_eckerCutoff_le_eckerCutoffLaplacian R tRef (hF.sub_const y) _ hv
  exact mul_le_mul_of_nonneg_left (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (backwardGaussian_pos k ht _).le (sub_nonpos.mpr hHeat))) hJ₀

end LeanGeometry.Ilmanen1995

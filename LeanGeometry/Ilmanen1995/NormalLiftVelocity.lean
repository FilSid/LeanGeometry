module

public import LeanGeometry.Ilmanen1995.ImmersedImageTangentCone
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Velocity of a normal lift and positivity of the squared radial speed -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Manifold InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Material

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [FiniteDimensional ℝ E]

/-- A velocity along a continuous material path lies in the native tangent
plane. Pass the local tangent-cone inequality to the limit of secants. -/
private theorem tangentPlane_deriv_position
    (X : ProperImmersedSurfaceSlice M E) {c : ℝ → M} {t : ℝ}
    (hc : ContinuousAt c t) (hg : DifferentiableAt ℝ (X.position ∘ c) t) :
    (X.tangentPlane (c t)).val (deriv (X.position ∘ c) t) = deriv (X.position ∘ c) t := by
  let P := (X.tangentPlane (c t)).val
  let g := X.position ∘ c
  have hmem (ε : ℝ) (hε : 0 < ε) : ‖deriv g t - P (deriv g t)‖ ≤ ε * ‖deriv g t‖ := by
    obtain ⟨W, hW, hx, hcone⟩ := X.exists_local_native_tangent_cone (c t) hε
    have hclosed : IsClosed {v : E | ‖v - P v‖ ≤ ε * ‖v‖} :=
      isClosed_le (continuous_id.sub P.continuous).norm (continuous_const.mul continuous_norm)
    apply hclosed.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt)
    filter_upwards [(hc.mono_left nhdsWithin_le_nhds).eventually (hW.eventually_mem hx)] with s hs
    change ‖slope g t s - P (slope g t s)‖ ≤ ε * ‖slope g t s‖
    rw [slope_def_module, map_smul, ← smul_sub, norm_smul, norm_smul, mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (hcone (c s) hs) (norm_nonneg _)
  have hlim : Tendsto (fun ε ↦ ε * ‖deriv g t‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hl : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hl.mul_const ‖deriv g t‖
  have hzero : ‖deriv g t - P (deriv g t)‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using hmem ε hε)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (hzero.antisymm (norm_nonneg _)))).symm

/-- For a local lift through `A`, closeness of its derivative to the native
tangent projection controls the error in the ambient velocity. -/
public theorem velocity_error_of_retraction
    (X : ProperImmersedSurfaceSlice M E) (hX : ContMDiff IP 𝓘(ℝ, E) ∞ X.position)
    {c : ℝ → M} {t : ℝ} {A : E → E} {f : ℝ → E} {ρ : ℝ}
    (hc : ContMDiffAt IR IP ∞ c t)
    (hA : DifferentiableAt ℝ A (X.position (c t)))
    (heq : A ∘ X.position ∘ c =ᶠ[𝓝 t] f)
    (hclose : ‖fderiv ℝ A (X.position (c t)) - (X.tangentPlane (c t)).val‖ ≤ ρ)
    (hρ : 0 ≤ ρ) (hhalf : ρ ≤ 1 / 2) :
    DifferentiableAt ℝ (X.position ∘ c) t ∧
      ‖deriv (X.position ∘ c) t - deriv f t‖ ≤ (2 * ρ) * ‖deriv f t‖ := by
  let g := X.position ∘ c
  have hg : DifferentiableAt ℝ g t :=
    ((hX (c t)).comp t hc).contDiffAt.differentiableAt (by simp)
  have hfix := tangentPlane_deriv_position X hc.continuousAt hg
  have hder : deriv f t = fderiv ℝ A (g t) (deriv g t) :=
    ((hA.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt).congr_of_eventuallyEq heq.symm).deriv
  have hdiff : ‖deriv g t - deriv f t‖ ≤ ρ * ‖deriv g t‖ := by
    have h := ((fderiv ℝ A (g t) - (X.tangentPlane (c t)).val).le_opNorm (deriv g t)).trans
      (mul_le_mul_of_nonneg_right hclose (norm_nonneg _))
    rw [sub_apply, ← hder, hfix, norm_sub_rev] at h
    exact h
  have hspeed : ‖deriv g t‖ ≤ 2 * ‖deriv f t‖ := by
    linarith [norm_sub_norm_le (deriv g t) (deriv f t),
      mul_le_mul_of_nonneg_right hhalf (norm_nonneg (deriv g t))]
  exact ⟨hg, hdiff.trans ((mul_le_mul_of_nonneg_left hspeed hρ).trans_eq (by ring))⟩

end Material

/-- Positive squared-distance speed persists when both the position and
velocity errors are small compared to a unit reference speed. -/
public theorem deriv_dist_sq_pos_of_velocity_error
    {f g : ℝ → E} {t : ℝ} {q : E} {R C ζ ρ : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hR : ‖f t - q‖ ≤ R) (hC : ‖deriv f t‖ ≤ C)
    (hpos : dist (g t) (f t) < ζ)
    (hvel : ‖deriv g t - deriv f t‖ ≤ (2 * ρ) * ‖deriv f t‖)
    (hρ : 0 ≤ ρ) (hhalf : ρ ≤ 1 / 2) (hsmall : 4 * (ζ + R * ρ) * C < 1)
    (hone : deriv (fun s ↦ dist (f s) q ^ 2) t = 1) :
    0 < deriv (fun s ↦ dist (g s) q ^ 2) t := by
  have hR' := (norm_nonneg _).trans hR
  have hζ := dist_nonneg.trans hpos.le
  have hvel' := hvel.trans (mul_le_mul_of_nonneg_left hC (mul_nonneg (by norm_num) hρ))
  have hspeed : ‖deriv g t‖ ≤ 2 * C := by
    linarith [norm_sub_norm_le (deriv g t) (deriv f t),
      mul_le_mul_of_nonneg_right hhalf (norm_nonneg (deriv f t))]
  have h₁ := (abs_real_inner_le_norm (g t - f t) (deriv g t)).trans
    (mul_le_mul (by rw [← dist_eq_norm]; exact hpos.le) hspeed (norm_nonneg _) hζ)
  have h₂ := (abs_real_inner_le_norm (f t - q) (deriv g t - deriv f t)).trans
    (mul_le_mul hR hvel' (norm_nonneg _) hR')
  simp only [dist_eq_norm] at hone ⊢
  rw [(hf.hasDerivAt.sub_const q).norm_sq.deriv] at hone
  rw [(hg.hasDerivAt.sub_const q).norm_sq.deriv]
  have he : ⟪g t - q, deriv g t⟫_ℝ = ⟪f t - q, deriv f t⟫_ℝ +
      ⟪g t - f t, deriv g t⟫_ℝ + ⟪f t - q, deriv g t - deriv f t⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  linarith only [he, hone, (abs_le.mp h₁).1, (abs_le.mp h₂).1, hsmall]

end LeanGeometry.Ilmanen1995

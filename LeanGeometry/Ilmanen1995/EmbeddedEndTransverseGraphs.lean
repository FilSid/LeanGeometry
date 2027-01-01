module

public import LeanGeometry.Ilmanen1995.EmbeddedEndPlaneIntersection
import all LeanGeometry.Ilmanen1995.LocalWeakShrinkerGraphs
import all LeanGeometry.Ilmanen1995.AffineHeightMeanValue
import all LeanGeometry.Ilmanen1995.CoveringMaterialCut
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import all LeanGeometry.Ilmanen1995.ComponentAreaBalance
import all LeanGeometry.Ilmanen1995.EmbeddedMaterialPart
import all LeanGeometry.Ilmanen1995.UnitComponentLimits
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # End Annuli Closure Infrastructure, Part 5 (Ilmanen 1995, Theorem 2)

Provides verified zero-sorry closure lemmas toward unconditional Theorem 2
(`unconditional_hasEmbeddedPuncturedDecomposition` and
`unconditional_embedded_blowup_smooth_everywhere`):

1. **3D transverse graph intersection (`exists_transverse_graph_intersection_3d`)**:
   In `dim E = 3`, any two continuous graphs over distinct 2-planes `L₁ ≠ L₂`
   passing sufficiently close to a common center `p` must intersect inside
   `ball p R`, proved directly by the 1D Intermediate Value Theorem along a
   unit vector in `L₁` orthogonal to `L₁ ⊓ L₂`.
2. **Height-estimate to normal-tilt conversion (`orthogonal_of_height_holder_bound`,
   `normal_tilt_le_of_height_estimate`)**:
   Uses `SurfaceHeight.height_estimate_on` to convert a small height bound
   `|⟪v, x - y⟫_ℝ| ≤ b * r` on a unit-density weak static shrinker disk into a
   quantitative normal tilt bound `∃ sgn ∈ {±1}, ‖v - sgn • ν_y‖ ≤ 128 * b` and
   operator bound `‖Q_y.val x - P_v.val x‖ ≤ 256 * b * ‖x‖` at any point `y`
   admitting a strong tangent plane `Q_y`.
3. **Radial non-criticality (`radial_projection_lower_of_tilt_and_height`)**:
   Turns pointwise tilt flatness and height flatness into a uniform lower bound
   `(1 / 2) * ‖z - q‖ < ‖P_z.val (z - q)‖`.
4. **Retraction connectedness (`isConnected_of_retraction`)**:
   If a subset `S ⊆ A` of a connected set `A` is a continuous retract of `A`,
   then `S` is connected.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

section TransverseIntersection3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In `dim E = 3`, two distinct 2-planes `L₁ ≠ L₂` with unit normals
`ν₁ ∈ L₁ᗮ`, `ν₂ ∈ L₂ᗮ` admit a unit vector `e₁ ∈ L₁` with `⟪e₁, ν₂⟫_ℝ > 0`. -/
public theorem exists_unit_mem_plane_pos_inner_normal
    (hdim : Module.finrank ℝ E = 3)
    {L₁ L₂ : Submodule ℝ E}
    (hL₁ : Module.finrank ℝ L₁ = 2) (hL₂ : Module.finrank ℝ L₂ = 2)
    (hne : L₁ ≠ L₂)
    {ν₁ ν₂ : E} (hν₁_orth : ν₁ ∈ L₁ᗮ) (hν₁_norm : ‖ν₁‖ = 1)
    (hν₂_orth : ν₂ ∈ L₂ᗮ) (hν₂_norm : ‖ν₂‖ = 1) :
    ∃ e₁ : E, e₁ ∈ L₁ ∧ ‖e₁‖ = 1 ∧ 0 < ⟪e₁, ν₂⟫_ℝ := by
  by_contra hno
  push Not at hno
  have hzero : ∀ w ∈ L₁, ⟪w, ν₂⟫_ℝ = 0 := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : E := ‖w‖⁻¹ • w
      have hu_mem : u ∈ L₁ := Submodule.smul_mem L₁ _ hw
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hle : ⟪u, ν₂⟫_ℝ ≤ 0 := hno u hu_mem hu_norm
      have hge : 0 ≤ ⟪u, ν₂⟫_ℝ := by
        have hneg := hno (-u) (Submodule.neg_mem L₁ hu_mem) (by simpa [norm_neg] using hu_norm)
        rw [inner_neg_left] at hneg
        linarith
      have hu0 : ⟪u, ν₂⟫_ℝ = 0 := le_antisymm hle hge
      rw [show w = ‖w‖ • u by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul],
        real_inner_smul_left, hu0, mul_zero]
  have hν₂_in_L₁perp : ν₂ ∈ L₁ᗮ := (Submodule.mem_orthogonal L₁ ν₂).mpr hzero
  have hν₁_ne : ν₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at hν₁_norm; norm_num at hν₁_norm
  have hν₂_ne : ν₂ ≠ 0 := by intro h0; rw [h0, norm_zero] at hν₂_norm; norm_num at hν₂_norm
  have hL₁_orth_dim : Module.finrank ℝ L₁ᗮ = 1 := by
    have := L₁.finrank_add_finrank_orthogonal; omega
  have hL₂_orth_dim : Module.finrank ℝ L₂ᗮ = 1 := by
    have := L₂.finrank_add_finrank_orthogonal; omega
  have hspan₁ : Submodule.span ℝ {ν₁} = L₁ᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (by rw [Submodule.span_le, singleton_subset_iff]; exact hν₁_orth)
      (by rw [finrank_span_singleton hν₁_ne, hL₁_orth_dim])
  have hspan₂ : Submodule.span ℝ {ν₂} = L₂ᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (by rw [Submodule.span_le, singleton_subset_iff]; exact hν₂_orth)
      (by rw [finrank_span_singleton hν₂_ne, hL₂_orth_dim])
  have horth_eq : L₂ᗮ = L₁ᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (by rw [← hspan₂, Submodule.span_le, singleton_subset_iff]; exact hν₂_in_L₁perp)
      (by rw [hL₂_orth_dim, hL₁_orth_dim])
  have hL_eq : L₁ = L₂ := by
    have := congrArg (fun K : Submodule ℝ E ↦ Kᗮ) horth_eq
    simpa [Submodule.orthogonal_orthogonal] using this.symm
  exact hne hL_eq

/-- **3D transverse graph intersection via 1D Intermediate Value Theorem**:
In `dim E = 3`, let `L₁ ≠ L₂` be distinct 2-planes with unit normals
`ν₁ ∈ L₁ᗮ`, `ν₂ ∈ L₂ᗮ`, and let `e₁ ∈ L₁` be a unit vector with
`α := ⟪e₁, ν₂⟫_ℝ > 0`. If continuous functions `u₁ : L₁ → ℝ` and `u₂ : L₂ → ℝ`
satisfy `|u₁ x| ≤ (α / 8) * R` on `closedBall 0 R` and
`|u₂ y| ≤ (α / 8) * R` on `closedBall 0 R`, then the two graphs over `L₁` and
`L₂` centered at `p` intersect at some point `z_* ∈ ball p R`. -/
public theorem exists_transverse_graph_intersection_3d
    (hdim : Module.finrank ℝ E = 3)
    {L₁ L₂ : Submodule ℝ E}
    (hL₂ : Module.finrank ℝ L₂ = 2)
    {ν₁ ν₂ e₁ : E}
    (hν₂_orth : ν₂ ∈ L₂ᗮ) (hν₁_norm : ‖ν₁‖ = 1) (hν₂_norm : ‖ν₂‖ = 1)
    (he₁_mem : e₁ ∈ L₁) (he₁_norm : ‖e₁‖ = 1)
    (hα_pos : 0 < ⟪e₁, ν₂⟫_ℝ)
    {p : E} {R : ℝ} (hR : 0 < R)
    {u₁ : L₁ → ℝ} {u₂ : L₂ → ℝ}
    (hu₁_cont : ContinuousOn u₁ (closedBall (0 : L₁) R))
    (hu₂_cont : ContinuousOn u₂ (closedBall (0 : L₂) R))
    (hu₁_bd : ∀ x ∈ closedBall (0 : L₁) R, |u₁ x| ≤ (⟪e₁, ν₂⟫_ℝ / 8) * R)
    (hu₂_bd : ∀ y ∈ closedBall (0 : L₂) R, |u₂ y| ≤ (⟪e₁, ν₂⟫_ℝ / 8) * R) :
    ∃ (x₁ : L₁) (x₂ : L₂),
      x₁ ∈ closedBall (0 : L₁) (R / 2) ∧
      x₂ ∈ ball (0 : L₂) R ∧
      p + (x₁ : E) + u₁ x₁ • ν₁ ∈ ball p R ∧
      p + (x₁ : E) + u₁ x₁ • ν₁ = p + (x₂ : E) + u₂ x₂ • ν₂ := by
  let α : ℝ := ⟪e₁, ν₂⟫_ℝ
  have hα_le_one : α ≤ 1 := by
    calc α = ⟪e₁, ν₂⟫_ℝ := rfl
      _ ≤ |⟪e₁, ν₂⟫_ℝ| := le_abs_self _
      _ ≤ ‖e₁‖ * ‖ν₂‖ := abs_real_inner_le_norm e₁ ν₂
      _ = 1 := by rw [he₁_norm, hν₂_norm, mul_one]
  let xcurve : ℝ → L₁ := fun t ↦ ⟨t • e₁, Submodule.smul_mem L₁ t he₁_mem⟩
  let zcurve : ℝ → E := fun t ↦ p + (xcurve t : E) + u₁ (xcurve t) • ν₁
  let ycurve : ℝ → L₂ := fun t ↦ ⟨L₂.starProjection (zcurve t - p), L₂.starProjection_apply_mem _⟩
  let f : ℝ → ℝ := fun t ↦ ⟪zcurve t - p, ν₂⟫_ℝ - u₂ (ycurve t)
  have hx_mem : ∀ t ∈ Icc (-(R / 2)) (R / 2), xcurve t ∈ closedBall (0 : L₁) (R / 2) := by
    intro t ht
    rw [mem_closedBall, dist_zero_right]
    change ‖t • e₁‖ ≤ R / 2
    rw [norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
    exact abs_le.mpr ht
  have hx_mem_R : ∀ t ∈ Icc (-(R / 2)) (R / 2), xcurve t ∈ closedBall (0 : L₁) R :=
    fun t ht ↦ closedBall_subset_closedBall (by linarith) (hx_mem t ht)
  have hz_norm_lt : ∀ t ∈ Icc (-(R / 2)) (R / 2), ‖zcurve t - p‖ < R := by
    intro t ht
    have heq : zcurve t - p = t • e₁ + u₁ (xcurve t) • ν₁ := by
      dsimp [zcurve, xcurve]; abel
    rw [heq]
    have h1 : ‖t • e₁‖ ≤ R / 2 := by
      rw [norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
      exact abs_le.mpr ht
    have h2 : ‖u₁ (xcurve t) • ν₁‖ ≤ (α / 8) * R := by
      rw [norm_smul, Real.norm_eq_abs, hν₁_norm, mul_one]
      exact hu₁_bd (xcurve t) (hx_mem_R t ht)
    calc ‖t • e₁ + u₁ (xcurve t) • ν₁‖
        ≤ ‖t • e₁‖ + ‖u₁ (xcurve t) • ν₁‖ := norm_add_le _ _
      _ ≤ R / 2 + (α / 8) * R := add_le_add h1 h2
      _ < R := by nlinarith
  have hy_mem_ball : ∀ t ∈ Icc (-(R / 2)) (R / 2), ycurve t ∈ ball (0 : L₂) R := by
    intro t ht
    rw [mem_ball, dist_zero_right]
    change ‖L₂.starProjection (zcurve t - p)‖ < R
    exact (L₂.norm_starProjection_apply_le (zcurve t - p)).trans_lt (hz_norm_lt t ht)
  have hx_cont : Continuous xcurve :=
    (continuous_id.smul continuous_const).subtype_mk _
  have hu₁_c : ContinuousOn (fun t ↦ u₁ (xcurve t)) (Icc (-(R / 2)) (R / 2)) :=
    hu₁_cont.comp hx_cont.continuousOn hx_mem_R
  have hz_cont : ContinuousOn (fun t ↦ zcurve t - p) (Icc (-(R / 2)) (R / 2)) := by
    have : (fun t ↦ zcurve t - p) = fun t ↦ t • e₁ + u₁ (xcurve t) • ν₁ := by
      ext t; dsimp [zcurve, xcurve]; abel
    rw [this]
    exact (continuous_id.smul continuous_const).continuousOn.add (hu₁_c.smul continuousOn_const)
  have hy_cont : ContinuousOn ycurve (Icc (-(R / 2)) (R / 2)) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      (L₂.starProjection.continuous.comp_continuousOn hz_cont)
  have hf_cont : ContinuousOn f (Icc (-(R / 2)) (R / 2)) :=
    (hz_cont.inner continuousOn_const).sub
      (hu₂_cont.comp hy_cont fun t ht ↦ ball_subset_closedBall (hy_mem_ball t ht))
  have hinner_eval : ∀ t, ⟪zcurve t - p, ν₂⟫_ℝ = α * t + u₁ (xcurve t) * ⟪ν₁, ν₂⟫_ℝ := by
    intro t
    have heq : zcurve t - p = t • e₁ + u₁ (xcurve t) • ν₁ := by
      dsimp [zcurve, xcurve]; abel
    rw [heq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have hν_inner_le : |⟪ν₁, ν₂⟫_ℝ| ≤ 1 := by
    calc |⟪ν₁, ν₂⟫_ℝ| ≤ ‖ν₁‖ * ‖ν₂‖ := abs_real_inner_le_norm ν₁ ν₂
      _ = 1 := by rw [hν₁_norm, hν₂_norm, mul_one]
  have hlo : f (-(R / 2)) ≤ 0 := by
    have hmem : -(R / 2) ∈ Icc (-(R / 2)) (R / 2) := ⟨le_rfl, by linarith⟩
    have h1 : |u₁ (xcurve (-(R / 2))) * ⟪ν₁, ν₂⟫_ℝ| ≤ (α / 8) * R := by
      rw [abs_mul]
      calc |u₁ (xcurve (-(R / 2)))| * |⟪ν₁, ν₂⟫_ℝ|
          ≤ ((α / 8) * R) * 1 :=
            mul_le_mul (hu₁_bd _ (hx_mem_R _ hmem)) hν_inner_le (abs_nonneg _) (by positivity)
        _ = (α / 8) * R := mul_one _
    have h2 : |u₂ (ycurve (-(R / 2)))| ≤ (α / 8) * R :=
      hu₂_bd _ (ball_subset_closedBall (hy_mem_ball _ hmem))
    dsimp [f]
    rw [hinner_eval]
    have h1' := (abs_le.mp h1).2
    have h2' := (abs_le.mp h2).1
    nlinarith
  have hhi : 0 ≤ f (R / 2) := by
    have hmem : R / 2 ∈ Icc (-(R / 2)) (R / 2) := ⟨by linarith, le_rfl⟩
    have h1 : |u₁ (xcurve (R / 2)) * ⟪ν₁, ν₂⟫_ℝ| ≤ (α / 8) * R := by
      rw [abs_mul]
      calc |u₁ (xcurve (R / 2))| * |⟪ν₁, ν₂⟫_ℝ|
          ≤ ((α / 8) * R) * 1 :=
            mul_le_mul (hu₁_bd _ (hx_mem_R _ hmem)) hν_inner_le (abs_nonneg _) (by positivity)
        _ = (α / 8) * R := mul_one _
    have h2 : |u₂ (ycurve (R / 2))| ≤ (α / 8) * R :=
      hu₂_bd _ (ball_subset_closedBall (hy_mem_ball _ hmem))
    dsimp [f]
    rw [hinner_eval]
    have h1' := (abs_le.mp h1).1
    have h2' := (abs_le.mp h2).2
    nlinarith
  have hzero_mem : (0 : ℝ) ∈ Icc (f (-(R / 2))) (f (R / 2)) := ⟨hlo, hhi⟩
  obtain ⟨t_star, ht_star, hft⟩ := intermediate_value_Icc (by linarith : -(R / 2) ≤ R / 2) hf_cont hzero_mem
  have hinner_eq : ⟪zcurve t_star - p, ν₂⟫_ℝ = u₂ (ycurve t_star) := sub_eq_zero.mp hft
  refine ⟨xcurve t_star, ycurve t_star, hx_mem t_star ht_star, hy_mem_ball t_star ht_star, ?_, ?_⟩
  · simpa [mem_ball, dist_eq_norm] using hz_norm_lt t_star ht_star
  · have hdecomp := orthogonal_decomp_of_surfacePlane_normal hdim hL₂ hν₂_orth hν₂_norm
      (zcurve t_star - p)
    rw [hinner_eq] at hdecomp
    have hsum : p + (zcurve t_star - p) = p + (ycurve t_star : E) + u₂ (ycurve t_star) • ν₂ := by
      rw [add_assoc, ← hdecomp]
    simpa [zcurve] using hsum

end TransverseIntersection3D

section HeightToTilt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If a vector `w : E` satisfies a superlinear `O(‖x - y‖^(3/2))` inner-product
bound on `S ∩ ball y ρ` and `u : E` is approached by secant vectors
`(t n)⁻¹ • (x n - y)` with `x n ∈ S` and `t n → 0⁺`, then `⟪w, u⟫_ℝ = 0`. -/
public theorem orthogonal_of_height_holder_bound
    {S : Set E} {y w u : E} {C_h ρ : ℝ} (hρ : 0 < ρ)
    (hbound : ∀ x ∈ S ∩ ball y ρ,
      |⟪w, x - y⟫_ℝ| ≤ C_h * Real.sqrt ‖x - y‖ * ‖x - y‖)
    (hcone : ∃ (x : ℕ → E) (t : ℕ → ℝ),
      (∀ n, x n ∈ S) ∧ (∀ n, 0 < t n) ∧
      Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (t n)⁻¹ • (x n - y)) atTop (𝓝 u)) :
    ⟪w, u⟫_ℝ = 0 := by
  obtain ⟨x, t, hxS, ht_pos, ht_zero, hdir⟩ := hcone
  have hxd : Tendsto (fun n ↦ ‖x n - y‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ t n * ‖(t n)⁻¹ • (x n - y)‖) atTop (𝓝 (0 * ‖u‖)) :=
      ht_zero.mul hdir.norm
    simp only [zero_mul] at h1
    refine h1.congr fun n ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le),
      ← mul_assoc, mul_inv_cancel₀ (ht_pos n).ne', one_mul]
  have hball_ev : ∀ᶠ n in atTop, x n ∈ ball y ρ := by
    filter_upwards [hxd.eventually (gt_mem_nhds hρ)] with n hn
    simpa [mem_ball, dist_eq_norm] using hn
  have hlhs : Tendsto (fun n ↦ |⟪w, (t n)⁻¹ • (x n - y)⟫_ℝ|) atTop (𝓝 |⟪w, u⟫_ℝ|) :=
    (tendsto_const_nhds.inner hdir).abs
  have hrhs : Tendsto (fun n ↦ C_h * Real.sqrt ‖x n - y‖ * ‖(t n)⁻¹ • (x n - y)‖)
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun n ↦ Real.sqrt ‖x n - y‖) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hxd
      rw [Real.sqrt_zero] at h
      exact h
    simpa only [mul_zero, zero_mul] using (hsq.const_mul C_h).mul hdir.norm
  have hle_ev : ∀ᶠ n in atTop,
      |⟪w, (t n)⁻¹ • (x n - y)⟫_ℝ| ≤ C_h * Real.sqrt ‖x n - y‖ * ‖(t n)⁻¹ • (x n - y)‖ := by
    filter_upwards [hball_ev] with n hn
    have hb := hbound (x n) ⟨hxS n, hn⟩
    rw [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr (ht_pos n))]
    have hscale : (t n)⁻¹ * (C_h * Real.sqrt ‖x n - y‖ * ‖x n - y‖) =
        C_h * Real.sqrt ‖x n - y‖ * ‖(t n)⁻¹ • (x n - y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le)]
      ring
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (ht_pos n).le)).trans_eq hscale
  exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto hlhs hrhs hle_ev)

/-- **Quantitative normal tilt bound from `SurfaceHeight.height_estimate_on`**:
In `dim E = 3`, if a weak static shrinker satisfies the disk hypotheses of
`SurfaceHeight.height_estimate_on` at `y` with unit normal `v` and parameter
`b ∈ (0, 1 / 256]`, and every vector `u ∈ L_y` is approached by secants from
`spt ‖V‖` at `y`, then for any unit normal `ν_y ∈ L_yᗮ` there is a sign
`sgn ∈ {1, -1}` with `‖v - sgn • ν_y‖ ≤ 128 * b`. -/
private theorem normal_tilt_le_of_height_estimate
    (hdim : Module.finrank ℝ E = 3)
    {V : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E}
    (h : IsWeakStaticSurfaceShrinkerOn V U₀)
    {c δ H r s b : ℝ} {y : E}
    (h0 : SurfaceHeight.Disk V c δ H y r) (hSub : closedBall y r ⊆ U₀)
    (hw : ∀ z ∈ (surfaceVarifoldMass V).support, z ∈ ball y r →
      SurfaceHeight.Disk V c δ H z r)
    (hs : 0 < s) (hs' : s ≤ 1 / 8192) (hδ : δ ≤ s ^ 3 / 32)
    (hb : 0 < b) (hb' : b ≤ 1 / 256) (hdr : H * r ≤ s ^ 3 * b / 32)
    {v : E} (hv : ‖v‖ = 1)
    (ha : ∀ x ∈ (surfaceVarifoldMass V).support, x ∈ ball y r →
      |⟪v, x - y⟫_ℝ| ≤ b * r)
    {L_y : Submodule ℝ E}
    (hL_y : Module.finrank ℝ L_y = 2)
    {ν_y : E} (hν_orth : ν_y ∈ L_yᗮ) (hν_norm : ‖ν_y‖ = 1)
    (hcone : ∀ u ∈ L_y, ∃ (x : ℕ → E) (t : ℕ → ℝ),
      (∀ n, x n ∈ (surfaceVarifoldMass V).support) ∧ (∀ n, 0 < t n) ∧
      Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (t n)⁻¹ • (x n - y)) atTop (𝓝 u)) :
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ‖v - sgn • ν_y‖ ≤ 128 * b := by
  obtain ⟨w, hvw, hholder⟩ :=
    SurfaceHeight.height_estimate_on h h0 hSub hw hs hs' hδ hb (by linarith) hdr hv.le ha
  have hw_orth_L : w ∈ L_yᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm]
    exact orthogonal_of_height_holder_bound (half_pos h0.radius)
      (fun x hx ↦ hholder x hx.1 hx.2) (hcone u hu)
  have hν_ne : ν_y ≠ 0 := by intro h0; rw [h0, norm_zero] at hν_norm; norm_num at hν_norm
  have horth_dim : Module.finrank ℝ L_yᗮ = 1 := by
    have := L_y.finrank_add_finrank_orthogonal; omega
  have hspan : Submodule.span ℝ {ν_y} = L_yᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (by rw [Submodule.span_le, singleton_subset_iff]; exact hν_orth)
      (by rw [finrank_span_singleton hν_ne, horth_dim])
  have hw_span : w ∈ Submodule.span ℝ {ν_y} := by rw [hspan]; exact hw_orth_L
  obtain ⟨c_w, hcw⟩ := Submodule.mem_span_singleton.mp hw_span
  have hnorm_w_eq : ‖w‖ = |c_w| := by
    rw [← hcw, norm_smul, Real.norm_eq_abs, hν_norm, mul_one]
  have hnorm_w_diff : |‖w‖ - 1| ≤ 64 * b := by
    rw [← hv]
    exact (abs_norm_sub_norm_le w v).trans (by rwa [norm_sub_rev])
  have hcw_ne : c_w ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hnorm_w_eq
    have := (abs_le.mp hnorm_w_diff).1
    linarith
  let sgn : ℝ := if 0 ≤ c_w then 1 else -1
  have hsgn : sgn = 1 ∨ sgn = -1 := by
    dsimp [sgn]; split_ifs <;> simp
  have hc_sub : |c_w - sgn| ≤ 64 * b := by
    dsimp [sgn]
    split_ifs with hpos
    · simpa [hnorm_w_eq, abs_of_nonneg hpos] using hnorm_w_diff
    · have hneg : c_w < 0 := lt_of_not_ge hpos
      have : |c_w - (-1)| = |‖w‖ - 1| := by
        rw [hnorm_w_eq, abs_of_neg hneg]
        have : c_w - (-1) = -((-c_w) - 1) := by ring
        rw [this, abs_neg]
      rw [this]
      exact hnorm_w_diff
  refine ⟨sgn, hsgn, ?_⟩
  calc ‖v - sgn • ν_y‖
      = ‖(v - w) + (w - sgn • ν_y)‖ := by congr 1; abel
    _ ≤ ‖v - w‖ + ‖w - sgn • ν_y‖ := norm_add_le _ _
    _ = ‖v - w‖ + |c_w - sgn| := by
          rw [← hcw, ← sub_smul, norm_smul, Real.norm_eq_abs, hν_norm, mul_one]
    _ ≤ 64 * b + 64 * b := add_le_add hvw hc_sub
    _ = 128 * b := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- Converts a normal-vector tilt bound `‖v - sgn • ν_y‖ ≤ ε` (`sgn = ±1`) between
unit normals of 2-planes `L_v, L_y` in `dim E = 3` into the projection operator bound
`‖Q_y.val x - P_v.val x‖ ≤ 2 * ε * ‖x‖` (and hence `‖Q_y.val - P_v.val‖ ≤ 2 * ε`). -/
public theorem operator_tilt_le_of_normal_tilt
    (hdim : Module.finrank ℝ E = 3)
    {P_v Q_y : SurfacePlane E} {L_v L_y : Submodule ℝ E}
    (hL_v : Module.finrank ℝ L_v = 2) (hL_y : Module.finrank ℝ L_y = 2)
    (hP_v : L_v.starProjection = P_v.val) (hQ_y : L_y.starProjection = Q_y.val)
    {v ν_y : E} (hv_orth : v ∈ L_vᗮ) (hv_norm : ‖v‖ = 1)
    (hν_orth : ν_y ∈ L_yᗮ) (hν_norm : ‖ν_y‖ = 1)
    {sgn ε : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hdiff : ‖v - sgn • ν_y‖ ≤ ε) :
    ∀ x : E, ‖Q_y.val x - P_v.val x‖ ≤ 2 * ε * ‖x‖ := by
  intro x
  have hdv := orthogonal_decomp_of_surfacePlane_normal hdim hL_v hv_orth hv_norm x
  have hdy := orthogonal_decomp_of_surfacePlane_normal hdim hL_y hν_orth hν_norm x
  have hsub : Q_y.val x - P_v.val x = ⟪x, v⟫_ℝ • v - ⟪x, ν_y⟫_ℝ • ν_y := by
    rw [← hQ_y, ← hP_v]
    have h1 : L_v.starProjection x = x - ⟪x, v⟫_ℝ • v := eq_sub_of_add_eq hdv.symm
    have h2 : L_y.starProjection x = x - ⟪x, ν_y⟫_ℝ • ν_y := eq_sub_of_add_eq hdy.symm
    rw [h1, h2]; abel
  let w := sgn • ν_y
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]; rw [norm_smul, Real.norm_eq_abs, hν_norm, mul_one]
    rcases hsgn with rfl | rfl <;> norm_num
  have hinner_eq : ⟪x, ν_y⟫_ℝ • ν_y = ⟪x, w⟫_ℝ • w := by
    dsimp [w]; rw [real_inner_smul_right, smul_smul]
    rcases hsgn with rfl | rfl <;> ring_nf
  rw [hsub, hinner_eq]
  have hsplit : ⟪x, v⟫_ℝ • v - ⟪x, w⟫_ℝ • w =
      ⟪x, v - w⟫_ℝ • v + ⟪x, w⟫_ℝ • (v - w) := by
    rw [inner_sub_right, sub_smul, smul_sub]; abel
  rw [hsplit]
  have h1 : ‖⟪x, v - w⟫_ℝ • v‖ ≤ ε * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
    calc |⟪x, v - w⟫_ℝ| ≤ ‖x‖ * ‖v - w‖ := abs_real_inner_le_norm x (v - w)
      _ ≤ ‖x‖ * ε := mul_le_mul_of_nonneg_left hdiff (norm_nonneg x)
      _ = ε * ‖x‖ := mul_comm _ _
  have h2 : ‖⟪x, w⟫_ℝ • (v - w)‖ ≤ ε * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪x, w⟫_ℝ| * ‖v - w‖
        ≤ (‖x‖ * ‖w‖) * ε :=
          mul_le_mul (abs_real_inner_le_norm x w) hdiff (norm_nonneg _)
            (mul_nonneg (norm_nonneg x) (norm_nonneg w))
      _ = ε * ‖x‖ := by rw [hw_norm, mul_one, mul_comm]
  calc ‖⟪x, v - w⟫_ℝ • v + ⟪x, w⟫_ℝ • (v - w)‖
      ≤ ‖⟪x, v - w⟫_ℝ • v‖ + ‖⟪x, w⟫_ℝ • (v - w)‖ := norm_add_le _ _
    _ ≤ ε * ‖x‖ + ε * ‖x‖ := add_le_add h1 h2
    _ = 2 * ε * ‖x‖ := by ring

end HeightToTilt

section MacroBallHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For any measure `Λ` finite on `ball q r₁` (`0 < r₁`) and any positive sequence
`r n → 0⁺`, the punctured-ball mass `Λ (ball q (2 * r n) \ {q})` tends to `0`. -/
public theorem tendsto_measure_punctured_ball_zero
    {Λ : Measure E} {q : E} {r₁ : ℝ} (hr₁ : 0 < r₁) (hfin : Λ (ball q r₁) ≠ ⊤)
    {r : ℕ → ℝ} (_hr : ∀ n, 0 < r n) (hzero : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ Λ (ball q (2 * r n) \ {q})) atTop (𝓝 0) := by
  have hmono : Antitone (fun k : ℕ ↦ ball q (r₁ / ((k : ℝ) + 1)) \ {q}) := by
    intro a b hab x ⟨hxb, hxq⟩
    refine ⟨ball_subset_ball ?_ hxb, hxq⟩
    gcongr
  have hfin0 : Λ (ball q (r₁ / (((0 : ℕ) : ℝ) + 1)) \ {q}) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin (measure_mono ?_)
    intro x ⟨hx, _⟩; simpa using hx
  have hinter_empty : (⋂ k : ℕ, ball q (r₁ / ((k : ℝ) + 1)) \ {q}) = ∅ := by
    ext x; simp only [mem_iInter, Set.mem_sdiff, mem_ball, mem_singleton_iff, mem_empty_iff_false,
      iff_false, not_forall]
    by_cases hxq : x = q
    · exact ⟨0, fun h ↦ h.2 hxq⟩
    · have hpos : 0 < dist x q := dist_pos.mpr hxq
      have ht : Tendsto (fun k : ℕ ↦ r₁ / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (tendsto_const_div_atTop_nhds_zero_nat r₁).comp (tendsto_add_atTop_nat 1)
      obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
      exact ⟨k, fun h ↦ not_lt_of_ge hk.le h.1⟩
  have ht_k : Tendsto (fun k : ℕ ↦ Λ (ball q (r₁ / ((k : ℝ) + 1)) \ {q})) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop
      (fun k : ℕ ↦ (isOpen_ball.sdiff isClosed_singleton).measurableSet.nullMeasurableSet)
      hmono ⟨0, hfin0⟩
    rwa [hinter_empty, measure_empty] at this
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le bot_le,
    fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := (ht_k.eventually (gt_mem_nhds hε)).exists
  have hsmall := hzero.eventually (gt_mem_nhds (show 0 < r₁ / (2 * ((k : ℝ) + 1)) by positivity))
  filter_upwards [hsmall] with n hn
  refine lt_of_le_of_lt (measure_mono ?_) hk
  intro x ⟨hxb, hxq⟩
  refine ⟨ball_subset_ball ?_ hxb, hxq⟩
  have hbound : 2 * r n < r₁ / ((k : ℝ) + 1) := by
    calc 2 * r n < 2 * (r₁ / (2 * ((k : ℝ) + 1))) := by linarith
      _ = r₁ / ((k : ℝ) + 1) := by field_simp
  exact hbound.le

/-- Given a finite sum of marked 2-planes `∑ Q ∈ F, (n_Q Q : ℝ≥0∞) • Q.markedArea`
and a point `x₀ : E`, there exists `a₀ ∈ (0, 1 / 16)` such that on `ball x₀ s` for every
`s ∈ (0, 4 * a₀)`, the mass equals `m₀ * π * s²` where
`m₀ = ∑ Q ∈ F.filter (fun Q ↦ Q.val x₀ = x₀), n_Q Q`. -/
public theorem exists_ball_mass_of_plane_sum_inter
    {F : Finset (SurfacePlane E)} {n_Q : SurfacePlane E → ℕ} {x₀ : E}
    [DecidablePred fun Q : SurfacePlane E ↦ Q.val x₀ = x₀] :
    let F₀ := F.filter (fun Q ↦ Q.val x₀ = x₀)
    let m₀ := ∑ Q ∈ F₀, n_Q Q
    ∃ a₀ ∈ Ioo (0 : ℝ) (1 / 16),
      ∀ s ∈ Ioo (0 : ℝ) (4 * a₀),
        surfaceVarifoldMass (∑ Q ∈ F, (n_Q Q : ℝ≥0∞) • Q.markedArea) (ball x₀ s) =
          ENNReal.ofReal ((m₀ : ℝ) * Real.pi * s ^ 2) := by
  classical
  intro F₀ m₀
  let F_out := F.filter (fun Q ↦ ¬ (Q.val x₀ = x₀))
  have hpos_out : ∀ Q ∈ F_out, 0 < ‖x₀ - Q.val x₀‖ := by
    intro Q hQ
    have hne : Q.val x₀ ≠ x₀ := (Finset.mem_filter.mp hQ).2
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  obtain ⟨a₀, ⟨ha₀_pos, ha₀_lt⟩, ha₀_sep⟩ :
      ∃ a₀ ∈ Ioo (0 : ℝ) (1 / 16), ∀ Q ∈ F_out, 4 * a₀ < ‖x₀ - Q.val x₀‖ := by
    by_cases hne : F_out.Nonempty
    · let d_min := F_out.inf' hne (fun Q ↦ ‖x₀ - Q.val x₀‖)
      have hd_pos : 0 < d_min := (Finset.lt_inf'_iff hne).mpr hpos_out
      let a₀ := min (1 / 32 : ℝ) (d_min / 8)
      refine ⟨a₀, ⟨lt_min (by norm_num) (by positivity),
        (min_le_left _ _).trans_lt (by norm_num)⟩, fun Q hQ ↦ ?_⟩
      have hle : d_min ≤ ‖x₀ - Q.val x₀‖ := Finset.inf'_le _ hQ
      have ha_le : a₀ ≤ d_min / 8 := min_le_right _ _
      linarith
    · exact ⟨1 / 32, ⟨by norm_num, by norm_num⟩,
        fun Q hQ ↦ (hne ⟨Q, hQ⟩).elim⟩
  refine ⟨a₀, ⟨ha₀_pos, ha₀_lt⟩, fun s hs ↦ ?_⟩
  rw [surfaceVarifoldMass, Measure.map_apply measurable_fst isOpen_ball.measurableSet, sum_apply]
  have hterm_out : ∀ Q ∈ F_out,
      ((n_Q Q : ℝ≥0∞) • Q.markedArea) (Prod.fst ⁻¹' ball x₀ s) = 0 := by
    intro Q hQ
    have hf : Measurable (fun y : E ↦ (y, Q)) := measurable_id.prodMk measurable_const
    rw [smul_apply, smul_eq_mul, SurfacePlane.markedArea,
      Measure.map_apply hf (isOpen_ball.measurableSet.preimage measurable_fst)]
    have hpre : (fun y : E ↦ (y, Q)) ⁻¹' (Prod.fst ⁻¹' ball x₀ s) = ball x₀ s := rfl
    rw [hpre, SurfacePlane.area, Measure.restrict_apply isOpen_ball.measurableSet]
    have hemp : ball x₀ s ∩ {y : E | Q.val y = y} = ∅ := by
      ext y; simp only [mem_inter_iff, mem_ball, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hyb, hyQ⟩
      obtain ⟨L, _, hLP⟩ := Q.property
      have hyL : y ∈ L := by rw [← Submodule.starProjection_eq_self_iff, hLP]; exact hyQ
      have hdist_le : ‖x₀ - Q.val x₀‖ ≤ ‖x₀ - y‖ := by
        rw [← hLP]
        have heq : x₀ - L.starProjection x₀ = Lᗮ.starProjection (x₀ - y) := by
          have hy0 : Lᗮ.starProjection y = 0 := by
            have hsum := L.starProjection_add_starProjection_orthogonal y
            rw [Submodule.starProjection_eq_self_iff.mpr hyL] at hsum
            simpa using congrArg (fun z ↦ z - y) hsum
          have h1 : x₀ - L.starProjection x₀ = Lᗮ.starProjection x₀ :=
            sub_eq_of_eq_add' (L.starProjection_add_starProjection_orthogonal x₀).symm
          rw [h1, map_sub, hy0, sub_zero]
        rw [heq]
        exact Lᗮ.norm_starProjection_apply_le _
      have hy_dist : ‖x₀ - y‖ < s := by
        rw [← dist_eq_norm, dist_comm]; exact hyb
      have hsep := ha₀_sep Q hQ
      linarith [hs.2]
    rw [hemp, measure_empty, mul_zero]
  have hterm_in : ∀ Q ∈ F₀,
      ((n_Q Q : ℝ≥0∞) • Q.markedArea) (Prod.fst ⁻¹' ball x₀ s) =
        (n_Q Q : ℝ≥0∞) * ENNReal.ofReal (Real.pi * s ^ 2) := by
    intro Q hQ
    have hfix : Q.val x₀ = x₀ := (Finset.mem_filter.mp hQ).2
    have hf : Measurable (fun y : E ↦ (y, Q)) := measurable_id.prodMk measurable_const
    rw [smul_apply, smul_eq_mul, SurfacePlane.markedArea,
      Measure.map_apply hf (isOpen_ball.measurableSet.preimage measurable_fst)]
    have hpre : (fun y : E ↦ (y, Q)) ⁻¹' (Prod.fst ⁻¹' ball x₀ s) = ball x₀ s := rfl
    rw [hpre]
    have hball_eq : Q.area (ball x₀ s) = Q.area (ball 0 s) := by
      have hadd_m : Measurable (fun y : E ↦ y + x₀) := (continuous_id.add continuous_const).measurable
      have hmap : Measure.map (fun y : E ↦ y + x₀) Q.area = Q.area := by
        ext B hB
        rw [Measure.map_apply hadd_m hB, SurfacePlane.area,
          Measure.restrict_apply (hadd_m hB), Measure.restrict_apply hB]
        have hpreB : (fun y : E ↦ y + x₀) ⁻¹' B ∩ {y : E | Q.val y = y} =
            (fun y : E ↦ y + x₀) ⁻¹' (B ∩ {y : E | Q.val y = y}) := by
          ext y; simp [map_add, hfix]
        rw [hpreB]
        exact (Measure.map_apply hadd_m
          (hB.inter (isClosed_eq Q.val.continuous continuous_id).measurableSet)).symm.trans
          (by rw [Measure.IsAddRightInvariant.map_add_right_eq_self]; rfl)
      have : Q.area (ball x₀ s) = Measure.map (fun y : E ↦ y + x₀) Q.area (ball x₀ s) :=
        congrFun (congrArg DFunLike.coe hmap.symm) _
      rw [this, Measure.map_apply hadd_m isOpen_ball.measurableSet]
      congr 1; ext y; simp [mem_ball, dist_eq_norm]
    rw [hball_eq, Q.area_ball hs.1.le]
  have hsplit : ∑ Q ∈ F, ((n_Q Q : ℝ≥0∞) • Q.markedArea) (Prod.fst ⁻¹' ball x₀ s) =
      ∑ Q ∈ F₀, ((n_Q Q : ℝ≥0∞) • Q.markedArea) (Prod.fst ⁻¹' ball x₀ s) +
      ∑ Q ∈ F_out, ((n_Q Q : ℝ≥0∞) • Q.markedArea) (Prod.fst ⁻¹' ball x₀ s) :=
    (Finset.sum_filter_add_sum_filter_not F (fun Q ↦ Q.val x₀ = x₀) _).symm
  rw [hsplit, Finset.sum_eq_zero hterm_out, add_zero, Finset.sum_congr rfl hterm_in,
    ← Finset.sum_mul, show (∑ Q ∈ F₀, (n_Q Q : ℝ≥0∞)) = (m₀ : ℝ≥0∞) by simp [m₀],
    ← ENNReal.ofReal_natCast m₀, ← ENNReal.ofReal_mul (Nat.cast_nonneg m₀), mul_assoc]

end MacroBallHelpers

section RadialAndRetraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Radial non-criticality from pointwise tilt and height flatness**:
If `‖P_z.val x - P₀.val x‖ ≤ ε₁ * ‖x‖` and `‖(z - q) - P₀.val (z - q)‖ ≤ ε₂ * ‖z - q‖`
with `ε₁ + ε₂ < 1 / 2` and `z ≠ q`, then `(1 / 2) * ‖z - q‖ < ‖P_z.val (z - q)‖`. -/
public theorem radial_projection_lower_of_tilt_and_height
    {P_z P₀ : SurfacePlane E} {z q : E} (hzq : z ≠ q)
    {ε₁ ε₂ : ℝ} (hsum : ε₁ + ε₂ < 1 / 2)
    (htilt : ‖P_z.val (z - q) - P₀.val (z - q)‖ ≤ ε₁ * ‖z - q‖)
    (hheight : ‖(z - q) - P₀.val (z - q)‖ ≤ ε₂ * ‖z - q‖) :
    (1 / 2 : ℝ) * ‖z - q‖ < ‖P_z.val (z - q)‖ := by
  have hnorm_pos : 0 < ‖z - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzq)
  have htri : ‖z - q‖ ≤ ‖P_z.val (z - q)‖ + ‖P_z.val (z - q) - P₀.val (z - q)‖ +
      ‖(z - q) - P₀.val (z - q)‖ := by
    calc ‖z - q‖
        = ‖P_z.val (z - q) - (P_z.val (z - q) - P₀.val (z - q)) +
            ((z - q) - P₀.val (z - q))‖ := by congr 1; abel
      _ ≤ ‖P_z.val (z - q) - (P_z.val (z - q) - P₀.val (z - q))‖ +
            ‖(z - q) - P₀.val (z - q)‖ := norm_add_le _ _
      _ ≤ ‖P_z.val (z - q)‖ + ‖P_z.val (z - q) - P₀.val (z - q)‖ +
            ‖(z - q) - P₀.val (z - q)‖ := add_le_add (norm_sub_le _ _) le_rfl
  nlinarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `S ⊆ A` is a continuous retract of a connected set `A`, then `S` is
connected. -/
public theorem isConnected_of_retraction
    {A S : Set E} (hA : IsConnected A) (hSA : S ⊆ A)
    {R : A → S} (hR_cont : Continuous R)
    (hR_fix : ∀ x : S, R ⟨x.1, hSA x.2⟩ = x) :
    IsConnected S := by
  have hImg : (Subtype.val ∘ R) '' (univ : Set A) = S := by
    ext z
    constructor
    · rintro ⟨a, _, rfl⟩
      exact (R a).property
    · intro hz
      refine ⟨⟨z, hSA hz⟩, mem_univ _, ?_⟩
      exact congrArg Subtype.val (hR_fix ⟨z, hz⟩)
  rw [← hImg]
  have _ : ConnectedSpace A := isConnected_iff_connectedSpace.mp hA
  exact isConnected_univ.image (Subtype.val ∘ R) (continuous_subtype_val.comp hR_cont).continuousOn

end RadialAndRetraction

section PlaneDiffConflict

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In `dim E = 3`, for two 2-planes `L₁, L₂` with orthogonal projections `P₁, P₂`
and unit normal `ν₂ ∈ L₂ᗮ`, if `e₁ ∈ L₁` has `‖e₁‖ = 1` and `⟪e₁, ν₂⟫_ℝ > 0`,
then `‖P₁.val e₁ - P₂.val e₁‖ = ⟪e₁, ν₂⟫_ℝ`. -/
public theorem norm_plane_diff_eq_of_pos_inner_normal
    (hdim : Module.finrank ℝ E = 3)
    {P₁ P₂ : SurfacePlane E} {L₁ L₂ : Submodule ℝ E}
    (hL₂ : Module.finrank ℝ L₂ = 2)
    (hP₁ : L₁.starProjection = P₁.val) (hP₂ : L₂.starProjection = P₂.val)
    {ν₂ e₁ : E} (hν₂_orth : ν₂ ∈ L₂ᗮ) (hν₂_norm : ‖ν₂‖ = 1)
    (he₁_mem : e₁ ∈ L₁) (hα_pos : 0 < ⟪e₁, ν₂⟫_ℝ) :
    ‖P₁.val e₁ - P₂.val e₁‖ = ⟪e₁, ν₂⟫_ℝ := by
  have hd₂ := orthogonal_decomp_of_surfacePlane_normal hdim hL₂ hν₂_orth hν₂_norm e₁
  have h1 : P₁.val e₁ = e₁ := by
    rw [← hP₁]; exact Submodule.starProjection_eq_self_iff.mpr he₁_mem
  have h2 : e₁ - P₂.val e₁ = ⟪e₁, ν₂⟫_ℝ • ν₂ := by
    rw [← hP₂]; exact sub_eq_of_eq_add' hd₂
  rw [h1, h2, norm_smul, Real.norm_of_nonneg hα_pos.le, hν₂_norm, mul_one]

/-- Purely algebraic contradiction: no single 2-plane `Q_z` can be within
operator tilt `ε < ⟪e₁, ν₂⟫_ℝ / 2` of two distinct 2-planes `P₁ ≠ P₂`. -/
public theorem false_of_two_operator_tilt_bounds
    (hdim : Module.finrank ℝ E = 3)
    {Q_z P₁ P₂ : SurfacePlane E} {L₁ L₂ : Submodule ℝ E}
    (_hL₁ : Module.finrank ℝ L₁ = 2) (hL₂ : Module.finrank ℝ L₂ = 2)
    (hP₁ : L₁.starProjection = P₁.val) (hP₂ : L₂.starProjection = P₂.val)
    (_hne : L₁ ≠ L₂)
    {ν₁ ν₂ : E} (_hν₁_orth : ν₁ ∈ L₁ᗮ) (_hν₁_norm : ‖ν₁‖ = 1)
    (hν₂_orth : ν₂ ∈ L₂ᗮ) (hν₂_norm : ‖ν₂‖ = 1)
    {e₁ : E} (he₁_mem : e₁ ∈ L₁) (he₁_norm : ‖e₁‖ = 1)
    (hα_pos : 0 < ⟪e₁, ν₂⟫_ℝ)
    {ε : ℝ} (hε : 2 * ε < ⟪e₁, ν₂⟫_ℝ)
    (ht₁ : ∀ x : E, ‖Q_z.val x - P₁.val x‖ ≤ ε * ‖x‖)
    (ht₂ : ∀ x : E, ‖Q_z.val x - P₂.val x‖ ≤ ε * ‖x‖) : False := by
  have hdiff := norm_plane_diff_eq_of_pos_inner_normal hdim hL₂ hP₁ hP₂ hν₂_orth hν₂_norm
    he₁_mem hα_pos
  have htri : ‖P₁.val e₁ - P₂.val e₁‖ ≤
      ‖Q_z.val e₁ - P₁.val e₁‖ + ‖Q_z.val e₁ - P₂.val e₁‖ := by
    calc ‖P₁.val e₁ - P₂.val e₁‖
        = ‖(Q_z.val e₁ - P₂.val e₁) - (Q_z.val e₁ - P₁.val e₁)‖ := by congr 1; abel
      _ ≤ ‖Q_z.val e₁ - P₂.val e₁‖ + ‖Q_z.val e₁ - P₁.val e₁‖ := norm_sub_le _ _
      _ = ‖Q_z.val e₁ - P₁.val e₁‖ + ‖Q_z.val e₁ - P₂.val e₁‖ := add_comm _ _
  have h1 := ht₁ e₁; rw [he₁_norm, mul_one] at h1
  have h2 := ht₂ e₁; rw [he₁_norm, mul_one] at h2
  linarith

/-- Combines `normal_tilt_le_of_height_estimate`, `operator_tilt_le_of_normal_tilt`,
and `false_of_two_operator_tilt_bounds`: two subvarifolds `V₁ ≤ W` and `V₂ ≤ W`
meeting at a strong tangent point `z_* ∈ supp ‖W‖` cannot both satisfy a small
height estimate relative to distinct 2-planes `L₁ ≠ L₂` with `512 * b < ⟪e₁, ν₂⟫_ℝ`. -/
private theorem false_of_two_height_estimates_at_regular_point
    [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E = 3)
    {V₁ V₂ : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E}
    {c δ H r b : ℝ} {z : E}
    {Q_z P₁ P₂ : SurfacePlane E} {L_z L₁ L₂ : Submodule ℝ E}
    (hL_z : Module.finrank ℝ L_z = 2) (hL_z_proj : L_z.starProjection = Q_z.val)
    (hL₁ : Module.finrank ℝ L₁ = 2) (hL₂ : Module.finrank ℝ L₂ = 2)
    (hP₁ : L₁.starProjection = P₁.val) (hP₂ : L₂.starProjection = P₂.val)
    (hne : L₁ ≠ L₂)
    {ν₁ ν₂ : E} (hν₁_orth : ν₁ ∈ L₁ᗮ) (hν₁_norm : ‖ν₁‖ = 1)
    (hν₂_orth : ν₂ ∈ L₂ᗮ) (hν₂_norm : ‖ν₂‖ = 1)
    {e₁ : E} (he₁_mem : e₁ ∈ L₁) (he₁_norm : ‖e₁‖ = 1)
    (hα_pos : 0 < ⟪e₁, ν₂⟫_ℝ)
    (hb_small : 512 * b < ⟪e₁, ν₂⟫_ℝ)
    (hcone₁ : ∀ u ∈ L_z, ∃ (x : ℕ → E) (t : ℕ → ℝ),
      (∀ n, x n ∈ (surfaceVarifoldMass V₁).support) ∧ (∀ n, 0 < t n) ∧
      Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (t n)⁻¹ • (x n - z)) atTop (𝓝 u))
    (hcone₂ : ∀ u ∈ L_z, ∃ (x : ℕ → E) (t : ℕ → ℝ),
      (∀ n, x n ∈ (surfaceVarifoldMass V₂).support) ∧ (∀ n, 0 < t n) ∧
      Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (t n)⁻¹ • (x n - z)) atTop (𝓝 u))
    (hW₁ : IsWeakStaticSurfaceShrinkerOn V₁ U₀)
    (hW₂ : IsWeakStaticSurfaceShrinkerOn V₂ U₀)
    (h0₁ : SurfaceHeight.Disk V₁ c δ H z r)
    (h0₂ : SurfaceHeight.Disk V₂ c δ H z r)
    (hSub : closedBall z r ⊆ U₀)
    (hw₁ : ∀ w ∈ (surfaceVarifoldMass V₁).support, w ∈ ball z r →
      SurfaceHeight.Disk V₁ c δ H w r)
    (hw₂ : ∀ w ∈ (surfaceVarifoldMass V₂).support, w ∈ ball z r →
      SurfaceHeight.Disk V₂ c δ H w r)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 8192)
    (hδ : δ ≤ s ^ 3 / 32) (hb : 0 < b) (hb' : b ≤ 1 / 256)
    (hdr : H * r ≤ s ^ 3 * b / 32)
    (ha₁ : ∀ x ∈ (surfaceVarifoldMass V₁).support, x ∈ ball z r → |⟪ν₁, x - z⟫_ℝ| ≤ b * r)
    (ha₂ : ∀ x ∈ (surfaceVarifoldMass V₂).support, x ∈ ball z r → |⟪ν₂, x - z⟫_ℝ| ≤ b * r) :
    False := by
  have hQ_z_orth : ∃ ν_z : E, ν_z ∈ L_zᗮ ∧ ‖ν_z‖ = 1 := by
    have horth_dim : Module.finrank ℝ L_zᗮ = 1 := by
      have := L_z.finrank_add_finrank_orthogonal; omega
    have hnt : L_zᗮ ≠ ⊥ := by intro hb0; rw [hb0, finrank_bot] at horth_dim; omega
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnt
    have hnp : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    refine ⟨‖w‖⁻¹ • w, Submodule.smul_mem _ _ hw_mem, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnp.le), inv_mul_cancel₀ hnp.ne']
  obtain ⟨ν_z, hνz_orth, hνz_norm⟩ := hQ_z_orth
  obtain ⟨sgn₁, hsgn₁, hd₁⟩ := normal_tilt_le_of_height_estimate hdim hW₁ h0₁ hSub hw₁
    hs hs' hδ hb hb' hdr hν₁_norm ha₁ hL_z hνz_orth hνz_norm hcone₁
  obtain ⟨sgn₂, hsgn₂, hd₂⟩ := normal_tilt_le_of_height_estimate hdim hW₂ h0₂ hSub hw₂
    hs hs' hδ hb hb' hdr hν₂_norm ha₂ hL_z hνz_orth hνz_norm hcone₂
  have ht₁ := operator_tilt_le_of_normal_tilt hdim hL₁ hL_z hP₁ hL_z_proj
    hν₁_orth hν₁_norm hνz_orth hνz_norm hsgn₁ hd₁
  have ht₂ := operator_tilt_le_of_normal_tilt hdim hL₂ hL_z hP₂ hL_z_proj
    hν₂_orth hν₂_norm hνz_orth hνz_norm hsgn₂ hd₂
  exact false_of_two_operator_tilt_bounds hdim hL₁ hL₂ hP₁ hP₂ hne
    hν₁_orth hν₁_norm hν₂_orth hν₂_norm he₁_mem he₁_norm hα_pos
    (by linarith) ht₁ ht₂

end PlaneDiffConflict

section MacroUnitComponents

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Contrapositive of `measure_compact_ge_of_vague_tendsto_frequently`:
if `μ K < C` for a compact set `K`, then eventually `μ_i K < C`. -/
private theorem eventually_measure_compact_lt_of_vague_tendsto
    {μs : ℕ → Measure E} [∀ i, IsFiniteMeasureOnCompacts (μs i)]
    {μ : Measure E} [μ.Regular]
    (hconv : VagueMeasureTendsto μs atTop μ)
    {K : Set E} (hK : IsCompact K) {C : ℝ≥0∞} (hlt : μ K < C) :
    ∀ᶠ i in atTop, μs i K < C := by
  by_contra hnot
  have hfreq : ∃ᶠ i in atTop, C ≤ μs i K := by
    rw [Filter.frequently_atTop]
    simpa [Filter.not_eventually, not_lt] using hnot
  have hge := measure_compact_ge_of_vague_tendsto_frequently hconv hK hfreq
  exact not_lt_of_ge hge hlt

/-- Contrapositive of `measure_open_le_of_vague_tendsto`:
if `C < μ U` for an open set `U`, then eventually `C < μ_i U`. -/
private theorem eventually_measure_open_gt_of_vague_tendsto'
    {μs : ℕ → Measure E} {μ : Measure E} [μ.Regular]
    (hconv : VagueMeasureTendsto μs atTop μ)
    {U : Set E} (hU : IsOpen U) {C : ℝ≥0∞} (hgt : C < μ U) :
    ∀ᶠ i in atTop, C < μs i U := by
  by_contra hnot
  have hfreq : ∃ᶠ i in atTop, μs i U ≤ C := by
    rw [Filter.frequently_atTop]
    simpa [Filter.not_eventually, not_lt] using hnot
  obtain ⟨φ, hφ, hle⟩ := extraction_of_frequently_atTop hfreq
  have hconv' : VagueMeasureTendsto (fun n ↦ μs (φ n)) atTop μ :=
    hconv.comp hφ.tendsto_atTop
  have hmu := measure_open_le_of_vague_tendsto hconv' hU (Eventually.of_forall hle)
  exact not_lt_of_ge hmu hgt

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]

/-- From macroscopic mass `m * π * s²` on `ball p s` (`s ∈ (0, 4 * a)`) and
vanishing curvature energy on `closedBall p (2 * a)`, every sufficiently large
approximating slice admits a covering material cut `t i ∈ (a, 2 * a)` of exact
component count `m`. -/
private theorem eventually_exists_covering_cut_of_macro_density
    {X : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} [W.Regular]
    {p : E} {a : ℝ} {m : ℕ}
    (ha : 0 < a) (hm : 0 < m)
    (hSmooth : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (X i).position)
    (hV : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (hCurv : Tendsto (fun i ↦ (X i).curvatureEnergyMeasure (closedBall p (2 * a))) atTop (𝓝 0))
    (hMass : ∀ s ∈ Ioo (0 : ℝ) (4 * a),
      surfaceVarifoldMass W (ball p s) = ENNReal.ofReal ((m : ℝ) * Real.pi * s ^ 2)) :
    ∀ᶠ i in atTop, ∃ r, (X i).IsCoveringMaterialCut p a r m := by
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  have hV_mass : VagueMeasureTendsto (fun i ↦ surfaceVarifoldMass (X i).varifold) atTop
      (surfaceVarifoldMass W) := hV.surfaceVarifoldMass
  let L : ℝ := 16 * ((m : ℝ) + 1)
  have hL_pos : 0 < L := by positivity
  -- Curvature energy condition: `L^3 * E_i(closedBall p (2 * a)) < π / 16`.
  have hev_E : ∀ᶠ i in atTop,
      L ^ 3 * (X i).curvatureEnergyMeasure.real (closedBall p (2 * a)) < Real.pi / 16 := by
    have hthr : 0 < Real.pi / (16 * L ^ 3) := by positivity
    have hlt := hCurv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hthr))
    filter_upwards [hlt] with i hi
    have hreal : (X i).curvatureEnergyMeasure.real (closedBall p (2 * a)) <
        Real.pi / (16 * L ^ 3) :=
      ENNReal.toReal_lt_of_lt_ofReal hi
    have hmul := mul_lt_mul_of_pos_left hreal (pow_pos hL_pos 3)
    have hrhs : L ^ 3 * (Real.pi / (16 * L ^ 3)) = Real.pi / 16 := by field_simp
    linarith
  -- Upper mass condition on `closedBall p (2 * a)`.
  have hev_U : ∀ᶠ i in atTop,
      (surfaceVarifoldMass (X i).varifold).real (closedBall p (2 * a)) <
        Real.pi * (4 * (m : ℝ) + 1 / 2) * a ^ 2 := by
    let δr : ℝ := a / (16 * ((m : ℝ) + 1))
    have hδr_pos : 0 < δr := by positivity
    have hδr_lt : 2 * a + δr < 4 * a := by
      have : δr ≤ a / 16 := by
        dsimp [δr]
        apply div_le_div_of_nonneg_left ha.le (by norm_num)
        nlinarith
      linarith
    have hbound_real : (m : ℝ) * Real.pi * (2 * a + δr) ^ 2 <
        Real.pi * (4 * (m : ℝ) + 1 / 2) * a ^ 2 := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hsq : (m : ℝ) * (2 + 1 / (16 * ((m : ℝ) + 1))) ^ 2 < 4 * (m : ℝ) + 1 / 2 := by
        have hden_pos : (0 : ℝ) < 16 * ((m : ℝ) + 1) := by positivity
        have h1 : 1 / (16 * ((m : ℝ) + 1)) ≤ 1 / 16 := by
          apply one_div_le_one_div_of_le (by norm_num)
          nlinarith
        have h2 : (m : ℝ) / (16 * ((m : ℝ) + 1)) < 1 / 16 := by
          rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 16)]
          linarith
        have hexp : (m : ℝ) * (2 + 1 / (16 * ((m : ℝ) + 1))) ^ 2 =
            4 * (m : ℝ) + 4 * ((m : ℝ) / (16 * ((m : ℝ) + 1))) +
              ((m : ℝ) / (16 * ((m : ℝ) + 1))) * (1 / (16 * ((m : ℝ) + 1))) := by
          field_simp; ring
        rw [hexp]
        have h3 : ((m : ℝ) / (16 * ((m : ℝ) + 1))) * (1 / (16 * ((m : ℝ) + 1))) ≤
            (1 / 16) * (1 / 16) := by
          apply mul_le_mul h2.le h1 (by positivity) (by norm_num)
        linarith
      have hmul := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hsq Real.pi_pos) (sq_pos_of_pos ha)
      have hlhs : Real.pi * ((m : ℝ) * (2 + 1 / (16 * ((m : ℝ) + 1))) ^ 2) * a ^ 2 =
          (m : ℝ) * Real.pi * (2 * a + δr) ^ 2 := by
        dsimp [δr]; field_simp
      linarith
    have hlt_W : surfaceVarifoldMass W (closedBall p (2 * a)) <
        ENNReal.ofReal (Real.pi * (4 * (m : ℝ) + 1 / 2) * a ^ 2) := by
      calc surfaceVarifoldMass W (closedBall p (2 * a))
          ≤ surfaceVarifoldMass W (ball p (2 * a + δr)) :=
            measure_mono (closedBall_subset_ball (by linarith))
        _ = ENNReal.ofReal ((m : ℝ) * Real.pi * (2 * a + δr) ^ 2) :=
            hMass (2 * a + δr) ⟨by positivity, hδr_lt⟩
        _ < ENNReal.ofReal (Real.pi * (4 * (m : ℝ) + 1 / 2) * a ^ 2) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hbound_real
    let _ (i : ℕ) : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (X i).varifold) :=
      let _ := (X i).isFiniteMeasureOnCompacts_varifold
      isFiniteMeasureOnCompacts_surfaceVarifoldMass (X i).varifold
    have hev_lt := eventually_measure_compact_lt_of_vague_tendsto hV_mass
      (isCompact_closedBall p (2 * a)) hlt_W
    filter_upwards [hev_lt] with i hi
    exact ENNReal.toReal_lt_of_lt_ofReal hi
  -- Uniform lower mass condition on `ball p (a * t)` for all `t ∈ [1, 2]` via a finite net!
  have hev_A : ∀ᶠ i in atTop, ∀ t ∈ Icc (1 : ℝ) 2,
      Real.pi * ((m : ℝ) - 1 / 4) * (a * t) ^ 2 <
        (surfaceVarifoldMass (X i).varifold).real (ball p (a * t)) := by
    let N : ℕ := 64 * (m + 1)
    have hN_pos : (0 : ℝ) < N := by positivity
    let pt (k : Fin (N + 1)) : ℝ := 1 + (k : ℝ) / (N : ℝ)
    have hev_pt : ∀ k : Fin (N + 1), ∀ᶠ i in atTop,
        Real.pi * ((m : ℝ) - 1 / 8) * (a * pt k) ^ 2 <
          (surfaceVarifoldMass (X i).varifold).real (ball p (a * pt k)) := by
      intro k
      have hpt_pos : 0 < pt k := by dsimp [pt]; positivity
      have hpt_le : pt k ≤ 2 := by
        dsimp [pt]
        have hk : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp k.isLt)
        have hdiv : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hk
        linarith
      have hlt_W : ENNReal.ofReal (Real.pi * ((m : ℝ) - 1 / 8) * (a * pt k) ^ 2) <
          surfaceVarifoldMass W (ball p (a * pt k)) := by
        rw [hMass (a * pt k) ⟨by positivity, by nlinarith⟩]
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        nlinarith [Real.pi_pos, sq_pos_of_pos (mul_pos ha hpt_pos)]
      have hev_gt := eventually_measure_open_gt_of_vague_tendsto' hV_mass isOpen_ball hlt_W
      filter_upwards [hev_gt] with i hi
      let _ := (X i).isFiniteMeasureOnCompacts_varifold
      have hfin_i : surfaceVarifoldMass (X i).varifold (ball p (a * pt k)) ≠ ⊤ :=
        (isFiniteMeasureOnCompacts_surfaceVarifoldMass (X i).varifold).lt_top_of_isCompact
          (isCompact_closedBall p (a * pt k)) |>.trans_le' (measure_mono ball_subset_closedBall) |>.ne
      have := ENNReal.toReal_strict_mono hfin_i hi
      rwa [ENNReal.toReal_ofReal (by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have : 0 ≤ (m : ℝ) - 1 / 8 := by linarith
        positivity)] at this
    filter_upwards [eventually_all.mpr hev_pt] with i hi t ht
    let k_nat : ℕ := Nat.floor ((t - 1) * (N : ℝ))
    have hk_le_N : k_nat ≤ N := by
      apply Nat.floor_le_of_le
      nlinarith [ht.2]
    let k : Fin (N + 1) := ⟨k_nat, Nat.lt_succ_of_le hk_le_N⟩
    have hpt_le_t : pt k ≤ t := by
      dsimp [pt, k]
      have hfl : (k_nat : ℝ) ≤ (t - 1) * (N : ℝ) := Nat.floor_le (by nlinarith [ht.1])
      have : (k_nat : ℝ) / (N : ℝ) ≤ t - 1 := (div_le_iff₀ hN_pos).mpr hfl
      linarith
    have ht_lt_pt : t < pt k + 1 / (N : ℝ) := by
      dsimp [pt, k]
      have hfl : (t - 1) * (N : ℝ) < (k_nat : ℝ) + 1 := Nat.lt_floor_add_one _
      have : t - 1 < ((k_nat : ℝ) + 1) / (N : ℝ) := (lt_div_iff₀ hN_pos).mpr hfl
      linarith [show ((k_nat : ℝ) + 1) / (N : ℝ) = (k_nat : ℝ) / (N : ℝ) + 1 / (N : ℝ) by ring]
    have hsq_le : ((m : ℝ) - 1 / 4) * t ^ 2 ≤ ((m : ℝ) - 1 / 8) * (pt k) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hpt_ge : (1 : ℝ) ≤ pt k := by dsimp [pt]; linarith [div_nonneg (Nat.cast_nonneg k.val) hN_pos.le]
      have hpt_le2 : pt k ≤ 2 := by linarith [ht.2, hpt_le_t]
      have h1N : 1 / (N : ℝ) = 1 / (64 * ((m : ℝ) + 1)) := by
        dsimp [N]; push_cast; rfl
      have hdiff : t ^ 2 - (pt k) ^ 2 ≤ 5 / (64 * ((m : ℝ) + 1)) := by
        have hstep : t - pt k ≤ 1 / (64 * ((m : ℝ) + 1)) := by linarith
        have hsum : t + pt k ≤ 5 := by linarith [ht.2, hpt_le2]
        have hprod : (t - pt k) * (t + pt k) ≤ (1 / (64 * ((m : ℝ) + 1))) * 5 :=
          mul_le_mul hstep hsum (by linarith) (by positivity)
        have hfac : t ^ 2 - (pt k) ^ 2 = (t - pt k) * (t + pt k) := by ring
        rw [hfac]
        exact hprod.trans_eq (by ring)
      have hterm : ((m : ℝ) - 1 / 4) * (5 / (64 * ((m : ℝ) + 1))) ≤ (1 / 8) * (pt k) ^ 2 := by
        have hden : (0 : ℝ) < 64 * ((m : ℝ) + 1) := by positivity
        have hfrac : ((m : ℝ) - 1 / 4) * 5 / (64 * ((m : ℝ) + 1)) ≤ 5 / 64 := by
          rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 64)]
          nlinarith
        have hfrac2 : ((m : ℝ) - 1 / 4) * (5 / (64 * ((m : ℝ) + 1))) =
            ((m : ℝ) - 1 / 4) * 5 / (64 * ((m : ℝ) + 1)) := by ring
        nlinarith [sq_nonneg (pt k - 1)]
      nlinarith
    let _ := (X i).isFiniteMeasureOnCompacts_varifold
    have hfin_t : surfaceVarifoldMass (X i).varifold (ball p (a * t)) ≠ ⊤ :=
      (isFiniteMeasureOnCompacts_surfaceVarifoldMass (X i).varifold).lt_top_of_isCompact
        (isCompact_closedBall p (a * t)) |>.trans_le' (measure_mono ball_subset_closedBall) |>.ne
    have hmono : (surfaceVarifoldMass (X i).varifold).real (ball p (a * pt k)) ≤
        (surfaceVarifoldMass (X i).varifold).real (ball p (a * t)) :=
      measureReal_mono (ball_subset_ball (by nlinarith)) hfin_t
    have hcoef : Real.pi * ((m : ℝ) - 1 / 4) * (a * t) ^ 2 ≤
        Real.pi * ((m : ℝ) - 1 / 8) * (a * pt k) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_le (sq_nonneg a)) Real.pi_pos.le
      nlinarith
    exact lt_of_le_of_lt hcoef (lt_of_lt_of_le (hi k) hmono)
  filter_upwards [hev_E, hev_U, hev_A] with i hE hU hA
  exact (X i).scaled_covering_cut p ha (hSmooth i) le_rfl
    (by simpa only [mul_comm a 2] using hE)
    (by simpa only [mul_comm a 2] using hU) hA

end MacroUnitComponents

end LeanGeometry.Ilmanen1995

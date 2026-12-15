module

public import LeanGeometry.Ilmanen1995.MaterialProjectionAreaBudget
public import LeanGeometry.Ilmanen1995.ImmersedImageTangentCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Two-sided comparison between material area and projected counts

Use the operator norm of the tangent projector difference, valid for
all ambient dimensions. After rescaling lengths, the projection does
not contract, so the area Jacobian follows from Hausdorff measure.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Projection onto a nearby plane has a lower bound on every
tangent vector. The distance is the operator norm of the difference
of the orthogonal projectors. -/
public theorem le_norm_projection_of_close {P T : Submodule ℝ E} {a : ℝ}
    (h : ‖T.starProjection - P.starProjection‖ ≤ 1 - a) (v : E) (hv : v ∈ T) :
    a * ‖v‖ ≤ ‖P.orthogonalProjectionOnto v‖ := by
  have h1 := ((T.starProjection - P.starProjection).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  rw [sub_apply,Submodule.starProjection_eq_self_iff.mpr hv] at h1
  change a * ‖v‖ ≤ ‖P.starProjection v‖
  linarith only [h1,norm_sub_norm_le v (P.starProjection v)]

/-- The intrinsic projection Jacobian is at least the square of the
lower bound on lengths. -/
public theorem sq_le_tangentProjectionJacobian_of_close {P T : Submodule ℝ E}
    (hd : Module.finrank ℝ T = 2) {a : ℝ} (ha : 0 < a)
    (h : ‖T.starProjection - P.starProjection‖ ≤ 1 - a) :
    a^2 ≤ tangentProjectionJacobian P T := by
  let : MeasurableSpace T := borel T
  let : BorelSpace T := ⟨rfl⟩
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let L := P.orthogonalProjectionOnto.toLinearMap.domRestrict T
  have hal : AntilipschitzWith 1 (a⁻¹ • L) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub,LinearMap.smul_apply,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),le_inv_mul_iff₀ ha]
    exact le_norm_projection_of_close h (u-v : T) (u-v : T).property
  let B := Metric.ball (0 : T) 1
  let μ : Measure T := μH[(Module.finrank ℝ T : ℝ)]
  have hp : 0 < μ B := Metric.isOpen_ball.measure_pos μ ⟨0,Metric.mem_ball_self zero_lt_one⟩
  have hb := hal.le_hausdorffMeasure_image
    (show (0:ℝ) ≤ (Module.finrank ℝ T : ℝ) by positivity) B
  rw [LinearMap.hausdorffMeasure_image,ENNReal.coe_one,ENNReal.one_rpow,one_mul] at hb
  have hl := (ENNReal.mul_le_mul_iff_left hp.ne' (measure_ball_ne_top (μ := μ) (x := 0)
    (r := 1))).mp ((one_mul (μ B)).le.trans hb)
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (LinearMap.normDet_nonneg _),
    LinearMap.normDet_smul,hd,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha), inv_pow,
    le_inv_mul_iff₀ (by positivity : 0 < a^2),mul_one] at hl
  exact hl

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]

omit [FiniteDimensional ℝ E] in
/-- The independent frame in a material chart gives an injective
derivative on the full parameter plane. -/
public theorem injective_position_fderiv (S : ProperImmersedSurfaceSlice M E)
    (i : ℕ) {z : Plane} (hz : z ∈ (S.charts i).target) :
    Injective (fderiv ℝ (S.position ∘ S.inverse i) z) := by
  have hBasis : (![(1, 0), (0, 1)] : Fin 2 → Plane) = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext j
    fin_cases j <;> simp
  exact LinearMap.injective_of_linearIndependent (f := (fderiv ℝ (S.position ∘ S.inverse i) z).toLinearMap)
    (by rw [hBasis, (Module.Basis.finTwoProd ℝ).span_eq]) (S.frameIndependent i z hz)

/-- On a measurable material set where the true tangent projector
differs from the fixed plane by at most 1−a, the total projected
count retains at least a² times the actual material area. -/
public theorem area_le_projected_fiber_card_of_close [BorelSpace M]
    (S : ProperImmersedSurfaceSlice M E) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ)
    {K : Set M} (hK : MeasurableSet K) {a : ℝ} (ha : 0 < a)
    (hs : ∀ x ∈ K, ‖(S.tangentPlane x).val - P.starProjection‖ ≤ 1 - a) :
    let p (x : M) := e (P.orthogonalProjectionOnto (S.position x))
    ENNReal.ofReal (a^2) * S.area K ≤ ∫⁻ y, (ENat.card ↥{x ∈ K | p x = y} : ℝ≥0∞) := by
  refine (S.lintegral_projected_fiber_card_bounds P e hK (a^2) ?_).2.1
  intro i z hz hx
  have hc := hs _ hx
  have hsrc : S.inverse i z ∈ (S.charts i).source := by
    rw [S.inverse_eq i hz]
    exact (S.charts i).map_target hz
  rw [S.tangentPlane_val_eq_chart_range_starProjection hsrc,S.inverse_eq i hz,
    (S.charts i).right_inv hz] at hc
  refine sq_le_tangentProjectionJacobian_of_close ?_ ha hc
  rw [LinearMap.finrank_range_of_inj
    (show Injective (fderiv ℝ (S.position ∘ S.inverse i) z).toLinearMap from
      S.injective_position_fderiv i hz)]
  simp [Module.finrank_prod]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.GMT.Rectifiable.TangentPlane
public import LeanGeometry.GMT.Density.Basic
import TauCeti.MeasureTheory.Measure.Vague

/-! # Density from unit-plane blow-up

First localize the rescalings to a finite measure near the point. Vague convergence
then gives convergence on relatively compact continuity sets. Apply this to the
open and closed unit balls independently, since a prelimit measure may charge spheres.
-/

namespace LeanGeometry.GMT

open Filter MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    {M : Set E} {x : E} {P : OpenGA.Grassmannian E m}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem zoom_closedBall {r : ℝ} (hr : 0 < r) (y : E) :
    r⁻¹ • (y - x) ∈ closedBall (0 : E) 1 ↔ y ∈ closedBall x r := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    inv_mul_le_iff₀ hr, mul_one, mem_closedBall, dist_eq_norm]

/-- Normalized masses converge on continuity sets inside the closed unit ball. -/
public theorem HasUnitTangentAt.tendsto_massRatio_of_null_frontier (h : HasUnitTangentAt M x P) {S : Set E}
    (hs : MeasurableSet S) (hsub : S ⊆ closedBall (0 : E) 1)
    (hb : (μHE[m].restrict (P.plane : Set E)) (frontier S) = 0) :
    Tendsto (fun r : ℝ ↦ μHE[m] (M ∩ (fun y ↦ r⁻¹ • (y - x)) ⁻¹' S) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0)
      (𝓝 ((μHE[m].restrict (P.plane : Set E)) S /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1))) := by
  let μ := (μHE[m] : Measure E).restrict M
  obtain ⟨-, ⟨s, hsx, hμ⟩, ht⟩ := h
  obtain ⟨d, hd, hdsub⟩ := Metric.mem_nhds_iff.mp hsx
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hμ.ne
  let z (r : ℝ) (y : E) := r⁻¹ • (y - x)
  have hz (r : ℝ) : Measurable (z r) := measurable_const.smul (measurable_id.sub_const x)
  let ν (r : ℝ) := ENNReal.ofReal ((r ^ m)⁻¹) • (μ.restrict s).map (z r)
  have (r : ℝ) : IsFiniteMeasure (ν r) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasureOnCompacts (μHE[m].restrict (P.plane : Set E)) := by
    rw [restrict_plane_eq_map_volume]
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.map_apply measurable_subtype_coe hK.measurableSet]
    exact (isometry_subtype_coe.isClosedEmbedding.isProperMap.isCompact_preimage hK).measure_lt_top
  have hv (φ : C_c(E, ℝ)) : Tendsto (fun r ↦ ∫ y, φ y ∂ν r)
      (𝓝[>] 0) (𝓝 (∫ y in (P.plane : Set E), φ y ∂μHE[m])) := by
    have htφ := ht φ
    rw [one_mul] at htφ
    refine htφ.congr' ?_
    obtain ⟨R, hR, hrange⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (div_pos hd hR))] with r (hr : 0 < r) (hsmall : r < d / R)
    dsimp only [ν]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      integral_map (f := ⇑φ) (hz r).aemeasurable φ.continuous.aestronglyMeasurable,
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)]
    intro y hy
    by_contra hne
    have hyR := hrange (z r y) (subset_tsupport _ (Function.mem_support.mpr hne))
    dsimp only [z] at hyR
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr] at hyR
    exact hy (hdsub (mem_ball.mpr (by
      rw [dist_eq_norm]
      exact hyR.trans_lt ((lt_div_iff₀ hR).mp hsmall))))
  have hlim := Measure.tendsto_measure_of_null_frontier_of_tendsto_integral_compactlySupported
    hv hs ((isCompact_closedBall (0 : E) 1).of_isClosed_subset isClosed_closure
      (closure_minimal hsub isClosed_closedBall)) hb
  have hp : 0 < volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    (measure_ball_pos volume _ one_pos).trans_le (measure_mono ball_subset_closedBall)
  refine (ENNReal.Tendsto.div_const hlim (.inr hp.ne')).congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hd)] with r (hr : 0 < r) (hrd : r < d)
  have hpre : z r ⁻¹' S ⊆ s := fun y hy ↦
    hdsub (mem_ball.mpr ((mem_closedBall.mp ((zoom_closedBall hr y).mp (hsub hy))).trans_lt hrd))
  dsimp only [ν, μ]
  rw [smul_apply, smul_eq_mul, Measure.map_apply (hz r) hs,
    Measure.restrict_apply ((hz r) hs), inter_eq_self_of_subset_left hpre,
    Measure.restrict_apply ((hz r) hs), inter_comm _ M, ENNReal.ofReal_inv_of_pos (pow_pos hr _),
    Measure.addHaar_closedBall' volume _ hr.le, finrank_euclideanSpace_fin, div_eq_mul_inv,
    div_eq_mul_inv, ENNReal.mul_inv (.inr measure_closedBall_lt_top.ne) (.inr hp.ne')]
  dsimp only [z]
  ac_rfl

private theorem unit_sphere_null (P : OpenGA.Grassmannian E m) :
    (μHE[m].restrict (P.plane : Set E)) (sphere 0 1) = 0 := by
  have hi : Isometry (Subtype.val : P.plane → E) := isometry_subtype_coe
  rw [restrict_plane_eq_map_volume, Measure.map_apply hi.continuous.measurable
    isClosed_sphere.measurableSet]
  change volume (Subtype.val ⁻¹' sphere ((0 : P.plane) : E) 1) = 0
  rw [hi.preimage_sphere, Measure.addHaar_sphere_of_ne_zero volume _ one_ne_zero]

private theorem plane_unit_mass (P : OpenGA.Grassmannian E m) :
    (μHE[m].restrict (P.plane : Set E)) (closedBall 0 1) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) = 1 := by
  have hi : Isometry (Subtype.val : P.plane → E) := isometry_subtype_coe
  have heq : (μHE[m].restrict (P.plane : Set E)) (closedBall 0 1) =
      volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    rw [restrict_plane_eq_map_volume, Measure.map_apply hi.continuous.measurable
      measurableSet_closedBall]
    let e : P.plane ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
      ((stdOrthonormalBasis ℝ P.plane).reindex (finCongr P.finrank_plane)).repr
    have hmap := e.measurePreserving.measure_preimage
      (measurableSet_closedBall (x := e 0) (ε := 1)).nullMeasurableSet
    rw [e.isometry.preimage_closedBall, map_zero] at hmap
    exact (congrArg volume (hi.preimage_closedBall 0 1)).trans hmap
  have hp : 0 < volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    (measure_ball_pos volume _ one_pos).trans_le (measure_mono ball_subset_closedBall)
  rw [heq, ENNReal.div_self hp.ne' measure_closedBall_lt_top.ne]

/-- The ratio with closed balls in the numerator and denominator converges to one. -/
public theorem HasUnitTangentAt.closedBall_density_one (h : HasUnitTangentAt M x P) :
    Tendsto (fun r ↦ μHE[m] (M ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0) (𝓝 1) := by
  have hl := h.tendsto_massRatio_of_null_frontier measurableSet_closedBall Subset.rfl
    (measure_mono_null frontier_closedBall_subset_sphere (unit_sphere_null P))
  rw [plane_unit_mass] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [show (fun y ↦ r⁻¹ • (y - x)) ⁻¹' closedBall 0 1 = closedBall x r from
    Set.ext (zoom_closedBall hr)]

/-- GMT-stack's unit-plane blow-up implies density one with open balls. -/
public theorem HasUnitTangentAt.hasDensityAt (h : HasUnitTangentAt M x P) :
    HasDensityAt m (μHE[m].restrict M) x 1 := by
  have hl := h.tendsto_massRatio_of_null_frontier measurableSet_ball ball_subset_closedBall
    (measure_mono_null frontier_ball_subset_sphere (unit_sphere_null P))
  have heq := measure_eq_measure_of_null_sdiff ball_subset_closedBall
    (by rw [closedBall_sdiff_ball]; exact unit_sphere_null P :
      (μHE[m].restrict (P.plane : Set E)) (closedBall 0 1 \ ball 0 1) = 0)
  rw [heq, plane_unit_mass] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hpre : (fun y ↦ r⁻¹ • (y - x)) ⁻¹' ball 0 1 = ball x r := by
    ext y
    rw [mem_preimage, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_lt_iff₀ hr, mul_one, mem_ball, dist_eq_norm]
  rw [hpre, Measure.addHaar_closedBall volume _ hr.le, finrank_euclideanSpace_fin, mul_comm,
    massRatio, Measure.restrict_apply measurableSet_ball, inter_comm]

end LeanGeometry.GMT

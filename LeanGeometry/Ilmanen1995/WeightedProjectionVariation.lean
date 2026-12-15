module

public import LeanGeometry.Ilmanen1995.WeightedProjectionArea
import LeanGeometry.Ilmanen1995.NormalizedGaussianOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Variation bound for approximate counts near a plane -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ

variable [MeasurableSpace E] [BorelSpace E]

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

variable {P : Submodule ℝ E} {ρ δ C : ℝ} {χ : E × (E →L[ℝ] E) → ℝ}

omit [T2Space M] in
/-- The absolute curvature on a material subset is controlled by the square root of the
product of its area and the energy on any compact spatial container. -/
public theorem integral_curvature_on_piece_le (S : ProperImmersedSurfaceSlice M E)
    {K : Set E} (hK : IsCompact K) {A : Set M} (hA : A ⊆ S.position ⁻¹' K) :
    let Z (m : M) := Real.sqrt (S.secondFundamentalSq m)
    IntegrableOn Z A S.area ∧ (∫ m in A, Z m ∂S.area) ≤
      Real.sqrt (S.area.real A * S.curvatureEnergyMeasure.real K) := by
  intro Z
  let B := S.position ⁻¹' K
  let ν := S.area.restrict A
  have hB := S.proper.isCompact_preimage hK
  have hb : MeasurableSet B := S.proper.continuous.measurable hK.measurableSet
  let := S.area_compact_finite
  have hfinite : S.area A < ⊤ := (measure_mono hA).trans_lt hB.measure_lt_top
  let : IsFiniteMeasure ν := ⟨by simpa only [ν,Measure.restrict_apply_univ] using hfinite⟩
  have hZ : Continuous Z := Real.continuous_sqrt.comp S.continuous_secondFundamentalSq
  refine ⟨(hZ.continuousOn.integrableOn_compact' hB hb).mono_set hA,?_⟩
  have hI : IntegrableOn S.secondFundamentalSq B S.area :=
    S.integrableOn_secondFundamentalSq_of_subset_isCompact Subset.rfl hK
  have hNorm (m : M) : ‖Z m‖ = Z m := Real.norm_of_nonneg (Real.sqrt_nonneg _)
  have hSq (m : M) : Z m ^ 2 = S.secondFundamentalSq m :=
    Real.sq_sqrt (S.secondFundamentalSq_nonneg m)
  have hI' : Integrable (fun m ↦ ‖Z m‖^2) ν := by
    simp only [hNorm,hSq]
    exact hI.mono_set hA
  have h := integral_norm_le_sqrt_mass_sq hZ.aestronglyMeasurable hI'
  simp only [hNorm,hSq,ν,measureReal_def,Measure.restrict_apply_univ] at h
  rw [S.curvatureEnergyMeasure_real_apply_of_subset_isCompact hK.measurableSet
    Subset.rfl hK]
  exact h.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hI (ae_of_all _ S.secondFundamentalSq_nonneg)
      (ae_of_all _ hA)) measureReal_nonneg))

/-- Variation comes from the spatial cutoff only near the outer boundary.
On the rest of the cylinder it is controlled by the absolute curvature. -/
public theorem integral_gradient_weightedProjectionCount_le_transition
    (S : ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    (e : P ≃ₗᵢ[ℝ] ℂ) (hc : IsProjectionCutoff P.starProjection ρ δ C χ) :
    let A := (fun m ↦ (S.position m,S.tangentPlane m)) ⁻¹' projectionTransition P ρ δ
    let H := {m | 4 ≤ ‖S.position m‖}
    (∫ y in Metric.closedBall (0:ℂ) 3, ‖fderiv ℝ (S.weightedProjectionCount P ρ e χ) y‖) ≤
      C * (S.area.real (H ∩ A) * 2 + 16 * ∫ m in A, Real.sqrt (S.secondFundamentalSq m) ∂S.area) := by
  intro A H
  have hA : A ⊆ S.position ⁻¹' Metric.closedBall (0:E) 5 :=
    fun m hm ↦ by simpa using (show ‖S.position m‖ ≤ 5 from hm.1)
  let Z (m : M) := Real.sqrt (S.secondFundamentalSq m)
  obtain ⟨hZ,_⟩ := S.integral_curvature_on_piece_le (isCompact_closedBall _ _) hA
  obtain ⟨_,hf,hf'⟩ := S.weightedProjectionCount_gradient h3 e hc
  let := S.area_compact_finite
  have hfinite : S.area A < ⊤ :=
    (measure_mono hA).trans_lt (S.proper.isCompact_preimage (isCompact_closedBall _ _)).measure_lt_top
  have hH : MeasurableSet H := measurableSet_le measurable_const S.proper.continuous.norm.measurable
  have h2 : Integrable (H.indicator (fun _ ↦ (2:ℝ))) (S.area.restrict A) :=
    (integrableOn_const hfinite.ne).integrable.indicator hH
  have h16 := hZ.integrable.const_mul 16
  have hC := hc.2.2.1
  have hi : Integrable (fun m ↦ C * (H.indicator (fun _ ↦ (2:ℝ)) m + 16 * Z m))
      (S.area.restrict A) := (h2.add h16).const_mul C
  have hnn (m : M) : 0 ≤ C * (H.indicator (fun _ ↦ (2:ℝ)) m + 16 * Z m) :=
    mul_nonneg hC (add_nonneg (indicator_nonneg (fun _ _ ↦ by norm_num) _)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have hind (x : M) : (if 4 ≤ ‖S.position x‖ then (2:ℝ) else 0) =
      H.indicator (fun _ ↦ (2:ℝ)) x := by
    by_cases hx : 4 ≤ ‖S.position x‖ <;> simp [Set.indicator,H,hx]
  simp_rw [hind] at hf'
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn),
    ← ofReal_integral_eq_lintegral_ofReal
      ((hf.continuous_fderiv one_ne_zero).norm.continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)) (ae_of_all _ fun _ ↦ norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnn),integral_const_mul,
    integral_add h2 h16,integral_const_mul,integral_indicator_const _ hH,
    measureReal_restrict_apply hH,smul_eq_mul] at hf'
  exact hf'

/-- The Cauchy–Schwarz bound uses the small area of the transition
region. The full curvature energy of the larger closed ball only
needs to stay bounded. -/
public theorem integral_gradient_weightedProjectionCount_le
    (S : ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    (e : P ≃ₗᵢ[ℝ] ℂ) (hc : IsProjectionCutoff P.starProjection ρ δ C χ) :
    let a := S.varifold.real (projectionTransition P ρ δ)
    let k := S.curvatureEnergyMeasure.real (Metric.closedBall (0:E) 5)
    (∫ y in Metric.closedBall (0:ℂ) 3, ‖fderiv ℝ (S.weightedProjectionCount P ρ e χ) y‖) ≤
      C * (a * 2 + 16 * Real.sqrt (a*k)) := by
  intro a k
  let A := (fun m ↦ (S.position m,S.tangentPlane m)) ⁻¹' projectionTransition P ρ δ
  have hA : A ⊆ S.position ⁻¹' Metric.closedBall (0:E) 5 :=
    fun m hm ↦ by simpa using (show ‖S.position m‖ ≤ 5 from hm.1)
  have ha : a = S.area.real A := by
    unfold a
    rw [measureReal_def,S.varifold_apply
      (isCompact_projectionTransition P ρ δ).measurableSet]
    rfl
  obtain ⟨_,hBound⟩ := S.integral_curvature_on_piece_le (isCompact_closedBall _ _) hA
  have hf := S.integral_gradient_weightedProjectionCount_le_transition h3 e hc
  let := S.area_compact_finite
  have hfinite : S.area A < ⊤ :=
    (measure_mono hA).trans_lt (S.proper.isCompact_preimage (isCompact_closedBall _ _)).measure_lt_top
  rw [ha]
  refine hf.trans (mul_le_mul_of_nonneg_left (add_le_add ?_
    (mul_le_mul_of_nonneg_left hBound (by norm_num))) hc.2.2.1)
  exact mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_right hfinite.ne) (by norm_num)

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995

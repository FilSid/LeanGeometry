module

public import LeanGeometry.Ilmanen1995.RelativeCutCurvatureIntegrals
import LeanGeometry.Ilmanen1995.SharpClopenDensity
import Mathlib.Tactic.Linarith

/-! # Componentwise sharp area and energy bound on an open ambient ball -/

namespace LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice

open Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {y : E} {R : ℝ} (S : RelativeImmersedSurfaceSlice M E y R)

omit [SecondCountableTopology M] in
private theorem transfer (A : Set M) (hA : IsClopen A)
    {x : M} (hunit : S.position x ∈ Metric.ball y 1) (hR : 1 < R)
    (hdensity : ∀ T : ProperImmersedSurfaceSlice M (WithLp 2 (E × ℝ)),
      let K := A ∩ T.position ⁻¹' Metric.ball (T.position x) (R-1)
      Real.pi ≤ T.area.real K / (R-1)^2 +
        (∫ z in K, ‖T.meanCurvature z‖^2 ∂T.area) / 8) :
    ENNReal.ofReal Real.pi ≤ S.area A / ENNReal.ofReal ((R-1)^2) +
      ENNReal.ofReal (1/8) *
        (∫⁻ z in A, ENNReal.ofReal (‖S.meanCurvature z‖^2) ∂S.area) := by
  have hr : 0 < R-1 := sub_pos.mpr hR
  obtain ⟨a, hxa, haR⟩ := exists_between
    (show dist (S.position x) y + (R-1) < R by linarith [Metric.mem_ball.mp hunit])
  have ha : 0 ≤ a := by linarith [dist_nonneg (x := S.position x) (y := y)]
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
  obtain ⟨T, hT, hc, hi, _⟩ := S.exists_properCutGraphSlice ha haR
  have hcenter : x ∈ T.position ⁻¹' Metric.ball (orthogonalInclusion y) (a-(R-1)) := by
    rw [(S.cutGraph_preimages_eq T hT ha (by linarith : a-(R-1) ≤ a)).1]
    exact Metric.mem_ball.mpr (by linarith)
  let K := A ∩ T.position ⁻¹' Metric.ball (T.position x) (R-1)
  have hsub : K ⊆ S.position ⁻¹' Metric.ball y a := by
    rw [← (S.cutGraph_preimages_eq T hT ha le_rfl).1]
    intro z hz
    apply Metric.mem_ball.mpr
    linarith [Metric.mem_ball.mp hz.2, Metric.mem_ball.mp hcenter,
      dist_triangle (T.position z) (T.position x) (orthogonalInclusion y)]
  have hk : MeasurableSet K :=
    hA.isOpen.measurableSet.inter (Metric.isOpen_ball.preimage T.proper.continuous).measurableSet
  obtain ⟨hm, _, he, _⟩ :=
    S.cutGraph_restrict_area_curvature_integrals_eq T hT hc hi hk hsub
  have harea : T.area K = S.area K := by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun μ : Measure M ↦ μ univ) hm
  have h : Real.pi ≤ T.area.real K / (R-1)^2 +
      (∫ z in K, ‖T.meanCurvature z‖^2 ∂T.area) / 8 := hdensity T
  rw [measureReal_def, harea, he] at h
  refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
  · rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hr)]
    exact ENNReal.div_le_div_right (ENNReal.ofReal_toReal_le.trans
      (measure_mono (show K ⊆ A from inter_subset_left))) _
  · rw [show (∫ z in K, ‖S.meanCurvature z‖^2 ∂S.area) / 8 =
        (1/8) * (∫ z in K, ‖S.meanCurvature z‖^2 ∂S.area) by ring,
      ENNReal.ofReal_mul (by norm_num)]
    apply mul_le_mul_right
    refine le_trans ?_ (lintegral_mono_set (show K ⊆ A from inter_subset_left))
    by_cases hint : Integrable (fun z ↦ ‖S.meanCurvature z‖^2) (S.area.restrict K)
    · exact (ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun z ↦ sq_nonneg _)).le
    · rw [integral_undef hint, ENNReal.ofReal_zero]
      exact bot_le

variable [IsManifold IP ∞ M]

/-- The full clopen material part meeting the inner ball pays for at least one
sheet. Since the chosen center is strictly inside, the *entire* ball of
radius R−1 stays in a single zero-height band of the auxiliary graph. -/
public theorem sharp_density_le_clopen (hR : 1 < R) (A : Set M) (hA : IsClopen A)
    {x : M} (hx : x ∈ A) (hunit : S.position x ∈ Metric.ball y 1) :
    ENNReal.ofReal Real.pi ≤ S.area A / ENNReal.ofReal ((R-1)^2) +
      ENNReal.ofReal (1/8) *
        (∫⁻ z in A, ENNReal.ofReal (‖S.meanCurvature z‖^2) ∂S.area) := by
  apply S.transfer A hA hunit hR
  intro T
  let : MeasurableSpace (WithLp 2 (E × ℝ)) := borel _
  let : BorelSpace (WithLp 2 (E × ℝ)) := ⟨rfl⟩
  exact T.sharp_density_le_clopen A hA hx (sub_pos.mpr hR)

/-- The sharp area and mean curvature energy estimate on one connected
material component, allowing infinite area or infinite energy. -/
public theorem sharp_density_le_component (hR : 1 < R) (x : M)
    (hunit : S.position x ∈ Metric.ball y 1) :
    ENNReal.ofReal Real.pi ≤ S.area (connectedComponent x) / ENNReal.ofReal ((R-1)^2) +
      ENNReal.ofReal (1/8) * (∫⁻ z in connectedComponent x,
        ENNReal.ofReal (‖S.meanCurvature z‖^2) ∂S.area) := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  exact S.sharp_density_le_clopen hR _ isClopen_connectedComponent
    (mem_connectedComponent (x := x)) hunit

end LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice

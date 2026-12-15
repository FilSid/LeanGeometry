module

public import LeanGeometry.Ilmanen1995.NativeSpherePhaseArclength
public import LeanGeometry.Ilmanen1995.NativeSphereFenchel
public import LeanGeometry.Ilmanen1995.RegularBallBoundaryMajorant
import LeanGeometry.Ilmanen1995.OpenPhaseArclengthIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Fenchel's component count on the common native arclength measure -/

/-! # Fenchel cost on a selected part of a regular material boundary -/

namespace LeanGeometry.Ilmanen1995
namespace ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal

local notation "Plane" => ℝ × ℝ
local notation "J" => Icc (0 : ℝ) 1
local notation "J°" => Ioo (0 : ℝ) 1

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

set_option maxHeartbeats 1100000 in
/-- An entire boundary component in a measurable material portion gives
its own lower bound, irrespective of other portions with the same image. -/
public theorem RadialCoareaKernel.two_pi_le_integral_majorant_on
    (K : S.RadialCoareaKernel y 1) (hr : 1 < r)
    (hFull : S.position ⁻¹' Metric.sphere y r ⊆ ⋃ j, (K.chart j).source)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖^2 = r^2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖^2) (S.charts j x) ≠ 0)
    (hInt : Integrable (S.radialCurvatureMajorant y K.gradient) (K.exteriorSlice r))
    {Z : Set M} (hZ : MeasurableSet Z)
    (x : ↥(S.position ⁻¹' Metric.sphere y r))
    (hx : ∀ z : ↥(S.position ⁻¹' Metric.sphere y r),
      ConnectedComponents.mk z = ConnectedComponents.mk x → z.val ∈ Z) :
    2 * Real.pi ≤ ∫ z in Z, S.radialCurvatureMajorant y K.gradient z ∂K.exteriorSlice r := by
  classical
  borelize E
  let L := S.position ⁻¹' Metric.sphere y r
  let B := ConnectedComponents ↥L
  let κ := S.radialCurvatureMajorant y K.gradient
  have hκ : Measurable κ := S.measurable_radialCurvatureMajorant y K.continuous_gradient
  obtain ⟨hFin,β,N,Γ,hβ,hΓ⟩ := S.exists_nativeSphereFenchel_traces y (zero_lt_one.trans hr).le hReg
  let _ : Finite B := hFin
  let _ : Fintype B := Fintype.ofFinite B
  let P := Σ b : B, Fin (N b)
  let c : P → ℝ → M := materialSpherePhasePiece β
  let γ (i : P) := Γ i.1 i.2
  have hC (i : P) : Continuous (c i) :=
    continuous_subtype_val.comp ((hβ i.1).2.1.comp (continuous_const.add continuous_id))
  have hArc : K.exteriorSlice r = Measure.sum fun i : P ↦
      ((volume.restrict J°).withDensity (fun t ↦ ENNReal.ofReal ‖deriv (S.position ∘ c i) t‖)).map (c i) :=
    K.exteriorSlice_eq_sum_spherePhase_arclength hr hFull β
      (fun b ↦ ⟨(hβ b).1,(hβ b).2.1,(hβ b).2.2.2⟩)
      (fun i j t ht hj ↦ ((hΓ i.1).1 i.2).2.2 j t ht hj)
  have hΓNear (i : P) {t : ℝ} (ht : t ∈ J°) : γ i =ᶠ[𝓝 t] S.position ∘ c i :=
    (isOpen_Ioo.eventually_mem ht).mono fun u hu ↦ ((hΓ i.1).1 i.2).1 (Ioo_subset_Icc_self hu)
  have hNormAt (i : P) (t : ℝ) : ‖S.position (c i t)-y‖ = r :=
    (dist_eq_norm _ _).symm.trans (Metric.mem_sphere.mp (β i.1 ((i.2.val : ℝ)+t)).property)
  have hDom (i : P) {t : ℝ} (ht : t ∈ J°) : ‖curveCurvatureVector (γ i) t‖ ≤ κ (c i t) := by
    let x := c i t
    obtain ⟨j,hj⟩ := S.cover x
    let ψ := (S.charts j : M → Plane) ∘ c i
    have hψ : ContDiffAt ℝ 2 ψ t := ((hΓ i.1).1 i.2).2.2 j t ht hj
    have hMat := (hC i).continuousAt.eventually ((S.charts j).open_source.mem_nhds hj)
    have hPath : (fun u ↦ S.position (S.inverse j (ψ u))) =ᶠ[𝓝 t] γ i :=
      hMat.mp ((hΓNear i ht).mono fun u hEq hu ↦ by
        change S.position (S.inverse j (S.charts j (c i u))) = γ i u
        rw [S.inverse_eq j ((S.charts j).map_source hu),(S.charts j).left_inv hu,hEq]
        rfl)
    have hSphere : ∀ᶠ u in 𝓝 t, ‖γ i u-y‖ = ‖S.position x-y‖ :=
      (hΓNear i ht).mono fun u hu ↦
        (congrArg (fun v : E ↦ ‖v-y‖) hu).trans ((hNormAt i u).trans (hNormAt i t).symm)
    have hRadius : 1 < ‖S.position x-y‖ := by change 1 < ‖S.position (c i t)-y‖; rwa [hNormAt]
    exact S.norm_curveCurvatureVector_le_radialCurvatureMajorant y K.gradient K.chart_gradient_one hj
      hRadius (hReg j x hj (congrArg (fun a : ℝ ↦ a^2) (hNormAt i t)))
      hψ rfl hPath hSphere (((hΓ i.1).1 i.2).2.1 t (Ioo_subset_Icc_self ht)).2
  let b : B := ConnectedComponents.mk x
  let q := Z.indicator κ
  have hq : Measurable q := hκ.indicator hZ
  have hq0 (m) : 0 ≤ q m := indicator_nonneg
    (fun m _ ↦ S.radialCurvatureMajorant_nonneg y K.gradient m) m
  obtain ⟨hPieces,hIntegral⟩ :=
    integral_sum_open_phase_arclength (K.exteriorSlice r) S.position c
      (fun i ↦ (hC i).measurable) hArc q hq (hInt.indicator hZ)
  have hPick (i : P) (hi : i.1 = b) {t : ℝ} (ht : t ∈ J°) : q (c i t) = κ (c i t) := by
    apply indicator_of_mem
    refine hx (β i.1 ((i.2.val:ℝ)+t)) (Eq.trans ?_ hi)
    change β i.1 ((i.2.val:ℝ)+t) ∈ ConnectedComponents.mk ⁻¹' {i.1}
    rw [← (hβ i.1).2.2.2.2]
    refine mem_image_of_mem _ ⟨add_pos_of_nonneg_of_pos (by positivity) ht.1,?_⟩
    have h' : (i.2.val:ℝ)+1 ≤ N i.1 := by exact_mod_cast i.2.isLt
    exact (add_le_add le_rfl ht.2.le).trans h'
  have hEachBound (i : P) (hi : i.1 = b) :
      (∫ t in (0 : ℝ)..1, ‖curveCurvatureVector (γ i) t‖ * ‖deriv (γ i) t‖) ≤
        ∫ t in (0 : ℝ)..1, q (c i t) * ‖deriv (S.position ∘ c i) t‖ := by
    have hA : Integrable (fun t ↦ q (c i t) * ‖deriv (S.position ∘ c i) t‖) (volume.restrict J°) := by
      have hh := (hPieces i).1
      exact hh.mono_set Ioo_subset_Ioc_self
    have hNonneg (t : ℝ) : 0 ≤ ‖curveCurvatureVector (γ i) t‖ * ‖deriv (γ i) t‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hBound : ∀ᵐ t ∂(volume.restrict J°),
        ‖curveCurvatureVector (γ i) t‖ * ‖deriv (γ i) t‖ ≤
          q (c i t) * ‖deriv (S.position ∘ c i) t‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [(hΓNear i ht).deriv_eq,hPick i hi ht]
      exact mul_le_mul_of_nonneg_right (hDom i ht) (norm_nonneg _)
    have hMea : Measurable (fun t ↦ ‖curveCurvatureVector (γ i) t‖ * ‖deriv (γ i) t‖) := by
      unfold curveCurvatureVector
      exact ((((measurable_deriv (γ i)).norm.inv).smul (measurable_deriv _)).norm).mul
        (measurable_deriv (γ i)).norm
    have hAI := hA.mono' hMea.aestronglyMeasurable (hBound.mono fun t ht ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hNonneg t)] using ht)
    simp only [intervalIntegral.integral_of_le zero_le_one]
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact integral_mono_ae hAI hA hBound
  change 2 * Real.pi ≤ ∫ z in Z, κ z ∂K.exteriorSlice r
  rw [← integral_indicator hZ,hIntegral,Fintype.sum_sigma]
  apply le_trans (b := ∑ j : Fin (N b), ∫ t in (0 : ℝ)..1,
    q (c ⟨b,j⟩ t) * ‖deriv (S.position ∘ c ⟨b,j⟩) t‖)
  · exact (hΓ b).2.trans (Finset.sum_le_sum fun j _ ↦ hEachBound ⟨b,j⟩ rfl)
  refine Finset.single_le_sum (f := fun k : B ↦ ∑ j : Fin (N k), ∫ t in (0 : ℝ)..1,
    q (c ⟨k,j⟩ t) * ‖deriv (S.position ∘ c ⟨k,j⟩) t‖) ?_ (Finset.mem_univ b)
  intro k _
  apply Finset.sum_nonneg
  intro j _
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ mul_nonneg (hq0 _) (norm_nonneg _)

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995

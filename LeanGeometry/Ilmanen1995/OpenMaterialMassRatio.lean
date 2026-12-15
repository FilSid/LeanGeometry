module

public import LeanGeometry.Ilmanen1995.OpenMaterialVariation
public import LeanGeometry.Ilmanen1995.MaterialMeanCurvatureNormality
import all LeanGeometry.Ilmanen1995.ReciprocalDivergence
import all LeanGeometry.Ilmanen1995.TruncatedReciprocalTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Sharp local area ratios on material portions -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace Manifold ENNReal

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ProperImmersedSurfaceSlice M E}

variable {U : Set M} {y : E} {s R d η : ℝ}

local notation "B" => fun r ↦ U ⊓ (S.position ⁻¹' Metric.ball y r)
local notation "K" => U ⊓ (S.position ⁻¹' Metric.closedBall y R)
local notation "energy" => (∫ x in (B) R, ‖S.meanCurvature x‖^2 ∂S.area)

private theorem inner_ball_estimate_aux
    (hU : IsOpen U) (hK : IsCompact K) (hs : 0 < s) (hsR : s ≤ R)
    (hd : 0 < d) (hη : 0 < η) (hη' : η ≤ 2) :
    (2-η) * (1/(s^2+d)) * S.area.real ((B) s) ≤
      2*(1/R^2+d) * S.area.real ((B) R) + energy / (4*η) := by
  have hR := hs.trans_le hsR
  let := S.area_compact_finite
  let Y (x : E) := reciprocalTest (s^2) (R^2) d (‖x-y‖^2) • (x-y)
  let D (x : M) := surfaceVarifoldDivergence Y (S.position x,S.tangentPlane x)
  let H (x : M) := ⟪S.meanCurvature x, Y (S.position x)⟫_ℝ
  have hc := S.proper.continuous
  obtain ⟨hY,hy,hz⟩ := test_field y hR (sq_pos_of_pos hs) hd
  have hK' : IsCompact (U ∩ S.position ⁻¹' tsupport Y) := by
    rw [show U ∩ S.position ⁻¹' tsupport Y = K ∩ S.position ⁻¹' tsupport Y by
      rw [inter_assoc,inter_eq_self_of_subset_right (preimage_mono hy)]]
    exact hK.inter_right ((isClosed_tsupport Y).preimage hc)
  have hi : (B) R ⊆ K := inter_subset_inter_right _ (preimage_mono Metric.ball_subset_closedBall)
  have hD : IntegrableOn D ((B) R) S.area := by
    apply IntegrableOn.mono_set _ hi
    exact ((continuous_surfaceVarifoldDivergence hY).comp
      (hc.prodMk S.continuous_tangentPlane)).continuousOn.integrableOn_compact hK
  have hH : IntegrableOn H ((B) R) S.area := by
    apply IntegrableOn.mono_set _ hi
    exact (S.continuous_meanCurvature.inner
      (hY.continuous.comp hc)).continuousOn.integrableOn_compact hK
  have hh : (∫ x in (B) R, D x ∂S.area) = -(∫ x in (B) R, H x ∂S.area) := by
    have hb (x : M) (hx : x ∉ S.position ⁻¹' Metric.ball y R) : D x = 0 ∧ H x = 0 := by
      obtain ⟨h₁,h₂⟩ := hz (S.position x,S.tangentPlane x) hx
      exact ⟨h₂,by unfold H; rw [show Y (S.position x) = 0 from h₁,inner_zero_right]⟩
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet
        (inter_subset_left (s := U) (t := S.position ⁻¹' Metric.ball y R))
        (fun x hx ↦ (hb x (fun h ↦ hx.2 ⟨hx.1,h⟩)).1),
      ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet
        (inter_subset_left (s := U) (t := S.position ⁻¹' Metric.ball y R))
        (fun x hx ↦ (hb x (fun h ↦ hx.2 ⟨hx.1,h⟩)).2)]
    exact firstVariation_on_open hU hY hK'
  have hm (r : ℝ) : MeasurableSet ((B) r) := (hU.inter (Metric.isOpen_ball.preimage hc)).measurableSet
  have hBR : S.area ((B) R) ≠ ⊤ := ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono hi)
  have hE : IntegrableOn (fun x ↦ ‖S.meanCurvature x‖^2) ((B) R) S.area :=
    IntegrableOn.mono_set ((S.continuous_meanCurvature.norm.pow 2).continuousOn.integrableOn_compact
      hK) hi
  let c := (2-η) * (1/(s^2+d))
  let e := 2*(1/R^2+d)
  have hI : IntegrableOn (((B) s).indicator (fun _ ↦ c)) ((B) R) S.area :=
    (integrableOn_const hBR).indicator (hm s)
  have hJ : IntegrableOn (fun x ↦ e + ‖S.meanCurvature x‖^2/(4*η)) ((B) R) S.area :=
    (integrableOn_const hBR).add (hE.div_const _)
  have hJ' : ((B) s) ⊆ ((B) R) := inter_subset_inter_right _ (preimage_mono (Metric.ball_subset_ball hsR))
  have hL : ∀ x ∈ (B) R, ((B) s).indicator (fun _ ↦ c) x - (e + ‖S.meanCurvature x‖^2/(4*η)) ≤
      D x + H x := by
    intro x hx
    have h1 := reciprocalTest_pointwise (S.position x,S.tangentPlane x) (S.meanCurvature x) y
      (sq_pos_of_pos hs) (sq_pos_of_pos hR) hd hη hη' (S.inner_meanCurvature_tangentProjection_eq_zero
        x _)
    have hi' : x ∈ (B) s ↔ ‖S.position x-y‖^2 < s^2 := by
      simp only [mem_inter_iff,mem_preimage,Metric.mem_ball,dist_eq_norm,hx.1,true_and,
        sq_lt_sq₀ (norm_nonneg _) hs.le]
    dsimp only at h1
    by_cases h : x ∈ (B) s
    · rw [indicator_of_mem h]
      rw [ite_eq_left (hi'.mp h)] at h1
      exact h1
    rw [indicator_of_notMem h]
    rw [ite_eq_right (hi'.not.mp h),mul_zero] at h1
    exact h1
  have hle := setIntegral_mono_on (hI.sub hJ) (hD.add hH) (hm R) hL
  simp only [Pi.sub_apply,Pi.add_apply] at hle
  rw [integral_sub hI hJ,integral_add hD hH,hh,neg_add_cancel,integral_indicator (hm s),
    Measure.restrict_restrict (hm s),inter_eq_self_of_subset_left hJ',setIntegral_const,
    integral_add (integrableOn_const hBR) (hE.div_const (4*η)),setIntegral_const,
    integral_div,smul_eq_mul,smul_eq_mul] at hle
  unfold c e at hle
  linarith only [hle]

/-- Local two-dimensional mass ratio estimate with arbitrarily small loss.
Only the portion over the outer closed ball must be compact inside the
open material set. The error uses its actual squared mean curvature. -/
public theorem mass_ratio_on_open
    (hU : IsOpen U) (hK : IsCompact K) (hs : 0 < s) (hsR : s ≤ R)
    (hη : 0 < η) (hη' : η ≤ 1) :
    (1-η) * (S.area.real ((B) s) / s^2) ≤ S.area.real ((B) R) / R^2 + energy / (16*η) := by
  have hd : Tendsto (fun d : ℝ ↦ d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun d : ℝ ↦ (2-2*η)*(1/(s^2+d))*S.area.real ((B) s))
      (𝓝[>] 0) (𝓝 ((2-2*η)*(1/(s^2+0))*S.area.real ((B) s))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.div (tendsto_const_nhds.add hd)
      (by positivity))).mul tendsto_const_nhds
  have hr : Tendsto (fun d : ℝ ↦ 2*(1/R^2+d)*S.area.real ((B) R) + energy / (4*(2*η)))
      (𝓝[>] 0) (𝓝 (2*(1/R^2+0)*S.area.real ((B) R) + energy / (4*(2*η)))) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.add hd)).mul tendsto_const_nhds).add
      tendsto_const_nhds
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have h := le_of_tendsto_of_tendsto hl hr
    (show ∀ᶠ d : ℝ in 𝓝[>] 0, _ from hpos.mono fun d hd ↦
      inner_ball_estimate_aux hU hK hs hsR hd (by positivity) (by linarith))
  rw [add_zero,add_zero] at h
  have hR := hs.trans_le hsR
  field_simp at h ⊢
  linarith only [h]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995

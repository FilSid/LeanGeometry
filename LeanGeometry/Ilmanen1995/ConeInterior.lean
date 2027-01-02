module

public import LeanGeometry.Ilmanen1995.ConeReciprocal
import all LeanGeometry.Ilmanen1995.ConeReciprocal
import all LeanGeometry.Ilmanen1995.ShiftedFlux
import all LeanGeometry.Ilmanen1995.ReciprocalDivergence
import all LeanGeometry.Ilmanen1995.TruncatedReciprocalTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Interior mass estimate from a shifted cone integral -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
    [BorelSpace M] [T2Space M]

local notation "J" => Ioo (1:ℝ) 2
local notation "rad" => fun x : M ↦ ‖S.position x-y‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' Metric.closedBall y 2

variable [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]
    {r b d ε δ : ℝ}

local notation "cone" => fun (z : E) (x : M) ↦
  |⟪K.gradient x,S.position x-z⟫_ℝ| / (‖K.gradient x‖ * ‖S.position x-z‖^2)
local notation "recip" => fun (z : E) (b d : ℝ) (p : E) ↦
  reciprocalTest (b^2) d⁻¹ d (‖p-z‖^2) • (p-z)

omit [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E] in
private theorem cone_mass_lower (z : E) {A : Set M} (hA : IsCompact A)
    (hb : 0 < b) (hd : 0 < d) (hε : 0 < ε) (hε' : ε ≤ 1) :
    (2-ε) * (1/(b^2+d)) * S.area.real (A ∩ S.position ⁻¹' Metric.ball z b) -
      (4*d * S.area.real A + (∫ x in A, ‖S.meanCurvature x‖^2 ∂S.area) / (4*ε)) ≤
    ∫ x in A, coneWork S ((recip) z b d) x ∂S.area := by
  let := S.area_compact_finite
  let B := A ∩ S.position ⁻¹' Metric.ball z b
  have hB : MeasurableSet B :=
    (hA.measurableSet.inter (Metric.isOpen_ball.preimage S.proper.continuous).measurableSet)
  let c := (2-ε) * (1/(b^2+d))
  let Y := (recip) z b d
  have hY : ContDiff ℝ 1 Y :=
    ((reciprocalTest_smooth (sq_pos_of_pos hb) hd).comp
      ((contDiff_id.sub contDiff_const).norm_sq ℝ)).smul (contDiff_id.sub contDiff_const)
  have hI : IntegrableOn (B.indicator (fun _ ↦ c)) A S.area :=
    (integrableOn_const hA.measure_lt_top.ne).indicator hB
  have hE : IntegrableOn (fun x ↦ ‖S.meanCurvature x‖^2) A S.area :=
    (S.continuous_meanCurvature.norm.pow 2).continuousOn.integrableOn_compact hA
  have hJ : IntegrableOn (fun x ↦ 4*d + ‖S.meanCurvature x‖^2/(4*ε)) A S.area :=
    (integrableOn_const hA.measure_lt_top.ne).add (hE.div_const _)
  have hW : IntegrableOn (coneWork S Y) A S.area :=
    (continuous_coneWork hY).continuousOn.integrableOn_compact hA
  have hL : ∀ x ∈ A, B.indicator (fun _ ↦ c) x - (4*d + ‖S.meanCurvature x‖^2/(4*ε)) ≤
      coneWork S Y x := by
    intro x hx
    have h := reciprocalTest_pointwise (S.position x,S.tangentPlane x) (S.meanCurvature x) z
      (sq_pos_of_pos hb) (inv_pos.mpr hd) hd hε (by linarith)
      (S.inner_meanCurvature_tangentProjection_eq_zero x _)
    have hi : x ∈ B ↔ ‖S.position x-z‖^2 < b^2 := by
      simp only [B,mem_inter_iff,mem_preimage,Metric.mem_ball,dist_eq_norm,hx,true_and,
        sq_lt_sq₀ (norm_nonneg _) hb.le]
    dsimp only at h
    rw [one_div d⁻¹,inv_inv,show 2*(d+d) = 4*d by ring] at h
    by_cases hh : x ∈ B
    · rw [indicator_of_mem hh]
      rw [ite_eq_left (hi.mp hh)] at h
      exact h
    rw [indicator_of_notMem hh]
    rw [ite_eq_right (hi.not.mp hh),mul_zero] at h
    exact h
  have hle := setIntegral_mono_on (hI.sub hJ) hW hA.measurableSet hL
  simp only [Pi.sub_apply] at hle
  rw [integral_sub hI hJ,integral_indicator hB,Measure.restrict_restrict hB,
    inter_eq_self_of_subset_left (show B ⊆ A from inter_subset_left),setIntegral_const,
    integral_add (integrableOn_const hA.measure_lt_top.ne) (hE.div_const (4*ε)),setIntegral_const,
    integral_div,smul_eq_mul,smul_eq_mul,mul_comm (S.area.real B),mul_comm (S.area.real A)] at hle
  exact hle

private theorem cone_constant {t : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hδ : δ ≤ 1)
    (ht : (2-ε)*t ≤ 2*Real.pi + δ + ε/2) :
    t ≤ Real.pi + δ/2 + 6*ε := by
  apply le_of_mul_le_mul_left _ (show 0 < 2-ε by linarith)
  nlinarith only [ht,mul_le_mul_of_nonneg_right hδ hε.le,
    mul_le_mul_of_nonneg_right hε' hε.le,mul_le_mul_of_nonneg_right Real.pi_lt_four.le hε.le,hε]


end ProperImmersedSurfaceSlice
end LeanGeometry.Ilmanen1995

module

public import LeanGeometry.Geometry.Kahler.ShrinkerDrift
public import LeanGeometry.Geometry.Kahler.MetricTrace
import LeanGeometry.Bridges.Kahler.ShrinkerScalarDrift
import LeanGeometry.Geometry.Kahler.Pluriharmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Additive normalization of a shrinking soliton potential

Use the complex trace, half the real Laplacian, as in Sun–Zhang (3.1)–(3.2).
With η = J∇u we have Jη = −∇u. Both the scale and the metric are kept fixed.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

namespace IsPositiveForm

/-- The left side of Sun–Zhang (3.2) at scale a. The preferred trace
is the complex Laplacian of u, defined even in the noncompact case. -/
@[expose] noncomputable def momentOperator (hw : IsPositiveForm w) (f : FunR) (a : ℝ)
    (u : FunR) (x : X) : ℝ :=
  preferredTrace w (ddC n X u).val x + a * u x - hw.gradientPair f u x / 2

theorem two_mul_momentOperator (hw : IsPositiveForm w) (f : FunR) (a : ℝ) (u : FunR) (x : X) :
    2 * hw.momentOperator f a u x = hw.driftLaplacian f u x + 2 * a * u x := by
  change 2 * (preferredTrace w (ddC n X u).val x + a * u x - hw.gradientPair f u x / 2) =
    2 * preferredTrace w (ddC n X u).val x - hw.gradientPair f u x + 2 * a * u x
  ring

/-- The chart formula on the whole chart target with the correction
written as (Jη)·f / 2, including at zeros of η. -/
theorem momentOperator_apply (hw : IsPositiveForm w) (f : FunR) (a : ℝ) (u : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    hw.momentOperator f a u (e.val.symm z) =
      ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X u) e z).trace.re + a * u (e.val.symm z) +
        fderiv ℝ (f ∘ e.val.symm) z (I • I • hw.chartGradient u e z) / 2 := by
  have h := hw.two_mul_momentOperator f a u (e.val.symm z)
  rw [hw.driftLaplacian_apply f u e hz, hw.gradientPair_apply f u e hz] at h
  rw [smul_smul, I_mul_I, neg_one_smul, map_neg]
  linarith only [h]

/-- A constant shift preserves the chart field and therefore also J∇u. -/
theorem chartGradient_sub_const (hw : IsPositiveForm w) (u : FunR) (c : ℝ)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    hw.chartGradient (u - ContMDiffMap.const c) e z = hw.chartGradient u e z :=
  hw.chartGradient_sub_of_isLocallyConstant u _ (IsLocallyConstant.const c) e hz

theorem momentOperator_sub_const (hw : IsPositiveForm w) (f : FunR) (a : ℝ)
    (u : FunR) (c : ℝ) (x : X) :
    hw.momentOperator f a (u - ContMDiffMap.const c) x = hw.momentOperator f a u x - a * c := by
  have h := hw.two_mul_momentOperator f a (u - ContMDiffMap.const c) x
  rw [hw.driftLaplacian_sub,
    hw.driftLaplacian_eq_zero_of_isLocallyConstant f (ContMDiffMap.const c)
      (IsLocallyConstant.const c),
    show (u - ContMDiffMap.const c : FunR) x = u x - c from rfl] at h
  linarith only [h, hw.two_mul_momentOperator f a u x]

theorem momentOperator_sub_const_left (hw : IsPositiveForm w) (f : FunR) (c a : ℝ)
    (u : FunR) (x : X) :
    hw.momentOperator (f - ContMDiffMap.const c) a u x = hw.momentOperator f a u x := by
  unfold momentOperator
  rw [hw.gradientPair_comm, hw.gradientPair_comm f u]
  let e := achart V x
  have hz : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  dsimp only [gradientPair]
  rw [hw.chartGradient_sub_const f c e hz]

end IsPositiveForm

namespace IsKahlerRicciShrinker

variable [T3Space X] {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

/-- Subtracting a constant preserves the original complete metric,
holomorphic gradient and soliton equation at the same scale. -/
theorem sub_const (hs : IsKahlerRicciShrinker w f a) (c : ℝ) :
    IsKahlerRicciShrinker w (f - ContMDiffMap.const c) a := by
  refine ⟨hs.positive, hs.complete, hs.scale_pos, ?_, ?_⟩
  · intro e z hz
    apply (hs.holomorphic e z hz).congr_of_eventuallyEq
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    exact hs.positive.chartGradient_sub_const f c e hy
  · have h : ddC n X (ContMDiffMap.const c) = 0 :=
      ddC_zero_of_locally_constant _ (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    rw [map_sub, h, sub_zero (ddC n X f), hs.equation]

/-- Sun–Zhang (3.1). Hamilton's constant determines the unique shift
which makes the soliton potential its own normalized Hamiltonian. -/
theorem existsUnique_moment_normalization [ConnectedSpace X] (hs : IsKahlerRicciShrinker w f a) :
    ∃! c : ℝ, let F : FunR := f - ContMDiffMap.const c
      IsKahlerRicciShrinker w F a ∧ ∀ x, hs.positive.momentOperator F a F x = 0 := by
  obtain ⟨C, hC⟩ := hs.positive.exists_hamilton_drift hs.equation hs.holomorphic
  have ha := mul_pos zero_lt_two hs.scale_pos
  have h (c : ℝ) (x : X) :
      let F : FunR := f - ContMDiffMap.const c
      2 * hs.positive.momentOperator F a F x = (2 * a * n - C) - 2 * a * c := by
    dsimp only
    rw [hs.positive.momentOperator_sub_const_left, hs.positive.momentOperator_sub_const]
    linarith only [hs.positive.two_mul_momentOperator f a f x, (hC x).2]
  refine ⟨(2 * a * n - C) / (2 * a), ⟨hs.sub_const _, fun x ↦ ?_⟩, ?_⟩
  · have he := h ((2 * a * n - C) / (2 * a)) x
    rw [mul_div_cancel₀ _ ha.ne', sub_self] at he
    exact (mul_eq_zero.mp he).resolve_left two_ne_zero
  · intro c hc
    obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
    apply (eq_div_iff ha.ne').mpr
    linarith only [h c x, hc.2 x]

end IsKahlerRicciShrinker
end LeanGeometry.Kahler

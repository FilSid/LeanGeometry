module

public import LeanGeometry.Ilmanen1995.OpenMaterialVariation
import all LeanGeometry.Ilmanen1995.TruncatedReciprocalTest
import all LeanGeometry.Ilmanen1995.CriticalSurfaceDensityEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tangential divergence of the truncated reciprocal field -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace Manifold ENNReal
namespace ProperImmersedSurfaceSlice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a b d η : ℝ}

private theorem reciprocalTest_pointwise (q : SurfaceVarifoldPoint E) (H y : E)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hη : 0 < η) (hη' : η ≤ 2)
    (hNormal : ⟪H, q.2.val (q.1-y)⟫_ℝ = 0) :
    let Q (x : E) := ‖x-y‖^2
    let Y (x : E) := reciprocalTest a b d (Q x) • (x-y)
    (2-η)*(if Q q.1 < a then 1/(a+d) else 0) - (2*(1/b+d) + ‖H‖^2/(4*η)) ≤
      surfaceVarifoldDivergence Y q + ⟪H,Y q.1⟫_ℝ := by
  dsimp only
  let Q (x : E) := ‖x-y‖^2
  let ζ (x : E) := reciprocalTest a b d (Q x)
  let w := q.1-y
  let N := w - q.2.val w
  have hQ (x : E) : HasFDerivAt Q ((2 : ℝ) • innerSL ℝ (x-y)) x := by
    convert ((hasFDerivAt_id x).sub_const y).norm_sq using 1 <;> simp [Q, id_eq, two_smul]
  have hζ (x : E) : HasFDerivAt ζ (deriv (reciprocalTest a b d) (Q x) • ((2 : ℝ) • innerSL ℝ (x-y))) x :=
    (((reciprocalTest_smooth (b := b) ha hd).differentiable_one _).hasDerivAt).comp_hasFDerivAt x (hQ x)
  have hDiv :
      surfaceVarifoldDivergence (fun x ↦ ζ x • (x-y)) q =
        2 * (reciprocalTest a b d (Q q.1) + Q q.1 * deriv (reciprocalTest a b d) (Q q.1)) -
          2 * deriv (reciprocalTest a b d) (Q q.1) * ‖N‖^2 := by
    obtain ⟨L, _, hL⟩ := q.2.property
    have hInner : ⟪w, q.2.val w⟫_ℝ = ‖q.2.val w‖^2 := by
      rw [← hL]
      have hOrth := L.starProjection_inner_eq_zero w (L.starProjection w) (L.starProjection_apply_mem w)
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at hOrth
      exact sub_eq_zero.mp hOrth
    have hPyth : Q q.1 = ‖N‖^2 + ‖q.2.val w‖^2 := by
      dsimp only [Q, N, w]
      rw [← hL, add_comm]
      simpa only [L.starProjection_orthogonal_val] using
        (Submodule.norm_sq_eq_add_norm_sq_starProjection (q.1-y) L)
    rw [surfaceVarifoldDivergence_smul_centered (fun x ↦ (hζ x).differentiableAt) y q, (hζ q.1).fderiv]
    change _ + (_ • ((2 : ℝ) • innerSL ℝ w)) (q.2.val w) = _
    simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul, hInner, ζ]
    rw [hPyth]
    ring
  have hPair : ⟪H,w⟫_ℝ = ⟪H,N⟫_ℝ := by
    simp only [N, inner_sub_right, hNormal, sub_zero, w]
  change _ ≤ surfaceVarifoldDivergence (fun x ↦ ζ x • (x-y)) q + ⟪H,ζ q.1 • w⟫_ℝ
  rw [hDiv, real_inner_smul_right, hPair]
  have hn : ‖N‖^2 ≤ Q q.1 := by
    obtain ⟨L,_,hL⟩ := q.2.property
    change ‖w - _‖^2 ≤ ‖w‖^2
    rw [← hL]
    simpa only [L.starProjection_orthogonal_val] using
      (show ‖Lᗮ.starProjection w‖^2 ≤ ‖w‖^2 by
        linarith only [Submodule.norm_sq_eq_add_norm_sq_starProjection w L,
          sq_nonneg ‖L.starProjection w‖])
  have hp := real_inner_le_norm (-H) N
  rw [inner_neg_left, norm_neg] at hp
  have hc := reciprocalTest_curvature ha hb hd hη hη' hn
    (show -‖H‖*‖N‖ ≤ ⟪H,N⟫_ℝ by linarith)
  dsimp only [ζ] at *
  linarith only [hc]

private theorem test_field (y : E) {R : ℝ} (hR : 0 < R) (ha : 0 < a) (hd : 0 < d) :
    let Y (x : E) := reciprocalTest a (R^2) d (‖x-y‖^2) • (x-y)
    ContDiff ℝ 1 Y ∧ tsupport Y ⊆ Metric.closedBall y R ∧
    ∀ q : SurfaceVarifoldPoint E, q.1 ∉ Metric.ball y R →
      Y q.1 = 0 ∧ surfaceVarifoldDivergence Y q = 0 := by
  intro Y
  let ζ := reciprocalTest a (R^2) d
  have hQ : ContDiff ℝ 1 (fun x : E ↦ ‖x-y‖^2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hf : ContDiff ℝ 1 ζ := reciprocalTest_smooth ha hd
  have hz (x : E) (hx : x ∉ Metric.ball y R) : ζ (‖x-y‖^2) = 0 ∧ deriv ζ (‖x-y‖^2) = 0 := by
    have he : R ≤ ‖x-y‖ := by simpa [Metric.mem_ball,dist_eq_norm] using hx
    exact (reciprocalTest_data ha (sq_pos_of_pos hR) hd _).2.2.2.2.2.2
      (pow_le_pow_left₀ hR.le he _)
  refine ⟨(hf.comp hQ).smul (contDiff_id.sub contDiff_const),closure_minimal ?_
    Metric.isClosed_closedBall,?_⟩
  · intro x hx
    by_contra h
    exact hx (by change ζ _ • _ = _; rw [(hz x (fun h' ↦ h (Metric.ball_subset_closedBall h'))).1,zero_smul])
  intro q hq
  obtain ⟨h₁,h₂⟩ := hz _ hq
  change ζ _ • _ = _ ∧ surfaceVarifoldDivergence (fun x ↦ (ζ ∘ fun v ↦ ‖v-y‖^2) x • (x-y)) q = _
  rw [h₁,zero_smul,surfaceVarifoldDivergence_smul_centered (hf.comp hQ).differentiable_one y q]
  have he := ((hf.differentiable_one (‖q.1-y‖^2)).hasDerivAt.comp_hasFDerivAt q.1
    (hQ.differentiable_one q.1).hasFDerivAt).fderiv
  simp only [Function.comp_apply,he,h₁,h₂,zero_smul,zero_apply,mul_zero,
    add_zero,and_self]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995

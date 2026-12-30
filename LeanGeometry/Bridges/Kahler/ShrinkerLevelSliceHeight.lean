module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Smooth height functions on neighboring levels

Use the imaginary flow coordinate as the unknown in the implicit
function theorem. Smoothness is obtained throughout a neighborhood
of the central parameter by uniqueness of the local solutions.
-/

public section
namespace LeanGeometry.Kahler

open Filter Complex
open scoped ContDiff Topology

private theorem invertible_scalar {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ (L 1) h).toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  intro t
  change L 1 * t = L t
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_smooth_implicit (f : E × ℝ → ℝ) (p : E) (hf : f (p, 0) = 0)
    (hs : ∀ᶠ v in 𝓝 (p, (0 : ℝ)), ContDiffAt ℝ ∞ f v)
    (hd : fderiv ℝ f (p, 0) (0, 1) ≠ 0) :
    ∃ y : E → ℝ, y p = 0 ∧
      (∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ y z ∧ f (z, y z) = 0) ∧
      ∀ᶠ v in 𝓝 (p, (0 : ℝ)), f v = 0 ↔ y v.1 = v.2 := by
  let D := fun v ↦ fderiv ℝ f v ∘L ContinuousLinearMap.inr ℝ E ℝ
  have hi : (D (p, 0)).IsInvertible := invertible_scalar hd
  have hs₀ := hs.self_of_nhds
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let y := hs₀.implicitFunction hn hi
  have hy : y p = 0 := hs₀.implicitFunction_apply_self hn hi
  have hc : ContinuousAt y p := (hs₀.contDiffAt_implicitFunction hn hi).continuousAt
  have he : ∀ᶠ z in 𝓝 p, f (z, y z) = 0 := by
    simpa only [hf] using hs₀.eventually_apply_implicitFunction hn hi
  have hu : ∀ᶠ v in 𝓝 (p, (0 : ℝ)), f v = 0 ↔ y v.1 = v.2 := by
    simpa only [hf] using hs₀.eventually_apply_eq_iff_implicitFunction hn hi
  refine ⟨y, hy, ?_, hu⟩
  have hD : ContinuousAt D (p, 0) :=
    (hs₀.continuousAt_fderiv hn).clm_comp continuousAt_const
  have ht : Tendsto (fun z ↦ (z, y z)) (𝓝 p) (𝓝 (p, (0 : ℝ))) := by
    rw [← hy]
    exact tendsto_id.prodMk_nhds hc
  filter_upwards [he, ht.eventually hs, ht.eventually hu.eventually_nhds,
    ht.eventually (hD.eventually hi.eventually_nhds)] with z hz hsz huz hiz
  refine ⟨?_, hz⟩
  let Y := hsz.implicitFunction hn hiz
  have hY : Y z = y z := hsz.implicitFunction_apply_self hn hiz
  have hYs : ContDiffAt ℝ ∞ Y z := hsz.contDiffAt_implicitFunction hn hiz
  have hYt : Tendsto (fun a ↦ (a, Y a)) (𝓝 z) (𝓝 (z, y z)) := by
    rw [← hY]
    exact tendsto_id.prodMk_nhds hYs.continuousAt
  apply hYs.congr_of_eventuallyEq
  filter_upwards [hYt.eventually huz, hsz.eventually_apply_implicitFunction hn hiz]
    with a ha ha'
  exact ha.mp (ha'.trans hz)

/-- In complex flow coordinates, a nonzero imaginary derivative gives a
smooth height for each nearby level and transverse coordinate. The last
equivalence is uniqueness among all heights near the central one. -/
theorem exists_smooth_level_height (U : ℂ × E → ℝ)
    (hs : ∀ᶠ v in 𝓝 (0 : ℂ × E), ContDiffAt ℝ ∞ U v)
    (hd : fderiv ℝ U 0 (I, 0) ≠ 0) :
    ∃ y : ℝ × E → ℝ, y (U 0, 0) = 0 ∧
      (∀ᶠ p in 𝓝 (U 0, (0 : E)), ContDiffAt ℝ ∞ y p ∧ U (y p • I, p.2) = p.1) ∧
      ∀ᶠ v in 𝓝 ((U 0, (0 : E)), (0 : ℝ)), U (v.2 • I, v.1.2) = v.1.1 ↔ y v.1 = v.2 := by
  let p : (ℝ × E) × ℝ := ((U 0, 0), 0)
  let L : (ℝ × E) × ℝ →L[ℝ] ℂ × E :=
    ((ContinuousLinearMap.snd ℝ (ℝ × E) ℝ).smulRight I).prod
      ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ (ℝ × E) ℝ))
  let S : (ℝ × E) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ (ℝ × E) ℝ)
  let f := fun v ↦ U (L v) - S v
  have hL : L p = 0 := by
    change ((0 : ℝ) • I, (0 : E)) = 0
    rw [zero_smul]
    rfl
  have hf : f p = 0 := by
    unfold f
    rw [hL]
    exact sub_self _
  have ht : Tendsto L (𝓝 p) (𝓝 0) := hL ▸ L.continuous.continuousAt
  have hsf : ∀ᶠ v in 𝓝 p, ContDiffAt ℝ ∞ f v := by
    filter_upwards [ht.eventually hs] with v hv
    exact (hv.comp v L.contDiff.contDiffAt).sub S.contDiff.contDiffAt
  have hdf : fderiv ℝ f p (0, 1) ≠ 0 := by
    have hU : DifferentiableAt ℝ U (L p) := by
      rw [hL]
      exact hs.self_of_nhds.differentiableAt (by simp)
    have hA : L (0, 1) = (I, 0) := by
      change ((1 : ℝ) • I, (0 : E)) = _
      rw [one_smul]
    have hD := (hU.hasFDerivAt.comp p L.hasFDerivAt).sub S.hasFDerivAt
    change fderiv ℝ ((U ∘ L) - ⇑S) p (0, 1) ≠ 0
    rw [hD.fderiv, sub_apply, ContinuousLinearMap.comp_apply, hL,
      hA, show S (0, 1) = 0 from rfl, sub_zero]
    exact hd
  obtain ⟨y, hy, he, hu⟩ := exists_smooth_implicit f (U 0, 0) hf hsf hdf
  exact ⟨y, hy, he.mono fun _ h ↦ ⟨h.1, sub_eq_zero.mp h.2⟩,
    hu.mono fun _ h ↦ sub_eq_zero.symm.trans h⟩

end LeanGeometry.Kahler

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Closedness of first and second spatial derivatives

On an open coordinate set, convergence of the values is only needed
pointwise once the two derivative fields converge uniformly.
-/

public section

namespace LeanGeometry

open Filter Set
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform limits of the derivative and Hessian identify both jets of
the pointwise limit, with continuous second derivative. -/
theorem spatialJets_of_tendstoUniformlyOn {s : Set E} {f : ℕ → E → F} {g : E → F}
    {D : ℕ → E → E →L[ℝ] F} {D₂ : ℕ → E → E →L[ℝ] E →L[ℝ] F}
    {L : E → E →L[ℝ] F} {H : E → E →L[ℝ] E →L[ℝ] F} (hs : IsOpen s)
    (hf : ∀ n x, x ∈ s → HasFDerivAt (f n) (D n x) x)
    (hD : ∀ n x, x ∈ s → HasFDerivAt (D n) (D₂ n x) x)
    (hD₂ : ∀ n, ContinuousOn (D₂ n) s)
    (hg : ∀ x ∈ s, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hL : TendstoUniformlyOn D L atTop s)
    (hH : TendstoUniformlyOn D₂ H atTop s) :
    ∀ x ∈ s, ContDiffAt ℝ 2 g x ∧ HasFDerivAt g (L x) x ∧ HasFDerivAt L (H x) x := by
  have h₁ : ∀ x ∈ s, HasFDerivAt g (L x) x :=
    fun _ hx ↦ hasFDerivAt_of_tendstoUniformlyOn hs hL hf hg hx
  have h₂ : ∀ x ∈ s, HasFDerivAt L (H x) x :=
    fun _ hx ↦ hasFDerivAt_of_tendstoUniformlyOn hs hH hD (fun _ hy ↦ hL.tendsto_at hy) hx
  have hcont : ContinuousOn H s := hH.continuousOn (Eventually.of_forall hD₂).frequently
  have hL' : ContDiffOn ℝ 1 L s := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨fun x hx ↦ (h₂ x hx).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_zero.mpr hcont).congr (fun x hx ↦ (h₂ x hx).fderiv)⟩
  have hg' : ContDiffOn ℝ 2 g s := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨fun x hx ↦ (h₁ x hx).differentiableAt.differentiableWithinAt, by simp,
      hL'.congr (fun x hx ↦ (h₁ x hx).fderiv)⟩
  exact fun x hx ↦ ⟨hg'.contDiffAt (hs.mem_nhds hx), h₁ x hx, h₂ x hx⟩

end LeanGeometry

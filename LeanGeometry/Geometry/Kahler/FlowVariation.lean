module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # First variational equation of a flow in local coordinates

Differentiate the equation for the velocity in the initial point, then
use symmetry of the second derivative to recover the time derivative
of the differential. The velocity equation is only used at one time.
-/

public section
namespace LeanGeometry.Kahler

open Filter
open scoped Topology

/-- If nearby trajectories have velocity `G` at time `t`, the differential
of the time map satisfies the linearized equation at `t`. -/
theorem hasDerivAt_flow_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (G : E → E) {t : ℝ} {x : E}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, x))
    (hG : DifferentiableAt ℝ G (F t x))
    (h : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s ↦ F s y) (G (F t y)) t) (v : E) :
    HasDerivAt (fun s ↦ fderiv ℝ (F s) x v) (fderiv ℝ G (F t x) (fderiv ℝ (F t) x v)) t := by
  let H := Function.uncurry F
  let D := fderiv ℝ H
  let A := fderiv ℝ D (t, x)
  have hd := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hA (w : ℝ × E) : HasFDerivAt (fun p ↦ D p w) (A.flip w) (t, x) := by
    simpa [A, D, H] using hd.clm_apply (hasFDerivAt_const w (t, x))
  have hs (s : ℝ) (hs : DifferentiableAt ℝ H (s, x)) :
      HasFDerivAt (F s) ((D (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    hs.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)
  have hnear : ∀ᶠ p in 𝓝 (t, x), DifferentiableAt ℝ H p :=
    (hF.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt two_ne_zero
  have hv : (fun y ↦ D (t, y) (1, 0)) =ᶠ[𝓝 x] G ∘ F t := by
    have ht := (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).continuousAt
    filter_upwards [h, ht.eventually hnear] with y hy hy'
    have hty : DifferentiableAt ℝ H (t, y) := hy'
    have hdty := hty.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y)
    have htv : HasDerivAt (fun s ↦ F s y) (D (t, y) (1, 0)) t := hdty.hasDerivAt
    exact htv.unique hy
  have hc := hG.hasFDerivAt.comp x (hs t hnear.self_of_nhds).differentiableAt.hasFDerivAt
  have he := ((hA (1, 0)).comp x (hasFDerivAt_prodMk_right t x)).unique
    (hc.congr_of_eventuallyEq hv)
  have he' : A (0, v) (1, 0) = fderiv ℝ G (F t x) (fderiv ℝ (F t) x v) :=
    DFunLike.congr_fun he v
  have hsym : A (1, 0) (0, v) = A (0, v) (1, 0) :=
    (hF.isSymmSndFDerivAt (by simp)).eq _ _
  rw [← he', ← hsym]
  apply ((hA (0, v)).comp t (hasFDerivAt_prodMk_left t x)).hasDerivAt.congr_of_eventuallyEq
  have ht := (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).continuousAt
  filter_upwards [ht.eventually hnear] with s hs'
  rw [(hs s hs').fderiv]
  rfl

end LeanGeometry.Kahler

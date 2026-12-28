module

import LeanGeometry.Geometry.Kahler.FlowVariation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Util.AssertNoSorry

/-! # Variation of a flow with respect to its initial point -/

open LeanGeometry.Kahler Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

example (F : ℝ → E → E) (G : E → E) {t : ℝ} {x : E}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, x))
    (hG : DifferentiableAt ℝ G (F t x))
    (h : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s ↦ F s y) (G (F t y)) t) (v : E) :
    HasDerivAt (fun s ↦ fderiv ℝ (F s) x v) (fderiv ℝ G (F t x) (fderiv ℝ (F t) x v)) t :=
  hasDerivAt_flow_fderiv F G hF hG h v

-- The Euler vector field generates dilations in any real normed space.
example (t : ℝ) (x v : E) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun y : E ↦ Real.exp s • y) x v) (Real.exp t • v) t := by
  let F : ℝ → E → E := fun s y ↦ Real.exp s • y
  have hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, x) :=
    contDiffAt_fst.exp.smul contDiffAt_snd
  have hv := hasDerivAt_flow_fderiv F id hF differentiableAt_id
    (Eventually.of_forall fun y ↦ (Real.hasDerivAt_exp t).smul_const y) v
  have hx : HasFDerivAt (F t) (Real.exp t • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul _
  rw [fderiv_id, hx.fderiv] at hv
  exact hv

assert_no_sorry LeanGeometry.Kahler.hasDerivAt_flow_fderiv

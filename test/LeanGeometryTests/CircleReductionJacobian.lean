module

import LeanGeometry.Geometry.Kahler.CircleReductionJacobian
import LeanGeometry.Geometry.Kahler.CircleReductionPotential
import LeanGeometry.Geometry.Kahler.ChartSolitonPotential
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex Filter
open scoped ContDiff Manifold Topology

section
variable {n : ℕ} {G : (Fin n → ℂ) → (Fin n → ℂ)} {P : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}

example : logJacobianNormSq G z =
    Real.log (Complex.normSq (LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap).det) := rfl

example (hG : ContDiffAt ℂ ω G z) :
    ContDiffAt ℂ ω (fun p ↦ (LinearMap.toMatrix' (fderiv ℂ G p).toLinearMap).det) z :=
  contDiffAt_det_fderiv hG

example (hi : (fderiv ℂ G z).IsInvertible) :
    IsUnit (LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap) :=
  isUnit_toMatrix_fderiv hi

example (hi : (fderiv ℂ G z).IsInvertible) :
    (LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap).det ≠ 0 :=
  det_fderiv_ne_zero hi

example (hG : ContDiffAt ℂ ω G z) (hi : (fderiv ℂ G z).IsInvertible) :
    ContDiffAt ℝ ∞ (logJacobianNormSq G) z :=
  contDiffAt_logJacobianNormSq hG hi

example (hG : ContDiffAt ℂ ω G z) (hi : (fderiv ℂ G z).IsInvertible)
    (hP : ContDiffAt ℝ 2 P (G z)) :
    localDDC (P ∘ G - logJacobianNormSq G) z =
      (localDDC P (G z)).compContinuousLinearMap (fderiv ℝ G z) :=
  localDDC_comp_sub_logJacobianNormSq hG hi hP

end

variable {m : ℕ} {y : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ}
local notation "W" => (Fin (m + 1) → ℂ)
local notation "η" => (Pi.single 0 1 : W)

-- The unit-scale soliton potential first changes to flow coordinates,
-- then restricts to the real section of a level.
example {X : Type*} [TopologicalSpace X] [ChartedSpace W X] [IsManifold 𝓘(ℂ, W) ω X]
    {w : ↥(closedForms (m + 1) X)} (hw : IsPositiveForm w)
    {f : C^∞⟮𝓘(ℝ, W), X; ℝ⟯} (hs : hw.ricci + ddC (m + 1) X f = w)
    (e : Chart (m + 1) X) (s : ℝ) (hy : ContDiffAt ℝ 2 y z) (G : W → W)
    (hG : ContDiffAt ℂ ω G (circleReductionSection y z))
    (hi : (fderiv ℂ G (circleReductionSection y z)).IsInvertible)
    (hz : G (circleReductionSection y z) ∈ e.val.target) :
    let P := fun v ↦ f (e.val.symm v) - Real.log (metricMatrix w e v).det.re
    let F := P ∘ G - logJacobianNormSq G
    (∀ᶠ x in 𝓝 z, fderiv ℝ F (circleReductionSection y x) η = 0 ∧
      fderiv ℝ F (circleReductionSection y x) (I • η) = -(2 * s)) →
    localDDC (F ∘ circleReductionSection y + (2 * s) • y) z =
      (w.val e (G (circleReductionSection y z))).compContinuousLinearMap
        (fderiv ℝ (G ∘ circleReductionSection y) z) := by
  intro P F hd
  obtain ⟨hP, hp⟩ := hw.chart_soliton_potential hs e
  have h : ContDiffAt ℝ 2 P (G (circleReductionSection y z)) :=
    ((hP _ hz).contDiffAt (e.val.open_target.mem_nhds hz)).of_le (by simp)
  have hg := (hG.of_le (m := 2) (by simp)).restrict_scalars ℝ
  have hF : ContDiffAt ℝ 2 F (circleReductionSection y z) :=
    (h.comp _ hg).sub ((contDiffAt_logJacobianNormSq hG hi).of_le (by simp))
  rw [localDDC_circleReductionSection (2 * s) hy hF hd]
  unfold F
  rw [localDDC_comp_sub_logJacobianNormSq hG hi h, hp _ hz,
    fderiv_comp z (hg.differentiableAt two_ne_zero)
      ((contDiffAt_circleReductionSection hy).differentiableAt two_ne_zero)]
  rfl

assert_no_sorry LeanGeometry.Kahler.logJacobianNormSq
assert_no_sorry LeanGeometry.Kahler.contDiffAt_det_fderiv
assert_no_sorry LeanGeometry.Kahler.isUnit_toMatrix_fderiv
assert_no_sorry LeanGeometry.Kahler.det_fderiv_ne_zero
assert_no_sorry LeanGeometry.Kahler.contDiffAt_logJacobianNormSq
assert_no_sorry LeanGeometry.Kahler.localDDC_comp_sub_logJacobianNormSq

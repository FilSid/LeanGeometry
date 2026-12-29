module

import LeanGeometry.Analysis.PDE.FlatJetHessian
import Mathlib.Util.AssertNoSorry

open LeanGeometry

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {B : F → H →L[ℝ] H →L[ℝ] ℝ} {G : E → F} {D : E → H} {z : E}

assert_no_sorry LeanGeometry.sndFDeriv_flat_bilinear

example (hB : ContDiffAt ℝ 2 B (G z)) (hG : ContDiffAt ℝ 2 G z) (hD : ContDiffAt ℝ 2 D z)
    (h0 : fderiv ℝ G z = 0) (v : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ B (G x) (D x) (D x))) z v v =
      fderiv ℝ B (G z) (fderiv ℝ (fderiv ℝ G) z v v) (D z) (D z) +
      B (G z) (fderiv ℝ (fderiv ℝ D) z v v) (D z) +
      B (G z) (D z) (fderiv ℝ (fderiv ℝ D) z v v) +
      2 * B (G z) (fderiv ℝ D z v) (fderiv ℝ D z v) :=
  sndFDeriv_flat_bilinear hB hG hD h0 v

-- At a zero of the field, positivity at the center alone suffices.
example (hB : ContDiffAt ℝ 2 B (G z)) (hG : ContDiffAt ℝ 2 G z) (hD : ContDiffAt ℝ 2 D z)
    (h0 : fderiv ℝ G z = 0) (hz : D z = 0) (hp : ∀ u, 0 ≤ B (G z) u u) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ (fun x ↦ B (G x) (D x) (D x))) z v v := by
  rw [sndFDeriv_flat_bilinear hB hG hD h0]
  simpa [hz] using mul_nonneg zero_le_two (hp (fderiv ℝ D z v))

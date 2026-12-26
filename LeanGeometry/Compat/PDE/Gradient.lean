/-
Adapted by LeanGeometry from the statements and conventions of EllipticRegularityLean
by Scott Armstrong, Tuomo Kuusi and Amélie Loher, Apache-2.0.
Source 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002. See docs/elliptic-integration.md
for the original paths, proof changes and compatibility limits.
-/
module

public import LeanGeometry.Compat.PDE.Euclidean
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Directional derivatives in native coordinates

Recover the classical gradient of EllipticRegularityLean,
PDEFoundation/Sobolev/ClassicalGradient.lean at 1e29da02.
-/

@[expose] public section

namespace PDE

/-- All coordinate derivatives as a vector in the original carrier. -/
noncomputable def classicalGradient {d : ℕ} (f : Vec d → ℝ) (x : Vec d) : Vec d :=
  fun i => (fderiv ℝ f x) (basisVec i)

@[simp]
theorem classicalGradient_apply {d : ℕ} (f : Vec d → ℝ) (x : Vec d) (i : Fin d) :
    classicalGradient f x i = (fderiv ℝ f x) (basisVec i) := rfl

theorem ContinuousLinearMap.apply_eq_vecDot_basisValues
    {d : ℕ} (L : Vec d →L[ℝ] ℝ) (v : Vec d) :
    L v = vecDot (fun i => L (basisVec i)) v := by
  have h := congrArg L (sum_smul_basisVec v)
  simpa [vecDot, mul_comm] using h.symm

theorem fderiv_apply_eq_vecDot_classicalGradient {d : ℕ} (f : Vec d → ℝ) (x v : Vec d) :
    (fderiv ℝ f x) v = vecDot (classicalGradient f x) v :=
  ContinuousLinearMap.apply_eq_vecDot_basisValues (fderiv ℝ f x) v

theorem abs_fderiv_apply_le_vecEuclideanNorm_gradient_mul {d : ℕ}
    (f : Vec d → ℝ) (x v : Vec d) :
    |(fderiv ℝ f x) v| ≤ vecEuclideanNorm (classicalGradient f x) * vecEuclideanNorm v := by
  rw [fderiv_apply_eq_vecDot_classicalGradient]
  exact abs_vecDot_le_vecEuclideanNorm_mul (classicalGradient f x) v

theorem ContDiff.continuous_classicalGradient {d : ℕ} {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (classicalGradient f) :=
  continuous_pi fun _ => (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

end PDE

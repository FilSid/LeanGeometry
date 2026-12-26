/-
Adapted by LeanGeometry from the statements and conventions of EllipticRegularityLean
by Scott Armstrong, Tuomo Kuusi and Amélie Loher, Apache-2.0.
Source 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002. See docs/elliptic-integration.md
for the original paths, proof changes and compatibility limits.
-/
module

public import LeanGeometry.Analysis.PDE.Euclidean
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

theorem ContDiff.continuous_classicalGradient {d : ℕ} {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (classicalGradient f) :=
  continuous_pi fun _ => (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

end PDE

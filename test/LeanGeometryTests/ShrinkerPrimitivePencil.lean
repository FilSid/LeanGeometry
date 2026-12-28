module

import LeanGeometry.Geometry.Kahler.PrimitivePencil
import Mathlib.Util.AssertNoSorry

/-! # Differentiating a multilinear family without topological input -/

open LeanGeometry.Kahler Function
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E]

example {𝕜 : Type*} [Field 𝕜] [Module 𝕜 E]
    (T : (ι → E) →ₘₗ[𝕜] 𝕜) (S : Finset ι) (t : 𝕜) (A B : ι → E) :
    T (S.piecewise (t • B) A) = t ^ S.card * T (S.piecewise B A) :=
  multilinear_piecewise_smul T S t A B

assert_no_sorry LeanGeometry.Kahler.multilinear_piecewise_smul

example [Module ℝ E] (T : (ι → E) →ₘₗ[ℝ] ℝ)
    (A B : ι → E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ T (A + s • B))
      (∑ i, T (update (A + t • B) i (B i))) t :=
  hasDerivAt_multilinear_line T A B t

assert_no_sorry LeanGeometry.Kahler.hasDerivAt_multilinear_line

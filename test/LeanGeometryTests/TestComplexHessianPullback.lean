module

import LeanGeometry.Bridges.Kahler.TestComplexHessianPullback
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open Filter TestFunction TopologicalSpace ContinuousAlternatingMap
open scoped Topology ContDiff Distributions

variable {m n k : ℕ} {U : Opens (Fin m → ℂ)} {V : Opens (Fin n → ℂ)}
local notation "E" => (Fin m → ℂ)
local notation "G" => (Fin n → ℂ)

open scoped Manifold

-- Apply the result to an actual holomorphic change of covering coordinates.
example {F : E → E} {z : E} (hF : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω F z)
    {W : Opens E} {θ : 𝓓(U, E [⋀^Fin k]→L[ℝ] ℂ)} {η : 𝓓(W, E [⋀^Fin k]→L[ℝ] ℂ)}
    (he : ∀ᶠ x in 𝓝 z, θ x = (η (F x)).compContinuousLinearMap (fderiv ℝ F x)) :
    testDDC U k θ z = (testDDC W k η (F z)).compContinuousLinearMap (fderiv ℝ F z) :=
  testDDC_pullback (hF.contMDiffAt.contDiffAt.of_le (by simp)) he

assert_no_sorry testDDC_pullback

end LeanGeometry.Kahler

namespace LeanGeometry.Kahler

open Filter TestFunction TopologicalSpace ContinuousAlternatingMap
open scoped Topology ContDiff Distributions

variable {m n k : ℕ} {U : Opens (Fin m → ℂ)} {V : Opens (Fin n → ℂ)}
local notation "E" => (Fin m → ℂ)
local notation "G" => (Fin n → ℂ)

example {P : E → G} {z : E} (hP : ContDiffAt ℂ 2 P z)
    {θ : 𝓓(U, E [⋀^Fin k]→L[ℝ] ℂ)} {R : G → G [⋀^Fin k]→L[ℝ] ℂ}
    (hR : ContDiffOn ℝ ∞ R V) (hz : P z ∈ V)
    (he : ∀ᶠ x in 𝓝 z, θ x = (R (P x)).compContinuousLinearMap (fderiv ℝ P x))
    (v : Fin (k + 2) → E) :
    testDDC U k θ z v = formDDC R (P z) (fderiv ℝ P z ∘ v) := by
  rw [testDDC_pullback_form hP ((hR.contDiffAt (V.isOpen.mem_nhds hz)).of_le (by simp)) he,
    compContinuousLinearMap_apply]

example {P : E → G} {z : E} (hP : ContDiffAt ℂ 2 P z)
    {R S : G → G [⋀^Fin k]→L[ℝ] ℂ} (hR : ContDiffAt ℝ 2 R (P z))
    (hS : ContDiffAt ℝ 2 S (P z))
    (he : ∀ᶠ x in 𝓝 z, (R (P x)).compContinuousLinearMap (fderiv ℝ P x) =
      (S (P x)).compContinuousLinearMap (fderiv ℝ P x))
    (v : Fin (k + 2) → E) :
    formDDC R (P z) (fderiv ℝ P z ∘ v) = formDDC S (P z) (fderiv ℝ P z ∘ v) :=
  congrArg (fun A ↦ A v) (formDDC_pullback_congr hP hP hR hS he)

example {F : E → G} {z : E} (hF : ContDiffAt ℂ 2 F z)
    {θ : 𝓓(U, E [⋀^Fin k]→L[ℝ] ℂ)} {η : 𝓓(V, G [⋀^Fin k]→L[ℝ] ℂ)}
    (he : ∀ᶠ x in 𝓝 z, θ x = (η (F x)).compContinuousLinearMap (fderiv ℝ F x)) :
    testDDC U k θ z = (testDDC V k η (F z)).compContinuousLinearMap (fderiv ℝ F z) :=
  testDDC_pullback hF he

assert_no_sorry formDDC
assert_no_sorry formDDC_pullback_congr
assert_no_sorry testDDC_eq_formDDC
assert_no_sorry formDDC_pullback
assert_no_sorry testDDC_pullback_form

end LeanGeometry.Kahler

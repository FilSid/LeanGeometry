module

import LeanGeometry.Geometry.Kahler.GradientField
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Bundle Filter
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example [T2Space X] (hw : IsPositiveForm w) (t p : FunR)
    (ht : HasCompactSupport (t : X → ℝ)) (a : X) {z : V} (hz : z ∈ (chartAt V a).target) :
    let U : Cₛ^∞⟮J; E, (TangentSpace J : X → Type _)⟯ := hw.scaledGradientField t p
    HasCompactSupport U ∧
    (fun y : E ↦ (trivializationAt E (TangentSpace J) a
      ⟨(extChartAt J a).symm y, U ((extChartAt J a).symm y)⟩).2)
    =ᶠ[𝓝 (euclideanModelEquiv n z)]
      euclideanModelEquiv n ∘ (fun y ↦ t ((chartAt V a).symm y) •
        hw.chartGradient p (achart V a) y) ∘ (euclideanModelEquiv n).symm :=
  ⟨hw.scaledGradientField_hasCompactSupport t p ht, hw.scaledGradientField_model_germ t p a hz⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.scaledGradientField
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.scaledGradientField_hasCompactSupport
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.scaledGradientField_model_germ

example (hw : IsPositiveForm w) (f : FunR) (x : X) :
    hw.scaledGradientField (ContMDiffMap.const 1) f x =
      (euclideanModelEquiv n (hw.chartGradient f (achart V x) (chartAt V x x)) :
        TangentSpace J x) := by
  rw [hw.scaledGradientField_apply, show (ContMDiffMap.const 1 : FunR) x = 1 from rfl, one_smul]

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.scaledGradientField_apply

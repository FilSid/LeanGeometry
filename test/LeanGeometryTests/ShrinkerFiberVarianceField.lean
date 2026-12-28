module

import LeanGeometry.Geometry.Kahler.FiberVarianceField
import Mathlib.Util.AssertNoSorry

open KAWA Bundle Filter LeanGeometry.Kahler
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (hw : IsPositiveForm w) (t u : FunC) (s : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) :
    IsSmoothChartField (fun e z ↦ Real.exp (s (e.val.symm z)) •
      (star (t (e.val.symm z)) • hw.chartBarGradient u e z)) :=
  (hw.isSmoothChartField_conj_barGradient t u).reweight s

example {Z : Chart n X → V → V} (hZ : IsSmoothChartField Z)
    (a : X) {z : V} (hz : z ∈ (chartAt V a).target) :
    (fun y : E ↦ (trivializationAt E (TangentSpace J) a
      ⟨(extChartAt J a).symm y, hZ.sectionOfField ((extChartAt J a).symm y)⟩).2)
    =ᶠ[𝓝 (euclideanModelEquiv n z)]
      euclideanModelEquiv n ∘ Z (achart V a) ∘ (euclideanModelEquiv n).symm :=
  hZ.sectionOfField_model_germ a hz

assert_no_sorry LeanGeometry.Kahler.IsSmoothChartField
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.isSmoothChartField_conj_barGradient
assert_no_sorry LeanGeometry.Kahler.IsSmoothChartField.reweight
assert_no_sorry LeanGeometry.Kahler.IsSmoothChartField.sectionOfField
assert_no_sorry LeanGeometry.Kahler.IsSmoothChartField.sectionOfField_model_germ

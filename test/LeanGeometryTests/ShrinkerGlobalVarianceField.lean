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

example {Z : Chart n X → V → V} (hZ : IsSmoothChartField Z) (x : X) :
    hZ.sectionOfField x =
      (euclideanModelEquiv n (Z (achart V x) (chartAt V x x)) : TangentSpace J x) :=
  hZ.sectionOfField_apply x

assert_no_sorry LeanGeometry.Kahler.IsSmoothChartField.sectionOfField_apply

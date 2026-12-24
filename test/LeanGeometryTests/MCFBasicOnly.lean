module

import LeanGeometry.MeanCurvatureFlow.Basic
import Mathlib.Util.AssertNoSorry

/-! The general equation requires neither compactness nor a signed normal. -/
open LeanGeometry.GMT.MeanCurvatureFlow Function Set Topology
open scoped Manifold ContDiff

local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "I(" n ")" => 𝓘(ℝ, V(n))
local notation "X(" n ")" => (Fin n → ℝ)
local notation "D(" n ")" => 𝓘(ℝ, X(n))

example {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
    [IsManifold I(n) ∞ P] {U : Set ℝ} (A : GeneralSmoothFlow n P U)
    {t : ℝ} (ht : t ∈ U) (c : X(n) → P) (hc : ContMDiff D(n) I(n) ∞ c)
    (ho : IsOpenEmbedding c)
    (hi : ∃ u : P → X(n), LeftInverse u c ∧ ContMDiffOn I(n) D(n) ∞ u (range c))
    (x : X(n)) :
    let f := fun y ↦ A.position (t, c y)
    let e := fun i : Fin n ↦ Pi.single i (1 : ℝ)
    let L := Submodule.span ℝ (range fun i ↦ fderiv ℝ f x (e i))
    Lᗮ.starProjection (deriv (fun s ↦ A.position (s, c x)) t) =
      LeanGeometry.Ilmanen1995.chartMeanCurvatureVector f e x :=
  A.normal_velocity t ht c hc ho hi x

assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.normal_velocity

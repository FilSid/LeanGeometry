module

public import Mathlib.Geometry.Manifold.Immersion
public import LeanGeometry.Ilmanen1995.VectorFirstVariation

/-! # Smooth immersed mean curvature flows

The evolving immersion has normal velocity equal to its trace mean curvature
vector. The equation is expressed in every smooth material chart. The material
velocity may have a tangential component and no global normal is chosen.
-/

namespace LeanGeometry.GMT.MeanCurvatureFlow

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

noncomputable section
local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "I(" n ")" => 𝓘(ℝ, V(n))
local notation "X(" n ")" => (Fin n → ℝ)
local notation "D(" n ")" => 𝓘(ℝ, Fin n → ℝ)

/-- A smooth immersed hypersurface flow with arbitrary material
parametrization. Its normal velocity equals the induced trace mean curvature
vector, with no global choice of unit normal. -/
public structure GeneralSmoothFlow (n : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace V(n) P] [IsManifold I(n) ∞ P] (U : Set ℝ) where
  position : ℝ × P → V(n+1)
  smooth_position : ContMDiffOn (𝓘(ℝ, ℝ).prod I(n)) I(n+1) ∞ position (U ×ˢ univ)
  immersion : ∀ t ∈ U, Manifold.IsImmersion I(n) I(n+1) ∞ (fun p ↦ position (t,p))
  normal_velocity : ∀ t ∈ U, ∀ (c : X(n) → P), ContMDiff D(n) I(n) ∞ c →
    IsOpenEmbedding c →
    (∃ u : P → X(n), LeftInverse u c ∧ ContMDiffOn I(n) D(n) ∞ u (range c)) → ∀ x,
    let f := fun y ↦ position (t, c y)
    let e := fun i : Fin n ↦ Pi.single i (1 : ℝ)
    let L := Submodule.span ℝ (range fun i ↦ fderiv ℝ f x (e i))
    Lᗮ.starProjection (deriv (fun s ↦ position (s,c x)) t) =
      Ilmanen1995.chartMeanCurvatureVector f e x

end
end LeanGeometry.GMT.MeanCurvatureFlow

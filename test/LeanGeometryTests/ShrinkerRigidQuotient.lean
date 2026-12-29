module

import LeanGeometry.Bridges.Kahler.RigidQuotient
import Mathlib.Util.AssertNoSorry

/-! # Rigidity for an arbitrary finite quotient and for a product isometry -/

open LeanGeometry.Kahler
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

universe u
local notation "R(" m ")" => EuclideanSpace ℝ (Fin m)
local notation "P(" J "," m ")" => ModelWithCorners.prod J 𝓘(ℝ, R(m))

variable {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {I : ModelWithCorners ℝ F K}
    {X : Type u} [TopologicalSpace X] [ChartedSpace K X] [IsManifold I ∞ X]
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {Y : Type u} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold J ∞ Y] [T2Space Y] [BoundarylessManifold J Y] {m : ℕ} {c : ℝ}

example (g : SmoothRiemannianMetric I X) (gY : SmoothRiemannianMetric J Y)
    (hEin : ∀ y (u v : TangentSpace J y), ricciTensor gY y u v = c * gY.inner y u v)
    (G : Type) [Group G] [Finite G] [MulAction G (Y × R(m))]
    (q : Y × R(m) → X) (hq : IsQuotientCoveringMap q G) (hf : IsLocalDiffeomorph P(J,m) I ∞ q)
    (hi : ∀ p u v, (SmoothRiemannianMetric.prod gY (euclideanMetric (E := R(m)))).inner p u v =
      g.inner (q p) (mfderiv P(J,m) I q p u) (mfderiv P(J,m) I q p v)) :
    IsRigid g :=
  ⟨m, E, inferInstance, inferInstance, inferInstance, inferInstance, H, inferInstance,
    J, Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, gY, c,
    G, inferInstance, inferInstance, inferInstance, q, hEin, hq, hf, hi⟩

example (g : SmoothRiemannianMetric I X) (gY : SmoothRiemannianMetric J Y)
    (hEin : ∀ y (u v : TangentSpace J y), ricciTensor gY y u v = c * gY.inner y u v)
    (D : (Y × R(m)) ≃ₘ⟮P(J,m), I⟯ X)
    (hi : ∀ p u v, (SmoothRiemannianMetric.prod gY (euclideanMetric (E := R(m)))).inner p u v =
      g.inner (D p) (mfderiv P(J,m) I D p u) (mfderiv P(J,m) I D p v)) :
    IsRigid g :=
  IsRigid.of_product_diffeomorph g gY hEin D hi

example [FiniteDimensional ℝ F] [T2Space X] {g : SmoothRiemannianMetric I X} (hr : IsRigid g) :
    ∃ c : ℝ, ∀ x, metricScalarAt g x = c :=
  hr.exists_constant_scalar

assert_no_sorry LeanGeometry.Kahler.IsRigid
assert_no_sorry LeanGeometry.Kahler.IsRigid.of_product_diffeomorph
assert_no_sorry LeanGeometry.Kahler.IsRigid.exists_constant_scalar

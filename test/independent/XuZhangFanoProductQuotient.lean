import LeanGeometry.Bridges.Kahler.RigidQuotient

open LeanGeometry.Kahler DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
universe u
local notation "R(" m ")" => EuclideanSpace ℝ (Fin m)
local notation "I(" m ")" => 𝓘(ℝ, R(m))
variable {r k n : ℕ} {Y X : Type u} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace R(r) Y] [ChartedSpace R(n) X]
  [IsManifold I(r) ∞ Y] [IsManifold I(n) ∞ X] [T2Space Y] [T2Space X]
  (g : SmoothRiemannianMetric I(n) X) (h : SmoothRiemannianMetric I(r) Y)
  {s : ℝ} (he : ∀ y (u v : TangentSpace I(r) y), ricciTensor h y u v = s * h.inner y u v)
local notation "P" => ModelWithCorners.prod I(r) I(k)

include he in
example {G : Type} [Group G] [Finite G] [MulAction G (Y × R(k))]
    (q : Y × R(k) → X)
    (hcover : IsQuotientCoveringMap q G)
    (hloc : IsLocalDiffeomorph P I(n) ∞ q)
    (hi : ∀ p u v, (h.prod (euclideanMetric (E := R(k)))).inner p u v =
      g.inner (q p) (mfderiv P I(n) q p u) (mfderiv P I(n) q p v)) :
    IsRigid g ∧ ∃ c : ℝ, ∀ x, metricScalarAt g x = c := by
  have hr : IsRigid g :=
    ⟨k, R(r), inferInstance, inferInstance, inferInstance, inferInstance, R(r), inferInstance,
      I(r), Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h, s,
      G, inferInstance, inferInstance, inferInstance, q, he, hcover, hloc, hi⟩
  exact ⟨hr, hr.exists_constant_scalar⟩

include he in
example (D : (Y × R(k)) ≃ₘ⟮P, I(n)⟯ X)
    (hi : ∀ p u v, (h.prod (euclideanMetric (E := R(k)))).inner p u v =
      g.inner (D p) (mfderiv P I(n) D p u) (mfderiv P I(n) D p v)) :
    IsRigid g :=
  IsRigid.of_product_diffeomorph g h he D hi

#print axioms LeanGeometry.Kahler.IsRigid
#print axioms IsRigid.of_product_diffeomorph
#print axioms IsRigid.exists_constant_scalar

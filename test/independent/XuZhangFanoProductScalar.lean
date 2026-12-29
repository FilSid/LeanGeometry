import LeanGeometry.Bridges.Kahler.EinsteinProductScalar
import LeanGeometry.Bridges.Kahler.LocalIsometryScalar
import LeanGeometry.Bridges.Kahler.RealProductDiffeomorphism
open KAWA LeanGeometry.Kahler DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

section Scalar
variable {m k d : ℕ} {N Y : Type*}
local notation "U(" m ")" => EuclideanSpace ℝ (Fin m)
local notation "I(" m ")" => 𝓘(ℝ, U(m))
local notation "P" => ModelWithCorners.prod I(m) I(k)
variable [TopologicalSpace N] [ChartedSpace U(m) N] [IsManifold I(m) ∞ N] [T2Space N]
  [TopologicalSpace Y] [ChartedSpace U(d) Y] [IsManifold I(d) ∞ Y] [T2Space Y]

example (g : SmoothRiemannianMetric I(m) N) (h : SmoothRiemannianMetric I(d) Y)
    (p : N × U(k) → Y) (hp : IsLocalDiffeomorph P I(d) ∞ p)
    (hmetric : ∀ x (u v : TangentSpace P x),
      (g.prod (euclideanMetric (E := U(k)))).inner x u v =
      h.inner (p x) (mfderiv P I(d) p x u) (mfderiv P I(d) p x v))
    (x : N × U(k)) (s : ℝ)
    (he : ∀ u v : TangentSpace I(m) x.1, ricciTensor g x.1 u v = s * g.inner x.1 u v) :
    metricScalarAt h (p x) = (m : ℝ) * s := by
  rw [← metricScalarAt_eq_of_local_isometry _ h p hp hmetric x,
    metricScalarAt_prod_euclidean_eq_finrank_mul_of_ricci_eq g x he,
    finrank_euclideanSpace_fin]
end Scalar

section Product
attribute [local instance] realEuclideanModel_manifold
local notation "V(" n ")" => (Fin n → ℂ)
local notation "R(" n ")" => EuclideanSpace ℝ (Fin (2 * n))
local notation "J(" n ")" => realEuclideanModel n
variable {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] [T2Space N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
  {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
local notation "P" => ModelWithCorners.prod J(m) 𝓘(ℝ, R(k))

example (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w) (hb : IsPositiveForm b) :
    ∃ D : X ≃ₘ⟮J(n), P⟯ N × R(k),
    (∀ x, (D x).1 = (φ x).2) ∧ (∀ x, ‖(D x).2‖ ^ 2 = ∑ i, ‖(φ x).1 i‖ ^ 2) ∧
    ∀ y u v, (SmoothRiemannianMetric.prod (realMetricOfPositive b hb) (euclideanMetric (E := R(k)))).inner y u v =
      (realMetricOfPositive w hw).inner (D.symm y)
        (mfderiv P J(n) D.symm y u) (mfderiv P J(n) D.symm y v) :=
  h.exists_real_product_diffeomorph hw hb
end Product

#print axioms riemannOp_eq_curvatureTensor
#print axioms ricciTensor_eq_leviCivitaConnection_ricciTensor
#print axioms metricScalarAt_eq_scalarCurvature
#print axioms metricScalarAt_prod
#print axioms metricScalarAt_euclideanMetric
#print axioms metricScalarAt_eq_finrank_mul_of_ricci_eq
#print axioms metricScalarAt_prod_euclidean_eq_finrank_mul_of_ricci_eq
#print axioms metricScalarAt_eq_of_local_isometry
#print axioms LeanGeometry.exists_diffeomorph_of_homeomorph_inner
#print axioms IsRealProduct.contMDiffAt_inner
#print axioms IsRealProduct.exists_diffeomorph
#print axioms IsHolomorphicProduct.exists_real_product_diffeomorph

module

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Metric.Product
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import DifferentialGeometry.Geometry.Curvature.CurvatureRicciContraction
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-! # Scalar curvature of Riemannian products

The DifferentialGeometry and TauCeti contractions use the same Riemann
tensor and the same metric. Their agreement transfers TauCeti's product
and Euclidean scalar-curvature formulas to the DifferentialGeometry metric.
-/

public section
noncomputable section

open Bundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- The DifferentialGeometry endomorphism-valued Riemann operator and the
TauCeti Riemann tensor evaluate to the same vector. -/
theorem riemannOp_eq_curvatureTensor
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (x : M) (u v w : TangentSpace I x) :
    riemannOp cov x u v w = cov.curvatureTensor x u v w := by
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x w
  rw [← hX, ← hY, ← hZ, riemannOp_apply_smooth cov X.contMDiff Y.contMDiff Z.contMDiff,
    cov.curvatureTensor_apply x X.contMDiff Y.contMDiff Z.contMDiff, riemannSec_def,
    CovariantDerivative.curvatureOperator_apply]
  rfl

/-- Both Ricci tensors are the trace of the same curvature endomorphism. -/
theorem ricciTensor_eq_leviCivitaConnection_ricciTensor
    (g : SmoothRiemannianMetric I M) (x : M) (u v : TangentSpace I x) :
    ricciTensor g x u v = (leviCivitaConnection g).ricciTensor x u v := by
  rw [ricciTensor_apply, CovariantDerivative.ricciTensor_apply]
  congr 1
  apply LinearMap.ext
  intro w
  rw [ricciEndo_apply, LinearMap.flip_apply, LinearMap.flip_apply,
    riemannOp_eq_curvatureTensor]

/-- Agreement between DifferentialGeometry's scalar curvature and TauCeti's
scalar curvature for the same smooth metric. -/
theorem metricScalarAt_eq_scalarCurvature (g : SmoothRiemannianMetric I M) (x : M) :
    metricScalarAt g x = g.scalarCurvature x := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb (i j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j
  rw [metricScalarAt_eq_sum_ricciTensor_orthonormal g b.toBasis hb,
    Bundle.ContMDiffRiemannianMetric.scalarCurvature_def]
  change (∑ i, ricciTensor g x (b i) (b i)) = (leviCivitaConnection g).scalarCurvature x
  rw [CovariantDerivative.scalarCurvature_eq_sum _ x b]
  exact Finset.sum_congr rfl fun i _ ↦ ricciTensor_eq_leviCivitaConnection_ricciTensor g x _ _

/-- The scalar curvature of a product metric is the sum of the scalar curvatures of its factors. -/
theorem metricScalarAt_prod
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N]
    [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N] [BoundarylessManifold J N]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (p : M × N) :
    metricScalarAt (g.prod h) p = metricScalarAt g p.1 + metricScalarAt h p.2 := by
  have hprod : g.prod h = g.prodTangentSpace h := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [SmoothRiemannianMetric.prod_inner, Bundle.ContMDiffRiemannianMetric.prodTangentSpace_inner,
      TauCeti.Manifold.tangentSpaceProdEquiv_apply, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  simp only [metricScalarAt_eq_scalarCurvature, hprod,
    Bundle.ContMDiffRiemannianMetric.scalarCurvature_prodTangentSpace]

/-- The standard metric on a finite-dimensional real inner product space has zero scalar
curvature. -/
theorem metricScalarAt_euclideanMetric
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (x : F) :
    metricScalarAt (euclideanMetric (E := F)) x = 0 := by
  rw [metricScalarAt_eq_scalarCurvature, Bundle.ContMDiffRiemannianMetric.scalarCurvature_def]
  exact TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space x

/-- If the Ricci tensor is a multiple of the metric at a point, the scalar curvature there is
the multiplier times the real dimension. -/
theorem metricScalarAt_eq_finrank_mul_of_ricci_eq (g : SmoothRiemannianMetric I M)
    (x : M) {c : ℝ} (h : ∀ u v : TangentSpace I x, ricciTensor g x u v = c * g.inner x u v) :
    metricScalarAt g x = (Module.finrank ℝ E : ℝ) * c := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  rw [metricScalarAt_eq_sum_ricciTensor_orthonormal g b hb]
  simp only [h, hb, ite_true, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, TauCeti.finrank_tangentSpace]

/-- The Euclidean factor of a product contributes zero to its scalar curvature. -/
theorem metricScalarAt_prod_euclidean_eq_finrank_mul_of_ricci_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (g : SmoothRiemannianMetric I M) {c : ℝ} (p : M × F)
    (h : ∀ u v : TangentSpace I p.1, ricciTensor g p.1 u v = c * g.inner p.1 u v) :
    metricScalarAt (g.prod (euclideanMetric (E := F))) p = (Module.finrank ℝ E : ℝ) * c := by
  rw [metricScalarAt_prod, metricScalarAt_euclideanMetric, add_zero,
    metricScalarAt_eq_finrank_mul_of_ricci_eq g p.1 h]

end DifferentialGeometry.Geometry.Curvature

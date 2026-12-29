module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenRestriction
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Cross
-- Unpack the partial diffeomorphism in the definition of IsLocalDiffeomorphAt.
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Scalar curvature under a local Riemannian isometry

Contract the curvature tensor twice in the same orthonormal basis and its image
under the differential. The index type is shared even when the models differ,
and the sums also apply in dimension zero.
-/

public section
namespace LeanGeometry.Kahler

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open scoped Manifold ContDiff

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [CompleteSpace E']
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

private theorem metricScalarAt_eq_sum_curvature (g : SmoothRiemannianMetric I M)
    {x : M} {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    metricScalarAt g x = ∑ i, ∑ j, metricRm04StandardAt g x (b j) (b i) (b i) (b j) := by
  rw [metricScalarAt_def, Geometry.Operator.metricTracePair0SAt_eq_sum_basis g b _
    (metricInverseInBasis_of_orthonormal g b hb)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let K := metricCurvatureSections g
  have hl := rm04LowersRm13At_of_realizes g _ _ _ K.rm13Realizes K.rm04Realizes x
  simpa only [metricRicci_apply, metricRm04_apply, metricRm04StandardAt_apply] using
    ricci_apply_eq_sum_riemannCurvature_diag_of_orthonormal g b (metricRicci g)
      (metricRm13 g) (metricRm04 g) K.ricciRealizes hl hb i i

private theorem metricScalarAt_open (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (x : U) :
    metricScalarAt (g.restrictOpen U) x = metricScalarAt g (x : M) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis (g.restrictOpen U) x
  rw [metricScalarAt_eq_sum_curvature _ b hb,
    metricScalarAt_eq_sum_curvature g (x := (x : M)) b hb]
  simp only [metricRm04StandardAt_restrictOpen, mfderiv_subtype_val_apply]
  rfl

private theorem metricScalarAt_pullback (h : SmoothRiemannianMetric J N)
    (e : M ≃ₘ⟮I, J⟯ N) (x : M) :
    metricScalarAt (pullbackMetricCross h e) x = metricScalarAt h (e x) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis (pullbackMetricCross h e) x
  let c := b.map (e.mfderivToContinuousLinearEquiv (by decide) x).toLinearEquiv
  have hc (i) : c i = mfderiv I J e x (b i) := by
    rw [← e.mfderivToContinuousLinearEquiv_coe (by decide)]
    exact Module.Basis.map_apply _ _ _
  have hon (i j) : h.inner (e x) (c i) (c j) = if i = j then 1 else 0 := by
    rw [hc, hc, ← pullbackMetricCross_inner]
    exact hb i j
  rw [metricScalarAt_eq_sum_curvature _ b hb, metricScalarAt_eq_sum_curvature _ c hon]
  simp only [metricRm04Standard_pullbackCross, hc]

/-- A smooth local diffeomorphism preserving inner products on tangent spaces
preserves the real scalar curvature. -/
theorem metricScalarAt_eq_of_local_isometry (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (F : M → N) (hf : IsLocalDiffeomorph I J ∞ F)
    (hi : ∀ x (u v : TangentSpace I x),
      g.inner x u v = h.inner (F x) (mfderiv I J F x u) (mfderiv I J F x v)) (x : M) :
    metricScalarAt g x = metricScalarAt h (F x) := by
  obtain ⟨φ, hx, he⟩ := hf x
  let U : TopologicalSpace.Opens M := ⟨φ.source, φ.open_source⟩
  let V : TopologicalSpace.Opens N := ⟨φ.target, φ.open_target⟩
  let e : U ≃ₘ⟮I, J⟯ V := φ.toDiffeomorphSourceTarget
  have hcomp : F ∘ (Subtype.val : U → M) = (Subtype.val : V → N) ∘ e :=
    funext fun y ↦ (he y.property).trans (φ.toDiffeomorphSourceTarget_apply_coe y).symm
  have hmetric : g.restrictOpen U = pullbackMetricCross (h.restrictOpen V) e := by
    refine SmoothRiemannianMetric.ext_inner fun y u v ↦ ?_
    have hU := (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiable (by simp)
    have hV := (contMDiff_subtype_val (I := J) (U := V) (n := ∞)).mdifferentiable (by simp)
    let f := F ∘ (Subtype.val : U → M)
    have heq : g.inner (y : M) u v = h.inner (f y) (mfderiv I J f y u) (mfderiv I J f y v) := by
      unfold f
      rw [mfderiv_comp y (hf.mdifferentiable (by decide) _) (hU y)]
      simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
      exact hi y u v
    unfold f at heq
    rw [hcomp, mfderiv_comp y (hV _) (e.mdifferentiable (by decide) y)] at heq
    simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply] at heq
    rw [pullbackMetricCross_inner]
    exact heq
  let p : U := ⟨x, hx⟩
  calc
    metricScalarAt g x = metricScalarAt (g.restrictOpen U) p := (metricScalarAt_open g U p).symm
    _ = metricScalarAt (h.restrictOpen V) (e p) := by rw [hmetric, metricScalarAt_pullback]
    _ = metricScalarAt h (F x) := (metricScalarAt_open h V (e p)).trans
      (congrArg (metricScalarAt h) (congrFun hcomp p).symm)

end LeanGeometry.Kahler

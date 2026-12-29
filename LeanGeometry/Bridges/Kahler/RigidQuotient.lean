module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import LeanGeometry.Bridges.Kahler.EinsteinProductScalar
import LeanGeometry.Bridges.Kahler.LocalIsometryScalar

/-! # Rigid metrics and finite Riemannian quotients

Xu–Zhang define rigidity after Corollary 1.4 using an Einstein factor and
the Euclidean metric of a Gaussian factor. The quotient projection below
identifies the group orbits with its fibers and pulls the given metric
back to the product metric. No complex structure is required on either side.
-/

public section
namespace LeanGeometry.Kahler

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

universe u
local notation "R(" m ")" => EuclideanSpace ℝ (Fin m)
local notation "P(" J "," m ")" => ModelWithCorners.prod J 𝓘(ℝ, R(m))

variable {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {I : ModelWithCorners ℝ F K}
    {X : Type u} [TopologicalSpace X] [ChartedSpace K X] [IsManifold I ∞ X]

/-- A rigid metric is a finite Riemannian quotient of an Einstein manifold
times a real Euclidean space. The same Einstein constant works on all components.
The group may act nontrivially and the Euclidean dimension may be zero. -/
@[expose] def IsRigid (g : SmoothRiemannianMetric I X) : Prop :=
  ∃ (m : ℕ) (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : CompleteSpace E)
    (H : Type) (_ : TopologicalSpace H) (J : ModelWithCorners ℝ E H)
    (Y : Type u) (_ : TopologicalSpace Y) (_ : ChartedSpace H Y)
    (_ : IsManifold J ∞ Y) (_ : T2Space Y) (_ : BoundarylessManifold J Y)
    (gY : SmoothRiemannianMetric J Y) (c : ℝ)
    (G : Type) (_ : Group G) (_ : Finite G) (_ : MulAction G (Y × R(m)))
    (q : Y × R(m) → X),
    (∀ y (u v : TangentSpace J y), ricciTensor gY y u v = c * gY.inner y u v) ∧
    IsQuotientCoveringMap q G ∧ IsLocalDiffeomorph P(J,m) I ∞ q ∧
    ∀ p u v, (SmoothRiemannianMetric.prod gY (euclideanMetric (E := R(m)))).inner p u v =
      g.inner (q p) (mfderiv P(J,m) I q p u) (mfderiv P(J,m) I q p v)

/-- Every isometry from an Einstein–Euclidean product exhibits the target
as a rigid metric via the trivial group. -/
theorem IsRigid.of_product_diffeomorph
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {Y : Type u} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold J ∞ Y] [T2Space Y] [BoundarylessManifold J Y]
    (g : SmoothRiemannianMetric I X) (gY : SmoothRiemannianMetric J Y)
    {c : ℝ} (hEin : ∀ y (u v : TangentSpace J y), ricciTensor gY y u v = c * gY.inner y u v)
    {m : ℕ} (D : (Y × R(m)) ≃ₘ⟮P(J,m), I⟯ X)
    (hi : ∀ p u v, (SmoothRiemannianMetric.prod gY (euclideanMetric (E := R(m)))).inner p u v =
      g.inner (D p) (mfderiv P(J,m) I D p u) (mfderiv P(J,m) I D p v)) :
    IsRigid g := by
  have hq : IsQuotientCoveringMap D Unit := by
    refine ⟨D.toHomeomorph.isQuotientMap, ⟨fun _ ↦ continuous_id⟩, ?_, ?_⟩
    · intro p p'
      constructor
      · intro hp
        exact ⟨1, (one_smul Unit p').trans (D.injective hp).symm⟩
      · rintro ⟨_, ha⟩
        exact congrArg D (show p' = p from ha).symm
    · exact fun _ ↦ ⟨Set.univ, Filter.univ_mem, fun _ _ ↦ Subsingleton.elim _ _⟩
  exact ⟨m, E, inferInstance, inferInstance, inferInstance, inferInstance, H, inferInstance,
    J, Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, gY, c,
    Unit, inferInstance, inferInstance, inferInstance, D, hEin, hq, D.isLocalDiffeomorph, hi⟩

/-- The scalar curvature of a rigid metric is constant. On the covering
product it is the Einstein constant times the real dimension of the Einstein factor. -/
theorem IsRigid.exists_constant_scalar [FiniteDimensional ℝ F] [T2Space X]
    {g : SmoothRiemannianMetric I X} (hr : IsRigid g) :
    ∃ c : ℝ, ∀ x, metricScalarAt g x = c := by
  obtain ⟨m, E, _, _, _, _, H, _, J, Y, _, _, _, _, _, gY, c, G, _, _, _, q,
    hEin, hq, hf, hi⟩ := hr
  refine ⟨(Module.finrank ℝ E : ℝ) * c, fun x ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hq.surjective x
  rw [← metricScalarAt_eq_of_local_isometry _ g q hf hi p]
  exact metricScalarAt_prod_euclidean_eq_finrank_mul_of_ricci_eq gY p (hEin p.1)

end LeanGeometry.Kahler

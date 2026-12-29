module

public import LeanGeometry.Geometry.Kahler.RealProduct
public import LeanGeometry.Geometry.Kahler.RealMetric
public import DifferentialGeometry.Geometry.Metric.Product
public import DifferentialGeometry.Geometry.Metric.Euclidean
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-! # The underlying real product diffeomorphism of a Kähler product

Use the real product formula in preferred charts to identify the manifold
differential. Positivity and the dimension count give a smooth inverse.
-/

public section
namespace LeanGeometry

open KAWA DifferentialGeometry
open scoped Manifold ContDiff RealInnerProductSpace

/-- A smooth homeomorphism that pulls back the metric is a diffeomorphism,
and its inverse pulls back the source metric. Invariance of dimension in a
pair of charts supplies the dimension hypothesis in the inverse function theorem. -/
theorem exists_diffeomorph_of_homeomorph_inner
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [I.Boundaryless] [J.Boundaryless]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace G N] [IsManifold I ∞ M] [IsManifold J ∞ N]
    (g : SmoothRiemannianMetric I M) (b : SmoothRiemannianMetric J N)
    (f : M ≃ₜ N) (hf : ContMDiff I J ∞ f)
    (h : ∀ x u v, g.inner x u v = b.inner (f x) (mfderiv I J f x u) (mfderiv I J f x v)) :
    ∃ D : M ≃ₘ⟮I, J⟯ N, ⇑D = ⇑f ∧ ∀ y u v,
      b.inner y u v = g.inner (D.symm y) (mfderiv J I D.symm y u) (mfderiv J I D.symm y v) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hloc : IsLocalDiffeomorph I J ∞ f := by
    intro x
    refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hf.contMDiffOn
      isOpen_univ (Set.mem_univ x) BoundarylessManifold.isInteriorPoint (by simp) ?_ ?_
    · apply (LinearMap.ker_eq_bot (f := (mfderiv I J f x).toLinearMap)).mp
      refine LinearMap.ker_eq_bot'.mpr fun u hu ↦ ?_
      change mfderiv I J f x u = 0 at hu
      by_contra hne
      have hp := g.pos x u hne
      rw [h, hu, map_zero] at hp
      exact lt_irrefl _ hp
    · let e := chartAt H x
      let c := chartAt G (f x)
      let a := (e.symm.trans f.toOpenPartialHomeomorph).trans c
      have hx : x ∈ e.source := mem_chart_source _ _
      have hy : e x ∈ a.source := by
        refine ⟨⟨e.map_source hx, Set.mem_univ _⟩, ?_⟩
        change f (e.symm (e x)) ∈ c.source
        rw [e.left_inv hx]
        exact mem_chart_source _ _
      have : Nonempty a.source := ⟨⟨e x, hy⟩⟩
      have hsource := I.toHomeomorph.isOpenEmbedding.comp a.open_source.isOpenEmbedding_subtypeVal
      exact hsource.finrank_eq (J.toHomeomorph.isOpenEmbedding.comp a.isOpenEmbedding_restrict)
  let D := hloc.diffeomorphOfBijective f.bijective
  have hD : ⇑D = ⇑f := hloc.coe_diffeomorphOfBijective f.bijective
  refine ⟨D, hD, ?_⟩
  rw [← hD] at h
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, D x = y := D.surjective y
  intro u v
  erw [D.symm_apply_apply, h, D.mfderiv_apply_mfderiv_symm_apply (by simp),
    D.mfderiv_apply_mfderiv_symm_apply (by simp)]

namespace Kahler

attribute [local instance] realEuclideanModel_manifold

local notation "V(" n ")" => (Fin n → ℂ)
local notation "E(" n ")" => EuclideanSpace ℂ (Fin n)
local notation "R(" k ")" => EuclideanSpace ℝ (Fin (2 * k))
local notation "J(" n ")" => realEuclideanModel n
local notation "P(" m "," k ")" => ModelWithCorners.prod J(m) 𝓘(ℝ, R(k))

variable {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
  {ψ : X ≃ₜ N × R(k)}

/-- In the real Euclidean models, the differential pulls back the sum pairing
without requiring positivity or a smooth atlas. -/
theorem IsRealProduct.contMDiffAt_inner (h : IsRealProduct w b ψ) (x : X) :
    ContMDiffAt J(n) P(m,k) ∞ ψ x ∧
      ∀ u v : TangentSpace J(n) x, realMetricAt w x u v =
        let D := mfderiv J(n) P(m,k) ψ x
        realMetricAt b (ψ x).1 (D u).1 (D v).1 + ⟪(D u).2, (D v).2⟫ := by
  let e := achart V(n) x
  let g := achart V(m) (ψ x).1
  let z := e.val x
  let q := fun t ↦ g.val (ψ (e.val.symm t)).1
  let p := fun t ↦ (ψ (e.val.symm t)).2
  let S := (euclideanModelEquiv n).symm
  let T := euclideanModelEquiv m
  let y := euclideanModelEquiv n z
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hg : (ψ (e.val.symm z)).1 ∈ g.val.source := by
    rw [show e.val.symm z = x from e.val.left_inv hx]
    exact mem_chart_source _ _
  obtain ⟨hq, hp, he⟩ := h e g z (e.val.map_source hx) hg
  have hz : S y = z := (euclideanModelEquiv n).symm_apply_apply z
  have hq' : ContDiffAt ℝ ∞ q (S y) := hz.symm ▸ hq
  have hp' : ContDiffAt ℝ ∞ p (S y) := hz.symm ▸ hp
  have hψ : ContMDiffAt J(n) P(m,k) ∞ ψ x := by
    refine contMDiffAt_iff.mpr ⟨ψ.continuous.continuousAt, ?_⟩
    exact (((T.contDiff.contDiffAt.comp _ hq').prodMk hp').comp y
      S.contDiff.contDiffAt).contDiffWithinAt
  refine ⟨hψ, fun u v ↦ ?_⟩
  have hD := (((T.hasFDerivAt.comp _ (hq'.differentiableAt (by simp)).hasFDerivAt).prodMk
    (hp'.differentiableAt (by simp)).hasFDerivAt).comp y S.hasFDerivAt).fderiv
  have heq (a : TangentSpace J(n) x) : (mfderiv J(n) P(m,k) ψ x a : E(m) × R(k)) =
      (T (fderiv ℝ q z (S a)), fderiv ℝ p z (S a)) := by
    rw [mfderiv, ite_eq_left (hψ.mdifferentiableAt (by simp)),
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    change fderiv ℝ ((fun t ↦ ((T ∘ q) t, p t)) ∘ S) y a = _
    rw [hD, hz]
    rfl
  dsimp only
  erw [realMetricAt_apply, realMetricAt_apply b, heq u, heq v]
  have hqz : q z = g.val (ψ x).1 := by
    unfold q z
    rw [e.val.left_inv hx]
  have him := he (S u) (S v)
  change _ = b.val g (q z) _ + _ at him
  rw [hqz] at him
  exact him

variable [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N] [T2Space N]

/-- The real product in charts gives the same smooth product map, equipped with
the product of the real metric of the second factor and the unit Euclidean metric. -/
theorem IsRealProduct.exists_diffeomorph (h : IsRealProduct w b ψ)
    (hw : IsPositiveForm w) (hb : IsPositiveForm b) :
    ∃ D : X ≃ₘ⟮J(n), P(m,k)⟯ N × R(k), ⇑D = ⇑ψ ∧ ∀ y u v,
      (SmoothRiemannianMetric.prod (realMetricOfPositive b hb)
        (euclideanMetric (E := R(k)))).inner y u v =
      (realMetricOfPositive w hw).inner (D.symm y)
        (mfderiv P(m,k) J(n) D.symm y u) (mfderiv P(m,k) J(n) D.symm y v) := by
  refine exists_diffeomorph_of_homeomorph_inner (realMetricOfPositive w hw)
    (SmoothRiemannianMetric.prod (realMetricOfPositive b hb) (euclideanMetric (E := R(k))))
      ψ (fun x ↦ (h.contMDiffAt_inner x).1) ?_
  intro x u v
  erw [SmoothRiemannianMetric.prod_inner, euclideanMetric_inner,
    realMetricOfPositive_inner, realMetricOfPositive_inner]
  exact (h.contMDiffAt_inner x).2 u v

/-- A holomorphic product is isometric in the real metric to the product with
a Euclidean factor of twice the complex dimension. Both the projection to the
other factor and the squared radius agree with the original product. -/
theorem IsHolomorphicProduct.exists_real_product_diffeomorph
    {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
    (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w) (hb : IsPositiveForm b) :
    ∃ D : X ≃ₘ⟮J(n), P(m,k)⟯ N × R(k),
      (∀ x, (D x).1 = (φ x).2) ∧ (∀ x, ‖(D x).2‖ ^ 2 = ∑ i, ‖(φ x).1 i‖ ^ 2) ∧
      ∀ y u v, (SmoothRiemannianMetric.prod (realMetricOfPositive b hb)
        (euclideanMetric (E := R(k)))).inner y u v =
      (realMetricOfPositive w hw).inner (D.symm y)
        (mfderiv P(m,k) J(n) D.symm y u) (mfderiv P(m,k) J(n) D.symm y v) := by
  obtain ⟨ψ, hp, hr, hψ⟩ := h.real_product_norm
  obtain ⟨D, hD, hi⟩ := hψ.exists_diffeomorph hw hb
  exact ⟨D, hD.symm ▸ hp, hD.symm ▸ hr, hi⟩

end Kahler
end LeanGeometry

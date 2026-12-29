module

import LeanGeometry.Bridges.Kahler.RealProductDiffeomorphism
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry LeanGeometry.Kahler DifferentialGeometry
open scoped Manifold ContDiff RealInnerProductSpace

-- Invariance of dimension supplies the rank comparison. Neither the dimensions
-- nor nonemptiness of the manifolds are supplied by this client.
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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
      b.inner y u v = g.inner (D.symm y) (mfderiv J I D.symm y u) (mfderiv J I D.symm y v) :=
  exists_diffeomorph_of_homeomorph_inner g b f hf h

assert_no_sorry LeanGeometry.exists_diffeomorph_of_homeomorph_inner

attribute [local instance] realEuclideanModel_manifold
local notation "V(" n ")" => (Fin n → ℂ)
local notation "R(" k ")" => EuclideanSpace ℝ (Fin (2 * k))
local notation "J(" n ")" => realEuclideanModel n
local notation "P(" m "," k ")" => ModelWithCorners.prod J(m) 𝓘(ℝ, R(k))

variable {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}

example {ψ : X ≃ₜ N × R(k)} (h : IsRealProduct w b ψ) (x : X) :
    ContMDiffAt J(n) P(m,k) ∞ ψ x ∧
    ∀ u v : TangentSpace J(n) x, realMetricAt w x u v =
      let D := mfderiv J(n) P(m,k) ψ x
      realMetricAt b (ψ x).1 (D u).1 (D v).1 + ⟪(D u).2, (D v).2⟫ :=
  h.contMDiffAt_inner x

assert_no_sorry LeanGeometry.Kahler.IsRealProduct.contMDiffAt_inner

variable [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N] [T2Space N]
    (hw : IsPositiveForm w) (hb : IsPositiveForm b)

example {ψ : X ≃ₜ N × R(k)} (h : IsRealProduct w b ψ) :
    ∃ D : X ≃ₘ⟮J(n), P(m,k)⟯ N × R(k), ⇑D = ⇑ψ ∧ ∀ y u v,
      (SmoothRiemannianMetric.prod (realMetricOfPositive b hb)
        (euclideanMetric (E := R(k)))).inner y u v =
      (realMetricOfPositive w hw).inner (D.symm y)
        (mfderiv P(m,k) J(n) D.symm y u) (mfderiv P(m,k) J(n) D.symm y v) :=
  h.exists_diffeomorph hw hb

assert_no_sorry LeanGeometry.Kahler.IsRealProduct.exists_diffeomorph

-- The same diffeomorphism carries the base projection and the Gaussian radius
-- and identifies the product metric with the pullback by its smooth inverse.
example {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
    (h : IsHolomorphicProduct w b σ φ) :
    ∃ D : X ≃ₘ⟮J(n), P(m,k)⟯ N × R(k),
      (∀ x, (D x).1 = (φ x).2) ∧ (∀ x, ‖(D x).2‖ ^ 2 = ∑ i, ‖(φ x).1 i‖ ^ 2) ∧
      ∀ y u v, (SmoothRiemannianMetric.prod (realMetricOfPositive b hb)
        (euclideanMetric (E := R(k)))).inner y u v =
      (realMetricOfPositive w hw).inner (D.symm y)
        (mfderiv P(m,k) J(n) D.symm y u) (mfderiv P(m,k) J(n) D.symm y v) :=
  h.exists_real_product_diffeomorph hw hb

assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.exists_real_product_diffeomorph

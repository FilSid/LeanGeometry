module

public import LeanGeometry.Bridges.Kahler.ShrinkerRigidity
public import LeanGeometry.Bridges.Kahler.RigidQuotient
public import LeanGeometry.Geometry.Kahler.ShrinkerFirstChern
public import LeanGeometry.Topology.ConnectedCover
import LeanGeometry.Bridges.Kahler.RealProductDiffeomorphism
import LeanGeometry.Bridges.Kahler.ShrinkerSimplyConnected
import LeanGeometry.Bridges.Kahler.ConstantScalarFlow

/-! # Rigidity and the complex Gaussian product

Corollary 1.4 of Xu–Zhang uses Riemannian rigidity. For a complete
Kähler shrinker this is equivalent to a holomorphic isometric product
with a compact Fano Kähler–Einstein manifold. Here Fano means that the
first Chern class lies in the Kähler cone. The complex dimension of the
Gaussian is k, including the endpoints 0 and n.

A finite Riemannian quotient has constant scalar curvature. Applying the
backward-flow argument and Theorem 1.2 to the original manifold then
gives a direct product, with the original complex structure. In particular
no compatibility of an initially supplied quotient with that structure
is assumed. Any connected quotient covering has trivial group.
-/

public section
namespace LeanGeometry.Kahler

open KAWA
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a c : ℝ}

/-- A holomorphic isometric product with any Kähler–Einstein manifold
is rigid, even without compactness or a soliton equation. -/
theorem IsHolomorphicProduct.isRigid_of_einstein
    {k m : ℕ} {N : Type u} [TopologicalSpace N] [T3Space N]
    [ChartedSpace V(m) N] [IsManifold I(m) ω N] {b : ↥(closedForms m N)}
    {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
    (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (he : hb.ricci = c • b) : IsRigid (realMetricOfPositive w hw) := by
  obtain ⟨D, -, -, hi⟩ := h.exists_real_product_diffeomorph hw hb
  exact IsRigid.of_product_diffeomorph _ _ (hb.ricciTensor_of_einstein he) D.symm hi

variable [T3Space X] [ConnectedSpace X]

/-- Corollary 1.4, with the original finite Riemannian quotient definition. -/
theorem IsKahlerRicciShrinker.isRigid_of_constant_scalar (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, hs.positive.scalar x = c) : IsRigid (realMetricOfPositive w hs.positive) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hb, hprod, -, -, -, -, he, -⟩ :=
    hs.exists_kahler_einstein_product hc
  exact hprod.isRigid_of_einstein hs.positive hb.positive he

/-- The Riemannian scalar and the complex scalar differ by the trace
factor two. Thus rigidity detects constancy of either one. -/
theorem IsKahlerRicciShrinker.isRigid_iff_constant_scalar (hs : IsKahlerRicciShrinker w f a) :
    IsRigid (realMetricOfPositive w hs.positive) ↔ ∃ c : ℝ, ∀ x, hs.positive.scalar x = c := by
  refine ⟨fun hr ↦ ?_, fun ⟨_, h⟩ ↦ hs.isRigid_of_constant_scalar h⟩
  obtain ⟨c, hc⟩ := hr.exists_constant_scalar
  refine ⟨c / 2, fun x ↦ ?_⟩
  have h := hs.positive.metricScalarAt_eq_two_mul_scalar
    (realMetricOfPositive_inner w hs.positive) x
  rw [hc] at h
  exact (eq_div_iff_mul_eq two_ne_zero).mpr ((mul_comm _ _).trans h.symm)

/-- On a rigid Kähler shrinker the Ricci sign needed by the simple
connectivity theorem follows from the backward flow. -/
theorem IsKahlerRicciShrinker.simplyConnectedSpace_of_isRigid (hs : IsKahlerRicciShrinker w f a)
    (hr : IsRigid (realMetricOfPositive w hs.positive)) : SimplyConnectedSpace X := by
  obtain ⟨_, hc⟩ := hs.isRigid_iff_constant_scalar.mp hr
  exact hs.simplyConnectedSpace (fun e _ hz ↦ hs.ricci_nonneg_of_constant_scalar_via_flow hc e hz)

/-- The action in any connected quotient covering of a rigid Kähler
shrinker is trivial. The covering here need not be finite or isometric. -/
theorem IsKahlerRicciShrinker.subsingleton_of_isRigid_of_quotientCovering
    (hs : IsKahlerRicciShrinker w f a) (hr : IsRigid (realMetricOfPositive w hs.positive))
    {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y] {G : Type*} [Group G]
    [MulAction G Y] {q : Y → X} (hq : IsQuotientCoveringMap q G) : Subsingleton G := by
  let := hs.simplyConnectedSpace_of_isRigid hr
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace V(n) X
  exact hq.subsingleton_of_simplyConnectedSpace

/-- Rigidity of a Kähler–Ricci shrinker is equivalent to the direct
Fano Kähler–Einstein product. The Gaussian is centered in the product
coordinates, up to the one allowed additive constant in the potential. -/
theorem IsKahlerRicciShrinker.isRigid_iff_exists_fano_kahler_einstein_product
    (hs : IsKahlerRicciShrinker w f a) :
    IsRigid (realMetricOfPositive w hs.positive) ↔
    ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
      (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
      (hb : IsPositiveForm b) (σ : Fin n ≃ Fin k ⊕ Fin (n - k)) (φ : X ≃ₜ V(k) × N),
      IsHolomorphicProduct w b σ φ ∧ hb.ricci = a • b ∧
      firstChernClass b hb ∈ kahlerCone (n - k) N ∧
      ∃ C : ℝ, ∀ x, f x = (a / 2) * ∑ i, ‖(φ x).1 i‖ ^ 2 + C := by
  constructor
  · intro hr
    obtain ⟨_, hc⟩ := hs.isRigid_iff_constant_scalar.mp hr
    obtain ⟨k, hk, N, t, h3, hcomp, hconn, C, hm, b, F, σ, φ, hb, hprod, -, -, -, -, he,
      ⟨c₀, hF⟩, hpot⟩ := hs.exists_kahler_einstein_product hc
    refine ⟨k, hk, N, t, h3, hcomp, hconn, C, hm, b, hb.positive, σ, φ, hprod, he,
      hb.firstChernClass_mem_kahlerCone, c₀, fun x ↦ ?_⟩
    rw [hpot, hF]
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, hb, _, _, hprod, he, -⟩
    exact hprod.isRigid_of_einstein hs.positive hb he

end LeanGeometry.Kahler

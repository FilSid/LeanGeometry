module

public import LeanGeometry.Bridges.Kahler.ShrinkerSplitting
public import LeanGeometry.Bridges.Kahler.ShrinkerRegularSplitting
public import LeanGeometry.Bridges.Kahler.ShrinkerRealScalar
public import LeanGeometry.Geometry.Kahler.RealProductQuotient
public import LeanGeometry.Bridges.Kahler.ShrinkerRealSoliton
import LeanGeometry.Bridges.Kahler.ConstantScalarFlow

/-! # Rigidity of a Kähler shrinker with constant scalar curvature

The scalar in the hypothesis is the real Riemannian scalar curvature.
The backward gradient flow gives the Ricci sign needed for splitting.
Integration on the compact factor gives the Einstein equation. The
product supplies the finite quotient with the trivial group of isometries.
-/

public section
namespace LeanGeometry.Kahler

open KAWA DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
local notation "R(" n ")" => EuclideanSpace ℝ (Fin (2 * n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a c : ℝ}

/-- The Einstein equation for the Ricci form gives the same Einstein
constant on real tangent vectors. -/
theorem IsPositiveForm.ricciTensor_of_einstein (hw : IsPositiveForm w)
    (he : hw.ricci = a • w) (x : X) (u v : TangentSpace (realEuclideanModel n) x) :
    ricciTensor (realMetricOfPositive w hw) x u v =
      a * (realMetricOfPositive w hw).inner x u v := by
  rw [← ricciFun_eq_ricciTensor_of_basis_identity _ _ (chartRiemannBasisIdentity_LeviCivita _ _),
    hw.ricciFun_eq_realMetricAt (realMetricOfPositive_inner w hw), he,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, realMetricOfPositive_inner w hw,
    realMetricAt_apply, realMetricAt_apply]
  rfl

/-- Xu–Zhang Corollary 1.4. The same compact factor is Einstein in both
the complex and real formulations, the Euclidean factor has real
dimension twice its complex dimension, and the action is finite.
The original potential is centered Gaussian up to a single constant. -/
theorem IsKahlerRicciShrinker.exists_rigid_product_with_potential [ConnectedSpace X]
    (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, metricScalarAt (realMetricOfPositive w hs.positive) x = c) :
    ∃ d : ℕ, d ≤ n ∧ ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : ChartedSpace V(n - d) Y)
      (_ : IsManifold I(n - d) ω Y) (b : ↥(closedForms (n - d) Y))
      (F : C^∞⟮𝓘(ℝ, V(n - d)), Y; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
      (φ : X ≃ₜ V(d) × Y) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧ hb.positive.ricci = a • b ∧
      (∀ y (u v : TangentSpace (realEuclideanModel (n - d)) y),
        ricciTensor (realMetricOfPositive b hb.positive) y u v =
          a * (realMetricOfPositive b hb.positive).inner y u v) ∧
      (∀ z y y', f (φ.symm (z,y)) = f (φ.symm (z,y'))) ∧
      Finite (TrivialProductGroup Y d) ∧
      (∀ γ : TrivialProductGroup Y d, IsProductMetricIsometry b γ.val) ∧
      ∃ (ψ : X ≃ₜ Y × R(d)) (η : X ≃ₜ TrivialProductQuotient Y d),
        (∀ x, (ψ x).1 = (φ x).2) ∧ (∀ x, η x = Quotient.mk'' (ψ x)) ∧
        IsRealProduct w b ψ ∧ IsTrivialQuotientIsometry w b η ∧
        ∃ k : ℝ, (∀ y, F y = k) ∧ ∀ x, f x = (a / 2) * ‖(ψ x).2‖ ^ 2 + k := by
  have hsc (x : X) : hs.positive.scalar x = c / 2 := by
    have h := hs.positive.metricScalarAt_eq_two_mul_scalar
      (realMetricOfPositive_inner w hs.positive) x
    rw [hc] at h
    exact (eq_div_iff_mul_eq two_ne_zero).mpr ((mul_comm _ _).trans h.symm)
  obtain ⟨d, hd, Y, t, h3, hcomp, hconn, C, hm, b, F, σ, φ, hb, hprod, -, hpot⟩ :=
    hs.exists_product_via_regular_fibers
      (fun e _ hz ↦ hs.ricci_nonneg_of_constant_scalar_via_flow hsc e hz)
  obtain ⟨he, hconst⟩ := hprod.einstein_factor hs hb.positive hsc
  obtain ⟨ψ, hψ, hnorm, hi⟩ := hprod.real_product_norm
  obtain ⟨η, hη, hq⟩ := hi.trivial_quotient
  have hslice (z : V(d)) (y y' : Y) : f (φ.symm (z,y)) = f (φ.symm (z,y')) := by
    obtain ⟨k, hk⟩ := hconst z y
    rw [PreconnectedSpace.connectedComponent_eq_univ] at hk
    exact (hk y (Set.mem_univ y)).trans (hk y' (Set.mem_univ y')).symm
  obtain ⟨y₀⟩ := hconn.toNonempty
  have hF (y : Y) : F y = F y₀ := by
    have h := hslice 0 y y₀
    rw [hpot, hpot, φ.apply_symm_apply, φ.apply_symm_apply] at h
    exact add_left_cancel h
  refine ⟨d, hd, Y, t, h3, hcomp, hconn, C, hm, b, F, σ, φ, hb, hprod, he,
    hb.positive.ricciTensor_of_einstein he, hslice, trivialProductGroup_finite,
    fun γ ↦ trivialGroup_isometry γ, ψ, η, hψ, hη, hi, hq, F y₀, hF, ?_⟩
  intro x
  rw [hpot, hF, hnorm]

/-- The metric rigidity conclusion, retaining the same Einstein factor
and quotient witnesses. -/
theorem IsKahlerRicciShrinker.exists_rigid_product [ConnectedSpace X]
    (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, metricScalarAt (realMetricOfPositive w hs.positive) x = c) :
    ∃ d : ℕ, d ≤ n ∧ ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : ChartedSpace V(n - d) Y)
      (_ : IsManifold I(n - d) ω Y) (b : ↥(closedForms (n - d) Y))
      (F : C^∞⟮𝓘(ℝ, V(n - d)), Y; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
      (φ : X ≃ₜ V(d) × Y) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧ hb.positive.ricci = a • b ∧
      (∀ y (u v : TangentSpace (realEuclideanModel (n - d)) y),
        ricciTensor (realMetricOfPositive b hb.positive) y u v =
          a * (realMetricOfPositive b hb.positive).inner y u v) ∧
      (∀ z y y', f (φ.symm (z,y)) = f (φ.symm (z,y'))) ∧
      Finite (TrivialProductGroup Y d) ∧
      (∀ γ : TrivialProductGroup Y d, IsProductMetricIsometry b γ.val) ∧
      ∃ (ψ : X ≃ₜ Y × R(d)) (η : X ≃ₜ TrivialProductQuotient Y d),
        (∀ x, (ψ x).1 = (φ x).2) ∧ (∀ x, η x = Quotient.mk'' (ψ x)) ∧
        IsRealProduct w b ψ ∧ IsTrivialQuotientIsometry w b η := by
  obtain ⟨d, hd, Y, t, h3, hcomp, hconn, C, hm, b, F, σ, φ, hb, hprod, he,
    hEin, hslice, hfin, hact, ψ, η, hψ, hη, hi, hq, -⟩ :=
    hs.exists_rigid_product_with_potential hc
  exact ⟨d, hd, Y, t, h3, hcomp, hconn, C, hm, b, F, σ, φ, hb, hprod, he,
    hEin, hslice, hfin, hact, ψ, η, hψ, hη, hi, hq⟩

end LeanGeometry.Kahler

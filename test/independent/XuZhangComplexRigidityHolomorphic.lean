module

import LeanGeometry.Bridges.Kahler.ShrinkerRigidity
import LeanGeometry.Geometry.Kahler.ProductFiberSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

open KAWA LeanGeometry.Kahler
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {c : ℝ}

example (hs : IsKahlerRicciShrinker w f 1)
    (hc : ∀ x, metricScalarAt (realMetricOfPositive w hs.positive) x = c) :
    ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
      (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
      (F : C^∞⟮𝓘(ℝ, V(n - k)), N; ℝ⟯) (hb : IsKahlerRicciShrinker b F 1)
      (σ : Fin n ≃ Fin k ⊕ Fin (n - k)) (φ : X ≃ₜ V(k) × N),
      IsHolomorphicProduct w b σ φ ∧ hb.positive.ricci = b ∧
      ContMDiff I(n) (I(k).prod I(n - k)) ω φ ∧
      ContMDiff (I(k).prod I(n - k)) I(n) ω φ.symm := by
  obtain ⟨k, hk, N, t, T, hm, hconn, C, hN, b, F, σ, φ, hb, hφ, he, _⟩ :=
    hs.exists_rigid_product hc
  refine ⟨k, hk, N, t, T, hm, hconn, C, hN, b, F, hb, σ, φ, hφ,
    he.trans (one_smul _ _), hφ.contMDiff, ?_⟩
  have hlocal := TauCeti.isLocalDiffeomorph_of_mfderiv_eq hφ.contMDiff (by simp) (by
    intro x
    exact ⟨(LinearEquiv.ofBijective (mfderiv I(n) (I(k).prod I(n - k)) φ x).toLinearMap
      (hφ.bijective_mfderiv hs.positive x)).toContinuousLinearEquiv, rfl⟩)
  let D := hlocal.diffeomorphOfBijective φ.bijective
  have hD : ⇑D = ⇑φ := hlocal.coe_diffeomorphOfBijective φ.bijective
  have eq : ⇑φ.symm = ⇑D.symm := by
    funext y
    apply φ.injective
    rw [φ.apply_symm_apply, ← hD]
    exact (D.apply_symm_apply y).symm
  rw [eq]
  exact D.symm.contMDiff

#print axioms LeanGeometry.Kahler.IsHolomorphicProduct.bijective_mfderiv
#print axioms TauCeti.isLocalDiffeomorph_of_mfderiv_eq
#print axioms IsLocalDiffeomorph.diffeomorphOfBijective

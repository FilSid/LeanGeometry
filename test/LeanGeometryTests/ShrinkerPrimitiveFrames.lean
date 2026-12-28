module

import LeanGeometry.Geometry.Kahler.PrimitiveFrames
import Mathlib.Util.AssertNoSorry

/-! # Pointwise product frames from an actual submersion -/

open LeanGeometry.Kahler
open KAWA Matrix Function
open scoped ComplexOrder Manifold ContDiff

variable {n d r : ℕ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

example (σ : Fin n ≃ Fin d ⊕ Fin r) (D : V(n) →L[ℂ] V(d))
    (hs : Surjective D) :
    ∃ J : M(n), Injective J.mulVec ∧
      LinearMap.toMatrix' D.toLinearMap * J = LinearMap.toMatrix' (horizontalProjection σ).toLinearMap :=
  exists_projection_frame σ D hs

assert_no_sorry LeanGeometry.Kahler.exists_projection_frame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    let J := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
    metricMatrix (∑ i, ddC n X (smoothProjectionSq u hu i)) e z = Jᴴ * J :=
  metricMatrix_flat_pullback u hu e hz

assert_no_sorry LeanGeometry.Kahler.metricMatrix_flat_pullback

example (σ : Fin n ≃ Fin d ⊕ Fin r) (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target → Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    (χ : V(d) → ℝ) (hχ : ContDiff ℝ ∞ χ) (t : FunR) (ht : ∀ x, t x = χ (u x))
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let Z := leviMatrix (fderiv ℝ (fderiv ℝ χ) (u (e.val.symm z)))
    (metricMatrix Q e z).PosSemidef ∧
      ∃ J : M(n), Injective J.mulVec ∧
        (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0 ∧
        (Jᴴ * metricMatrix (ddC n X t) e z * J).submatrix σ.symm σ.symm = fromBlocks Z 0 0 0 :=
  exists_frame_of_submersion σ u hu hs χ hχ t ht e hz

assert_no_sorry LeanGeometry.Kahler.exists_frame_of_submersion

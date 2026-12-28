module

import LeanGeometry.Geometry.Kahler.MixedRankOne
import Mathlib.Util.AssertNoSorry

/-! # Positivity and rank loss for a short holomorphic projection -/

open LeanGeometry.Kahler KAWA Matrix
open scoped ContDiff Manifold ComplexOrder

example {m : ℕ} (i : Fin m) (z v w : Fin m → ℂ) :
    leviValue (fderiv ℝ (fderiv ℝ (fun y : Fin m → ℂ ↦ ‖y i‖ ^ 2)) z) v w = star (v i) * w i :=
  leviValue_norm_sq i z v w

assert_no_sorry LeanGeometry.Kahler.leviValue_norm_sq

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin (n + 1) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
local notation "V" => (Fin (n + 1) → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

example (u : X → Fin n → ℂ) (g : Fin n → FunR) (hg : ∀ i x, g i x = ‖u x i‖ ^ 2)
  (e : Chart (n + 1) X) {z : V} (hz : z ∈ e.val.target)
  (hu : ContDiffAt ℂ 2 (u ∘ e.val.symm) z)
    (i : Fin n) : (metricMatrix (ddC (n + 1) X (g i)) e z).PosSemidef :=
  posSemidef_metricMatrix_ddC_sq u i (g i) (hg i) e hz hu

example (u : X → Fin n → ℂ) (g : Fin n → FunR) (hg : ∀ i x, g i x = ‖u x i‖ ^ 2)
  (e : Chart (n + 1) X) {z : V} (hz : z ∈ e.val.target)
  (hu : ContDiffAt ℂ 2 (u ∘ e.val.symm) z)
    (A : ↥(closedForms (n + 1) X))
    (h : cofactorVector (LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap) = 0) :
    mixedDet (fun i ↦ metricMatrix
      ((Fin.cons A (fun j ↦ ddC (n + 1) X (g j)) : Fin (n + 1) → ↥(closedForms (n + 1) X)) i) e z) = 0 := by
  rw [mixedDet_ddC_sq A u g hg e hz hu]
  simp [h]

assert_no_sorry LeanGeometry.Kahler.metricMatrix_ddC_sq
assert_no_sorry LeanGeometry.Kahler.posSemidef_metricMatrix_ddC_sq
assert_no_sorry LeanGeometry.Kahler.mixedDet_ddC_sq
assert_no_sorry LeanGeometry.Kahler.mixedDensity_rank_one

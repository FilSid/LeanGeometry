module

public import LeanGeometry.Geometry.Kahler.AmbientMixed
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! # The weak complex Hessian in a fixed ambient embedding

A coefficient test consists of a compactly supported smooth real
function and a tuple of constant complex matrices. Pair the Hessian
of the test with the matrices and multiply by the potential. Keeping
the density additive before integration allows finite localization.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix TopologicalSpace
open scoped Manifold ContDiff Distributions

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin d → ℂ)
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Test" => 𝓓((⊤ : Opens W), ℝ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

omit [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] in
private theorem ambient_add (w A D : ↥(closedForms (n + 1) X))
    (p : X → W) (B : Fin n → Mat) (x : X) :
    ambientMixedDensity w (A + D) p B x =
      ambientMixedDensity w A p B x + ambientMixedDensity w D p B x := by
  let e := achart V x
  let z := e.val x
  let J := LinearMap.toMatrix' (fderiv ℂ (p ∘ e.val.symm) z).toLinearMap
  let C := fun i ↦ Jᴴ * B i * J
  let r : ℂ := (metricMatrix w e z).det.re
  change mixedDet.curryLeft (metricMatrix (A + D) e z) C / r =
    mixedDet.curryLeft (metricMatrix A e z) C / r + mixedDet.curryLeft (metricMatrix D e z) C / r
  rw [metricMatrix_add,map_add,_root_.add_apply,add_div]

/-- The normalized integrand of the distributional complex Hessian
against one coefficient test, relative to the reference volume. -/
@[expose] noncomputable def currentTest (w : ↥(closedForms (n + 1) X))
    (p : X → W) (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω (p ∘ e.val.symm) z) (f : X → ℝ) (B : Fin n → Mat) :
    Test →+ (X → ℂ) :=
  let t (η : Test) : FunR := ⟨η ∘ p,contMDiff_comp_projection p _ η.contDiff hp⟩
  AddMonoidHom.mk'
    (fun η x ↦ (f x : ℂ) * ambientMixedDensity w (ddC _ X (t η)) p B x) (by
      intro η θ
      funext x
      have he : t (η + θ) = t η + t θ := by ext y; rfl
      rw [he,map_add,ambient_add,mul_add]
      rfl)

/-- Evaluate using any smooth representative of the pulled-back
test on the regular part. -/
theorem currentTest_apply (w : ↥(closedForms (n + 1) X))
    (p : X → W) (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω (p ∘ e.val.symm) z) (f : X → ℝ) (B : Fin n → Mat)
    (η : Test) (t : FunR) (ht : ∀ x, t x = η (p x)) (x : X) :
    currentTest w p hp f B η x =
      (f x : ℂ) * ambientMixedDensity w (ddC _ X t) p B x := by
  have he : t = ⟨η ∘ p,contMDiff_comp_projection p _ η.contDiff hp⟩ := by
    ext y
    exact ht y
  rw [he]
  rfl

end LeanGeometry.Kahler

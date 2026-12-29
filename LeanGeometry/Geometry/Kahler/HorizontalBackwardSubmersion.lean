module

public import LeanGeometry.Geometry.Kahler.ConeGradient
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! # A holomorphic submersion from coordinate gradients

A chart differential sending the prescribed gradient fields to the
coordinate vectors has an explicit right inverse. This proves the
manifold submersion criterion even in complex dimension zero.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Function
open scoped Manifold ContDiff

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "C" => (Fin d → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The coordinate gradients split the differential onto the full
complex Euclidean target. -/
theorem holomorphic_submersion_of_coordinate_gradients (hw : IsPositiveForm w)
    (s : Fin d → FunR) (Z : X → C)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hdZ : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient (s i) e z) = Pi.single i 1) :
    ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, C) ω Z ∧ ∀ x, Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, C) Z x) := by
  have h : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, C) ω Z := by
    intro x
    rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
      contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
    exact hhol (achart V x) _ ((achart V x).val.map_source (mem_chart_source _ _))
  refine ⟨h,fun x ↦ ?_⟩
  let e := achart V x
  have hz := e.val.map_source (mem_chart_source _ _ : x ∈ e.val.source)
  rw [mfderiv, ite_eq_left ((h x).mdifferentiableAt (by simp)), ModelWithCorners.range_eq_univ,
    fderivWithin_univ]
  change Surjective (fderiv ℂ (Z ∘ e.val.symm) (e.val x))
  intro v
  refine ⟨∑ i, v i • hw.chartGradient (s i) e (e.val x), ?_⟩
  simp only [map_sum, map_smul, hdZ _ e _ hz]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

end LeanGeometry.Kahler

module

import LeanGeometry.KahlerRicciFlow.CalabiLaplacian
import Mathlib.Util.AssertNoSorry

open KAWA Matrix Complex Filter
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] {g b : ↥(closedForms n X)}

local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

example (hg : IsKahler g) (φ : FunR) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    let H := fderiv ℝ (fderiv ℝ (φ ∘ e.val.symm)) z
    complexLaplacian hg φ (e.val.symm z) = ∑ a : Fin n,
      (H (fun i ↦ P i a) (fun i ↦ P i a) +
        H (I • (fun i ↦ P i a)) (I • (fun i ↦ P i a))) / 4 :=
  complexLaplacian_frame hg φ e hz hP

-- Compute the Laplacian of the global Calabi function using the
-- Hessian of the local contraction in the specified chart.
example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    let H := fderiv ℝ (fderiv ℝ (calabiEnergy b g e)) z
    complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) = ∑ a : Fin n,
      (H (fun i ↦ P i a) (fun i ↦ P i a) +
        H (I • (fun i ↦ P i a)) (I • (fun i ↦ P i a))) / 4 := by
  have he : (calabiFunction hb hg ∘ e.val.symm) =ᶠ[𝓝 z] calabiEnergy b g e :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ calabiFunction_apply hb hg e hy
  have hd := (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  rw [complexLaplacian_frame hg _ e hz hP, hd]

assert_no_sorry KAWA.complexLaplacian_frame

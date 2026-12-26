module

import LeanGeometry.MeanCurvatureFlow.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! A degenerate cubic material chart cannot satisfy the smooth-inverse
requirement of `GeneralSmoothFlow.normal_velocity`. -/
open Function Filter Set
open scoped Manifold ContDiff Topology

example (u : (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (h : LeftInverse u (fun x i ↦ (x i) ^ 3)) :
    ¬ ContMDiffOn 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) ∞ u
      (Set.range (fun (x : Fin 1 → ℝ) i ↦ (x i) ^ 3)) := by
  intro hu
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x i ↦ (x i) ^ 3
  let s := Set.range f
  have hx : (0 : Fin 1 → ℝ) ∈ s := ⟨0, by ext i; simp [f]⟩
  have hd : DifferentiableWithinAt ℝ u s (f 0) := by
    have hh : ContDiffOn ℝ ∞ u s := contMDiffOn_iff_contDiffOn.mp hu
    have hf0 : f 0 = 0 := by ext i; simp [f]
    rw [hf0]
    exact (hh 0 hx).differentiableWithinAt (by simp)
  have hs : HasFDerivAt f (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) 0 := by
    rw [hasFDerivAt_pi']
    intro i
    simpa [f] using (hasFDerivAt_apply (𝕜 := ℝ) i (0 : Fin 1 → ℝ)).pow 3
  have he : ∀ᶠ z in 𝓝 (0 : Fin 1 → ℝ), f z ∈ s :=
    Filter.Eventually.of_forall fun z ↦ ⟨z, rfl⟩
  have hc := hd.hasFDerivWithinAt.comp_hasFDerivAt (f := f) 0 hs he
  have hf : (u ∘ f) = id := funext h
  rw [hf, ContinuousLinearMap.comp_zero] at hc
  have hi := (hasFDerivAt_id (𝕜 := ℝ) (0 : Fin 1 → ℝ)).unique hc
  have h1 := congrFun (DFunLike.congr_fun hi (fun _ ↦ 1)) 0
  norm_num at h1

-- The excluded map is nonetheless smooth, so forward regularity alone does
-- not make it a valid material chart.
example : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) ∞
    (fun (x : Fin 1 → ℝ) i ↦ (x i) ^ 3) := by
  rw [contMDiff_iff_contDiff]
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) i).pow 3

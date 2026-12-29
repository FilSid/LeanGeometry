module

import LeanGeometry.KahlerRicciFlow.KatoGradient
import Mathlib.Util.AssertNoSorry

open KAWA Matrix
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] {g : ↥(closedForms n X)}

local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

example (hg : IsKahler g) (φ : FunR) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    let D := fderiv ℝ (φ ∘ e.val.symm) z
    gradientNormSq hg φ (e.val.symm z) = ∑ a : Fin n,
      ((D (fun i ↦ P i a)) ^ 2 + (D (Complex.I • (fun i ↦ P i a))) ^ 2) / 4 :=
  gradientNormSq_frame hg φ e hz hP

-- Sum bounds for each pair of directions in a frame.
example (hg : IsKahler g) (φ : FunR) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) (C : Fin n → ℝ)
    (h : ∀ a, let D := fderiv ℝ (φ ∘ e.val.symm) z
              let v := fun i ↦ P i a
              (D v) ^ 2 + (D (Complex.I • v)) ^ 2 ≤ 4 * C a) :
    gradientNormSq hg φ (e.val.symm z) ≤ ∑ a, C a := by
  rw [gradientNormSq_frame hg φ e hz hP]
  refine Finset.sum_le_sum fun a _ ↦ (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr ?_
  rw [mul_comm (C a)]
  exact h a

assert_no_sorry KAWA.gradientNormSq_frame

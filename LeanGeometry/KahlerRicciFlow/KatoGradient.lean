module

public import LeanGeometry.Geometry.Kahler.MetricGradient
import Mathlib.Tactic.Ring

/-!
# The dual metric norm in a complex frame

The real directional derivatives in paired directions give the
Wirtinger normalization needed in the local Calabi gradient estimate.
-/

public section

namespace KAWA

open Matrix Complex
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] {g : ↥(closedForms n X)}

local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- If the inverse metric factors as `P * Pᴴ`, evaluate the complex
gradient norm using the columns of `P` and their multiples by `I`. -/
theorem gradientNormSq_frame (hg : IsKahler g) (φ : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    let D := fderiv ℝ (φ ∘ e.val.symm) z
    gradientNormSq hg φ (e.val.symm z) = ∑ a : Fin n,
      ((D (fun i ↦ P i a)) ^ 2 + (D (Complex.I • (fun i ↦ P i a))) ^ 2) / 4 := by
  intro D
  have h : gradientNormSq hg φ (e.val.symm z) =
      (partialCoeffs D ⬝ᵥ ((metricMatrix g e z)⁻¹ *ᵥ star (partialCoeffs D))).re := by
    rw [← trace_gradientForm_eq_normSq]
    have hr := congrArg Complex.re (gradientForm_trace hg φ e hz)
    exact hr
  rw [h, hP, ← mulVec_mulVec, dotProduct_mulVec, ← star_vecMul, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Pi.star_apply, vecMul, partialCoeffs_dotProduct, Complex.star_def,
    mul_re, conj_re, conj_im, holomorphicPart, LinearMap.coe_mk, AddHom.coe_mk]
  ring

end KAWA

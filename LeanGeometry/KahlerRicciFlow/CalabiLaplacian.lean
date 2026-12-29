module

public import LeanGeometry.KahlerRicciFlow.CalabiInvariant

/-!
# The complex Laplacian in a frame for the local Calabi estimate

Evaluate the Levi form along every column of a factor of the inverse
metric. Each column contributes two real Hessian evaluations with the
same normalization as the directional formula for the gradient.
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

/-- For a factorization of the inverse metric as `P * Pᴴ`, compute the
complex Laplacian using the columns of `P` and their rotations by `I`. -/
theorem complexLaplacian_frame (hg : IsKahler g) (φ : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    let H := fderiv ℝ (fderiv ℝ (φ ∘ e.val.symm)) z
    complexLaplacian hg φ (e.val.symm z) = ∑ a : Fin n,
      (H (fun i ↦ P i a) (fun i ↦ P i a) +
        H (I • (fun i ↦ P i a)) (I • (fun i ↦ P i a))) / 4 := by
  intro H
  have h := congrArg Complex.re (complexLaplacian_apply hg φ e hz)
  rw [ofReal_re, hP, trace_mul_cycle, trace_mul_comm, Matrix.trace, Complex.re_sum] at h
  refine h.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
  let v := fun i ↦ P i a
  change (star v ⬝ᵥ (leviMatrix H *ᵥ v)).re = _
  rw [dotProduct_leviMatrix]
  rfl

end KAWA

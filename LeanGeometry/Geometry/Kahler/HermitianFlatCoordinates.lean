module

public import LeanGeometry.Geometry.Complex.RealModel
public import LeanGeometry.Geometry.Kahler.RicciDensity
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Euclidean coordinates for a constant Hermitian metric

A linear injection pulls a positive definite Hermitian form back to a
positive definite form. Factor the latter to normalize a constant leaf
metric in complex linear coordinates, including for a zero-dimensional leaf.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace

/-- Simultaneously normalize all pairings of the pullback along an injection.
The coordinate change is linear over the original scalar field. -/
theorem exists_equiv_of_posDef_pullback {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    {H : Matrix ι ι 𝕜} (hH : H.PosDef) (J : (κ → 𝕜) →ₗ[𝕜] (ι → 𝕜))
    (hJ : Function.Injective J) :
    ∃ A : (κ → 𝕜) ≃L[𝕜] (κ → 𝕜), ∀ u v, star (J u) ⬝ᵥ (H *ᵥ J v) = star (A u) ⬝ᵥ A v := by
  classical
  let B := LinearMap.toMatrix' J
  have hB (u) : B *ᵥ u = J u := LinearMap.toMatrix'_mulVec J u
  have hi : Function.Injective B.mulVec := by rwa [show B.mulVec = J from funext hB]
  obtain ⟨R, hR, hr⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    (hH.conjTranspose_mul_mul_same hi).isStrictlyPositive
  refine ⟨(R.toLinearEquiv' hR.invertible).toContinuousLinearEquiv, fun u v ↦ ?_⟩
  change star (J u) ⬝ᵥ (H *ᵥ J v) = star (R *ᵥ u) ⬝ᵥ (R *ᵥ v)
  rw [← hB, ← hB, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    hr, star_eq_conjTranspose, ← mulVec_mulVec, dotProduct_mulVec,
    ← star_mulVec]

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "T" => euclideanModelEquiv d

/-- Normalize the metric at a point on any complex subspace. In the chart convention
the Hermitian form with real part the Riemannian metric is twice the metric matrix. -/
theorem IsPositiveForm.exists_euclidean_coordinates (hw : IsPositiveForm w)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (J : V(d) →L[ℂ] V(n)) (hJ : Function.Injective J) :
    ∃ A : V(d) ≃L[ℂ] V(d), (∀ u v, w.val e z ![J u, I • J v] = ⟪T (A u), T (A v)⟫_ℝ) ∧
      ∀ u, w.val e z ![J u, I • J u] = ∑ i, ‖A u i‖ ^ 2 := by
  have hH := hw.posDef e hz
  obtain ⟨A, hA⟩ := exists_equiv_of_posDef_pullback (hH.add hH) J.toLinearMap hJ
  have h (u v) : w.val e z ![J u, I • J v] = ⟪T (A u), T (A v)⟫_ℝ := by
    have hr := congrArg Complex.re (hA u v)
    rw [add_mulVec, dotProduct_add, add_re, ← two_mul, dotProduct_comm (star (A u))] at hr
    rw [metricMatrix_eval w e hz, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im]
    refine hr.trans ?_
    change (⟪T (A u), T (A v)⟫_ℂ).re = _
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  refine ⟨A, h, fun u ↦ ?_⟩
  rw [h, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  rfl

end LeanGeometry.Kahler

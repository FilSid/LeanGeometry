module

public import LeanGeometry.Bridges.Kahler.FiberVarianceGlobal

/-! # Variance bound for a score in an ambient curvature direction

The fiber differential may be rectangular and the ambient curvature
may be semidefinite.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory Complex Filter Set
open scoped ContDiff Manifold ComplexOrder ComplexConjugate

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)

/-- Recover the complex coefficient column from a real first
variation. The factor two is the Kähler form normalization. -/
theorem barCoeffs_eq_of_real_pairing {f : V → ℂ} {z b : V}
    (h : ∀ v : V, fderiv ℝ f z v = ((2 * (star b ⬝ᵥ v).re : ℝ) : ℂ)) :
    barCoeffs f z = b := by
  funext i
  simp only [barCoeffs, wirtingerBar, h, dotProduct_smul, dotProduct_single, mul_one,
    Pi.star_apply, Complex.star_def, smul_eq_mul, I_mul_re, conj_re, conj_im, neg_neg]
  apply Complex.ext <;>
    simp [inv_mul_eq_div, div_ofNat_re, div_ofNat_im]

/-- In chart coordinates a differential given by the ambient Ricci
pairing pulls back as the corresponding complex column. -/
theorem barCoeffs_eq_of_curvature_differential {f : V → ℂ} {z : V}
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (J : Matrix ι (Fin n) ℂ) (Q : ι → ℂ)
    (h : ∀ v : V, fderiv ℝ f z v = ((2 * (star Q ⬝ᵥ (P *ᵥ (J *ᵥ v))).re : ℝ) : ℂ)) :
    barCoeffs f z = Jᴴ *ᵥ (P *ᵥ Q) := by
  refine barCoeffs_eq_of_real_pairing fun v ↦ ?_
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
    star_mulVec, hP.eq, ← dotProduct_mulVec]
  exact h v

/-- Pulling the curvature back as a matrix and its mixed column
as a covector preserves the pointwise slope estimate. -/
theorem curvature_pullback_bound {P : Matrix ι ι ℂ} (hP : P.PosSemidef)
    (J : Matrix ι (Fin n) ℂ) (Q : ι → ℂ) (v : V) :
    ‖star (Jᴴ *ᵥ (P *ᵥ Q)) ⬝ᵥ v‖ ^ 2 ≤
    (star Q ⬝ᵥ (P *ᵥ Q)).re * (star v ⬝ᵥ ((Jᴴ * P * J) *ᵥ v)).re := by
  classical
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
    star_mulVec, hP.isHermitian.eq, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec (star v), ← star_mulVec]
  exact norm_curvature_pair_sq_le hP Q (J *ᵥ v)

namespace IsPositiveForm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)}
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Scalar weighted variance in an arbitrary ambient direction.
The ambient data are required only pointwise, together with
integrability of the curvature in that direction. -/
theorem variance_le_of_pullback_curvature (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) (S : FunC)
    (P : X → Matrix ι ι ℂ) (J : X → Matrix ι (Fin n) ℂ) (Q : X → ι → ℂ)
    (hreg : ∀ g : X → ℂ, MemLp g 2 (hw.measureOfVolume Ω) →
      (∀ u, (∫ x, conj (g x) * hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)) = 0) →
      ∃ u : FunC, g =ᵐ[hw.measureOfVolume Ω] (u : X → ℂ))
    (hR : Integrable (fun x ↦ (star (Q x) ⬝ᵥ (P x *ᵥ Q x)).re) (hw.measureOfVolume Ω))
    (hp : ∀ x, (P x).PosSemidef)
    (hRic : ∀ x, let e := achart V x
      metricMatrix (ricciVolume Ω) e (e.val x) = (J x)ᴴ * P x * J x)
    (hS : ∀ x, let e := achart V x
      barCoeffs (S ∘ e.val.symm) (e.val x) = (J x)ᴴ *ᵥ (P x *ᵥ Q x)) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤
      ∫ x, (star (Q x) ⬝ᵥ (P x *ᵥ Q x)).re ∂μ := by
  refine hw.variance_le_of_curvature_test Ω S _ hreg hR
    (fun x ↦ (Complex.nonneg_iff.mp ((hp x).dotProduct_mulVec_nonneg _)).1) ?_ ?_
  · intro x
    dsimp only
    rw [hRic x]
    exact (hp x).conjTranspose_mul_mul_same (J x)
  · intro x
    dsimp only
    intro v
    rw [hS x, hRic x]
    exact curvature_pullback_bound (hp x) (J x) (Q x) v

end IsPositiveForm
end LeanGeometry.Kahler

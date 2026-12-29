module

public import LeanGeometry.Geometry.Kahler.ConeGradient
import LeanGeometry.Geometry.Complex.RealModel
import LeanGeometry.Geometry.Kahler.PrimitiveFrames
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Infinitesimal homogeneity of holomorphic coordinates

The normalized squared norm of a holomorphic map has Levi matrix one half
of the Gram matrix of its differential. Consequently, a projected-gradient
identity determines the pushforward of the original gradient by duality
against the image of that differential.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix
open scoped Manifold ContDiff ComplexOrder RealInnerProductSpace

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}

local notation "V" => (Fin n → ℂ)
local notation "C" => (Fin d → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem fderiv_of_two_mul_eq_sum_norm_sq {u : V → C} {g : V → ℝ} {z : V}
    (hu : DifferentiableAt ℂ u z) (a : ℝ)
    (hg : ∀ y, 2 * g y = a * ∑ j, ‖u y j‖ ^ 2) (v : V) :
    fderiv ℝ g z v = a * (star (fderiv ℂ u z v) ⬝ᵥ u z).re := by
  let T := euclideanModelEquiv d
  have hd := ((T.toContinuousLinearMap.hasFDerivAt.comp z
    (hu.hasFDerivAt.restrictScalars ℝ)).norm_sq).const_mul (a / 2)
  have hr (x y : EuclideanSpace ℂ (Fin d)) : ⟪x, y⟫ = (inner ℂ x y).re := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have he : g = fun y ↦ (a / 2) * ‖(T.toContinuousLinearMap ∘ u) y‖ ^ 2 := by
    funext y
    rw [EuclideanSpace.norm_sq_eq]
    change g y = (a / 2) * ∑ j, ‖u y j‖ ^ 2
    linarith only [hg y]
  rw [he, hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm, hr, EuclideanSpace.inner_eq_star_dotProduct]
  change (a / 2) * (2 • (u z ⬝ᵥ star (fderiv ℂ u z v)).re) = _
  rw [dotProduct_comm (u z), two_nsmul]
  ring

/-- The Levi form of half the squared norm of a holomorphic map is
the pullback of the Euclidean metric with Hermitian coefficient one half. -/
theorem metricMatrix_ddC_half_sum_norm_sq (Z : X → C)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (hp : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let D := LinearMap.toMatrix' (fderiv ℂ (Z ∘ e.val.symm) z).toLinearMap
    metricMatrix (ddC n X p) e z = (1 / 2 : ℝ) • (Dᴴ * D) := by
  classical
  intro D
  have he : p = (1 / 2 : ℝ) • ∑ i, smoothProjectionSq Z hhol i := by
    apply ContMDiffMap.ext
    intro x
    let ev : FunR →+ ℝ := { toFun := (· x), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    change p x = (1 / 2 : ℝ) * ev (∑ i, smoothProjectionSq Z hhol i)
    rw [map_sum]
    change p x = (1 / 2 : ℝ) * ∑ i, ‖Z x i‖ ^ 2
    linarith only [hp x]
  rw [he, map_smul, map_sum, metricMatrix_smul, metricMatrix_flat_pullback Z hhol e hz]

/-- A holomorphic map whose squared norm gives the two potentials sends a
projected-gradient relation to a radial derivative, provided its value lies
in the image of its differential at the point. -/
theorem IsPositiveForm.fderiv_chartGradient_eq_smul_of_projected_gradient (hw : IsPositiveForm w)
    (f G p : FunR) (Z : X → C) (a : ℝ)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hG : ∀ x, 2 * G x = a * ∑ i, ‖Z x i‖ ^ 2)
    (hp : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hgrad : hw.chartGradient G e z =
      ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ hw.chartGradient f e z)
    (hZ : Z (e.val.symm z) ∈ Set.range (fderiv ℂ (Z ∘ e.val.symm) z)) :
    fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) = (a : ℂ) • Z (e.val.symm z) := by
  let D := fderiv ℂ (Z ∘ e.val.symm) z
  let J := LinearMap.toMatrix' D.toLinearMap
  let A := metricMatrix w e z
  let B := metricMatrix (ddC n X p) e z
  let Q := hw.chartGradient f e z
  have hJ (v : V) : J *ᵥ v = D v := LinearMap.toMatrix'_mulVec D.toLinearMap v
  have hBQ : A *ᵥ hw.chartGradient G e z = B *ᵥ Q := by
    change hw.chartGradient G e z = (A⁻¹ * B) *ᵥ Q at hgrad
    rw [hgrad, mulVec_mulVec, A.mul_nonsing_inv_cancel_left B
      ((Matrix.isUnit_iff_isUnit_det _).mp (hw.posDef e hz).isUnit)]
  have hB : B = (1 / 2 : ℝ) • (Jᴴ * J) := metricMatrix_ddC_half_sum_norm_sq Z hhol p hp e hz
  have hpair (v : V) : fderiv ℝ (G ∘ e.val.symm) z v =
      (star (D v) ⬝ᵥ D Q).re := by
    rw [← hw.chartGradient_pairing G e hz, metricMatrix_eval w e hz, mulVec_smul,
      dotProduct_smul, smul_eq_mul, I_mul_im]
    change 2 * (star (hw.chartGradient G e z) ⬝ᵥ (A *ᵥ v)).re = _
    rw [← star_hermitian_pairing (metricMatrix_isHermitian w e hz) v
      (hw.chartGradient G e z), Complex.star_def, conj_re, hBQ, hB,
      smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_mulVec (star v) Jᴴ, ← star_mulVec, hJ, hJ]
    ring
  obtain ⟨v, hv⟩ := hZ
  change D v = Z (e.val.symm z) at hv
  let U := D Q - (a : ℂ) • Z (e.val.symm z)
  have hu : D (Q - (a : ℂ) • v) = U := by rw [map_sub, map_smul, hv]
  have hn := fderiv_of_two_mul_eq_sum_norm_sq ((hhol e z hz).differentiableAt (by simp))
    a (fun y ↦ hG (e.val.symm y)) (Q - (a : ℂ) • v)
  change fderiv ℝ (G ∘ e.val.symm) z _ = a * (star (D _) ⬝ᵥ Z (e.val.symm z)).re at hn
  rw [hpair, hu] at hn
  have hzero : (star U ⬝ᵥ U).re = 0 := by
    change (star U ⬝ᵥ (D Q - (a : ℂ) • Z (e.val.symm z))).re = 0
    rw [dotProduct_sub, dotProduct_smul, sub_re, smul_eq_mul, re_ofReal_mul, hn, sub_self]
  have hU : U = 0 := by
    by_contra hne
    exact (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hne)).1.ne' hzero
  exact sub_eq_zero.mp hU

end LeanGeometry.Kahler

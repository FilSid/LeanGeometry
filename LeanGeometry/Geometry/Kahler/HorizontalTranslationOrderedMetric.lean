module

public import LeanGeometry.Geometry.Kahler.ConeGradient
public import LeanGeometry.Geometry.Kahler.HolomorphicProduct
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.Linarith

/-! # Product metric from a translated projection

The complex gradients dual to the coordinate differentials give the
orthogonal projection onto the Euclidean factor. Recover the matrix
identity in an arbitrary ordering of the two blocks.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
variable {n m d : ℕ}

private theorem split_pairing {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (L : V(n) →L[ℂ] V(d)) (U : Fin d → V(n))
    (hL : ∀ i, L (U i) = Pi.single i 1)
    (hU : ∀ i v, star (U i) ⬝ᵥ (M *ᵥ v) = (2 : ℂ)⁻¹ * L v i)
    (u v : V(n)) :
    let P := fun a ↦ ∑ i, L a i • U i
    star u ⬝ᵥ (M *ᵥ v) = (2 : ℂ)⁻¹ * (star (L u) ⬝ᵥ L v) +
      star (u - P u) ⬝ᵥ (M *ᵥ (v - P v)) := by
  intro P
  have hp (x y : V(n)) : star (P x) ⬝ᵥ (M *ᵥ y) = (2 : ℂ)⁻¹ * (star (L x) ⬝ᵥ L y) := by
    unfold P
    rw [star_sum, sum_dotProduct]
    conv_rhs => rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [star_smul, smul_dotProduct, smul_eq_mul, hU, Pi.star_apply, mul_left_comm]
  have hker : L (u - P u) = 0 := by
    rw [map_sub, sub_eq_zero]
    unfold P
    simp only [map_sum, map_smul, hL]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have ho : star (u - P u) ⬝ᵥ (M *ᵥ P v) = 0 := by
    rw [← star_hermitian_pairing hM, hp, hker, dotProduct_zero, mul_zero, star_zero]
  rw [mulVec_sub, dotProduct_sub, ho, sub_zero, star_sub, sub_dotProduct, hp, add_sub_cancel]

private theorem block_pairing (B : Matrix (Fin m) (Fin m) ℂ) (σ : Fin n ≃ Fin d ⊕ Fin m)
    (x y : V(d)) (u v : V(m)) :
    star (fun i ↦ Sum.elim x u (σ i)) ⬝ᵥ (productMatrix σ B *ᵥ
      (fun i ↦ Sum.elim y v (σ i))) =
      (2 : ℂ)⁻¹ * (star x ⬝ᵥ y) + star u ⬝ᵥ (B *ᵥ v) := by
  let A := (2 : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)
  have he : (2 : ℂ)⁻¹ * (star x ⬝ᵥ y) = star x ⬝ᵥ (A *ᵥ y) := by
    rw [show A = _ from rfl, smul_mulVec, one_mulVec, dotProduct_smul, real_smul,
      ofReal_inv, ofReal_ofNat]
  rw [he, dot_mulVec_eq_sum_sum, dot_mulVec_eq_sum_sum, dot_mulVec_eq_sum_sum,
    ← Equiv.sum_comp σ.symm]
  conv_lhs => arg 2; ext j; rw [← Equiv.sum_comp σ.symm]
  simp only [Fintype.sum_sum_type, productMatrix, submatrix_apply, Equiv.apply_symm_apply,
    Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
    fromBlocks_apply₂₂, Pi.star_apply, A]

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(m) N] [IsManifold 𝓘(ℂ, V(n)) ω X]
    {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

private theorem gradient_dual (hw : IsPositiveForm w) (s : Fin d → FunR) (Z : X → V(d))
    (hs : ∀ x i, (Z x i).re = s i x) (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (hd : DifferentiableAt ℂ (Z ∘ e.val.symm) z) (i : Fin d) (v : V(n)) :
    star (hw.chartGradient (s i) e z) ⬝ᵥ (metricMatrix w e z *ᵥ v) =
      (2 : ℂ)⁻¹ * fderiv ℂ (Z ∘ e.val.symm) z v i := by
  let R : V(d) →L[ℝ] ℝ := reCLM.comp (ContinuousLinearMap.proj i)
  have he : s i ∘ e.val.symm = R ∘ (Z ∘ e.val.symm) := funext fun a ↦ (hs _ i).symm
  have hr (b : V(n)) :
      2 * (star (hw.chartGradient (s i) e z) ⬝ᵥ (metricMatrix w e z *ᵥ b)).re =
      (fderiv ℂ (Z ∘ e.val.symm) z b i).re := by
    have h := hw.chartGradient_pairing (s i) e hz b
    rw [metricMatrix_eval w e hz, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im, he,
      (R.hasFDerivAt.comp z (hd.hasFDerivAt.restrictScalars ℝ)).fderiv] at h
    exact h
  have hi := hr (I • v)
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_re, map_smul, Pi.smul_apply,
    smul_eq_mul, I_mul_re] at hi
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [mul_inv_cancel_left₀ (two_ne_zero : (2 : ℂ) ≠ 0), two_mul]
  apply Complex.ext
  · rw [add_re, ← two_mul, hr]
  · rw [add_im]
    linarith only [hi]

private theorem joined_chart (σ : Fin n ≃ Fin d ⊕ Fin m)
    (Z : V(n) → V(d)) (p : V(n) → V(m)) {z : V(n)}
    (hZ : ContDiffAt ℂ ω Z z) (hp : ContDiffAt ℂ ω p z) :
    let F := fun y i ↦ Sum.elim (Z y) (p y) (σ i)
    ContDiffAt ℂ ω F z ∧ ∀ v, fderiv ℂ F z v =
      fun i ↦ Sum.elim (fderiv ℂ Z z v) (fderiv ℂ p z v) (σ i) := by
  let L : (V(d) × V(m)) →L[ℂ] V(n) := ContinuousLinearMap.pi fun i ↦
    Sum.elim (fun j ↦ (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ V(d) V(m)))
      (fun j ↦ (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ V(d) V(m))) (σ i)
  have he : (fun y i ↦ Sum.elim (Z y) (p y) (σ i)) = L ∘ (fun y ↦ (Z y,p y)) := by
    funext y i
    simp only [L, Function.comp_apply, ContinuousLinearMap.pi_apply]
    cases σ i <;> rfl
  rw [he]
  refine ⟨L.contDiff.contDiffAt.comp z (hZ.prodMk hp), fun v ↦ ?_⟩
  rw [(L.hasFDerivAt.comp z ((hZ.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hp.differentiableAt (by simp)).hasFDerivAt)).fderiv]
  funext i
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply]
  cases σ i <;> rfl

/-- A holomorphic homeomorphism onto the product is isometric when
the first projections have the given dual gradients and the second
projection pulls the fiber metric back to the vertical summand. -/
theorem isHolomorphicProduct_of_vertical_pairing (hw : IsPositiveForm w)
    (s : Fin d → FunR) (σ : Fin n ≃ Fin d ⊕ Fin m) (φ : X ≃ₜ V(d) × N)
    (hs : ∀ x i, ((φ x).1 i).re = s i x)
    (h : ∀ (e : Chart n X) (g : Chart m N) z, z ∈ e.val.target →
      (φ (e.val.symm z)).2 ∈ g.val.source →
      let Z := fun y ↦ (φ (e.val.symm y)).1
      let p := fun y ↦ g.val (φ (e.val.symm y)).2
      let P := fun u ↦ ∑ i, fderiv ℂ Z z u i • hw.chartGradient (s i) e z
      ContDiffAt ℂ ω Z z ∧ ContDiffAt ℂ ω p z ∧
      (∀ i, fderiv ℂ Z z (hw.chartGradient (s i) e z) = Pi.single i 1) ∧
      ∀ u v, b.val g (p z) ![fderiv ℂ p z u,fderiv ℂ p z v] =
        w.val e z ![u - P u,v - P v]) : IsHolomorphicProduct w b σ φ := by
  intro e g z hz hg
  let Z := fun y ↦ (φ (e.val.symm y)).1
  let p := fun y ↦ g.val (φ (e.val.symm y)).2
  let U := fun i ↦ hw.chartGradient (s i) e z
  let F := productCoordinates σ φ e g
  let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
  obtain ⟨hZ,hp,hd,hi⟩ := h e g z hz hg
  obtain ⟨hf,hj⟩ := joined_chart σ Z p hZ hp
  refine ⟨hf, metricMatrix_eq_of_eval w e fun u v ↦ ?_⟩
  have hJ (x : V(n)) : J *ᵥ x = fun i ↦
      Sum.elim (fderiv ℂ Z z x) (fderiv ℂ p z x) (σ i) :=
    (LinearMap.toMatrix'_mulVec _ x).trans (hj x)
  have hu := gradient_dual hw s (fun x ↦ (φ x).1) hs e hz (hZ.differentiableAt (by simp))
  have he := split_pairing (metricMatrix_isHermitian w e hz) (fderiv ℂ Z z) U hd hu u v
  change w.val e z ![u,v] = 2 * (star u ⬝ᵥ
    ((Jᴴ * productMatrix σ (metricMatrix b g (p z)) * J) *ᵥ v)).im
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star u) Jᴴ, ← star_mulVec,
    hJ, hJ, block_pairing, add_im, mul_add, ← metricMatrix_eval b g (g.val.map_source hg),
    hi, metricMatrix_eval w e hz, metricMatrix_eval w e hz, he, add_im, mul_add]

end LeanGeometry.Kahler

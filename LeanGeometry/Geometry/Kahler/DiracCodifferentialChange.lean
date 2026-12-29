module

public import LeanGeometry.Geometry.Kahler.DiracDolbeaultChange
import LeanGeometry.Geometry.Kahler.DiracBochnerLift
import LeanGeometry.Analysis.Matrix.JacobiDet
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Module

/-! # Coordinate invariance of the weighted codifferential

Differentiating the exterior action of a holomorphic Jacobian introduces its
logarithmic derivative. Symmetry in the two derivative indices annihilates the
term containing two contractions, leaving the trace. This is precisely the
holomorphic derivative of the logarithm of the real volume Jacobian.
-/

public section

namespace LeanGeometry
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology

variable {n : ℕ}
local notation "W" => (Finset (Fin n) → ℂ)

namespace Exterior

private theorem annihilate_mul_infinitesimal_add (A : M n) (i : Fin n) :
    annihilate i * infinitesimal A +
      (∑ k, ∑ j, A k j • (create k * (annihilate i * annihilate j))) =
      ∑ j, A i j • annihilate j := by
  simp only [infinitesimal_apply, Matrix.mul_sum, Matrix.mul_smul, ← Finset.sum_add_distrib,
    ← smul_add, ← Matrix.mul_assoc, ← Matrix.add_mul, annihilate_create_add, ite_mul,
    Matrix.one_mul, Matrix.zero_mul, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Contracting an infinitesimal exterior action with symmetric lower indices
keeps only the trace term. -/
theorem sum_annihilate_mul_infinitesimal (B : Fin n → M n)
    (hB : ∀ i j k, B i k j = B j k i) :
    ∑ i, annihilate i * infinitesimal (B i) = ∑ i, (B i).trace • annihilate i := by
  have hzero (k : Fin n) :
      ∑ i, ∑ j, B i k j • (create k * (annihilate i * annihilate j)) = 0 := by
    let T := ∑ i, ∑ j, B i k j • (create k * (annihilate i * annihilate j))
    have hT : T = -T := by
      unfold T
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hB i, eq_neg_of_add_eq_zero_left (annihilate_annihilate_add i j), Matrix.mul_neg,
        smul_neg]
    refine Matrix.ext fun I J ↦ add_self_eq_zero.mp ?_
    exact congrArg (fun X : Spin n ↦ X I J) (eq_neg_iff_add_eq_zero.mp hT)
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
    annihilate_mul_infinitesimal_add (B i) i
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i k ↦
    ∑ j, B i k j • (create k * (annihilate i * annihilate j)))] at h
  simp only [hzero, Finset.sum_const_zero, add_zero] at h
  rw [h, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hB k i k]

private theorem contract_change {A : M n} (hA : IsUnit A) {U V : Fin n → W}
    (h : ∀ i, ∑ k, A k i • V k = lift A *ᵥ U i) :
    ∑ k, annihilate k *ᵥ V k = lift A *ᵥ ∑ i, annihilate i *ᵥ U i := by
  let Y := fun k ↦ lift A⁻¹ *ᵥ V k
  have hd := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hv (k : Fin n) : V k = lift A *ᵥ Y k := by
    unfold Y
    rw [mulVec_mulVec, ← lift_mul, Matrix.mul_nonsing_inv A hd,
      lift_one, one_mulVec]
  have hu (i : Fin n) : U i = ∑ k, A k i • Y k := by
    simp only [Y, ← mulVec_smul, ← mulVec_sum, h, mulVec_mulVec, ← lift_mul,
      Matrix.nonsing_inv_mul A hd, lift_one, one_mulVec]
  calc
    _ = ∑ k, annihilate k *ᵥ (lift A *ᵥ Y k) :=
      Finset.sum_congr rfl fun k _ ↦ congrArg (annihilate k *ᵥ ·) (hv k)
    _ = _ := by
      simp only [hu, mulVec_sum, mulVec_smul, mulVec_mulVec, annihilate_mul_lift, sum_mulVec,
        smul_mulVec]
      rw [Finset.sum_comm]

end Exterior

namespace Kahler

open KAWA Complex Exterior
local notation "V" => (Fin n → ℂ)

section Density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {A : E → M n}

private theorem det_diff (hA : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y ↦ (A y).det) x := by
  have hd : ContDiffAt ℝ 1 (fun B : M n ↦ B.det) (A x) := by
    have he : ContDiffAt ℝ 1 (fun B : M n ↦ (B : Fin n → Fin n → ℂ)) (A x) := contDiffAt_id
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦
      contDiffAt_pi.mp (contDiffAt_pi.mp he (σ i)) i)
  exact hd.differentiableAt_one.comp x hA

private theorem log_det_norm_diff (hA : DifferentiableAt ℝ A x) (hi : IsUnit (A x)) :
    DifferentiableAt ℝ (fun y ↦ Real.log (normSq (A y).det)) x := by
  have hn := ((Matrix.isUnit_iff_isUnit_det _).mp hi).ne_zero
  simp only [Complex.normSq_eq_norm_sq]
  exact ((det_diff hA).norm_sq ℝ).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))

private theorem log_det_norm_derivative (hA : DifferentiableAt ℝ A x) (hi : IsUnit (A x))
    (v : E) :
    fderiv ℝ (fun y ↦ Real.log (normSq (A y).det)) x v =
      2 * ((A x)⁻¹ * fderiv ℝ A x v).trace.re := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hi
  have hp : ‖(A x).det‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hd.ne_zero)
  have hf := (det_diff hA).hasFDerivAt.norm_sq.log hp
  simp only [Complex.normSq_eq_norm_sq]
  rw [hf.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat, Complex.inner, fderiv_det_apply hA hd]
  rw [mul_comm (A x).det, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, ← mul_assoc (2 : ℝ),
    mul_comm (2 * _), inv_mul_cancel_left₀ hp]

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Jacobi's formula for the real volume factor of a holomorphic matrix.
The Wirtinger derivative eliminates the contribution from the conjugate determinant. -/
theorem wirtinger_log_normSq_det (hA : DifferentiableAt ℂ A x) (hi : IsUnit (A x)) (v : E) :
    wirtinger (fun y ↦ (Real.log (normSq (A y).det) : ℂ)) x v =
      ((A x)⁻¹ * fderiv ℂ A x v).trace := by
  have hr := hA.restrictScalars ℝ
  rw [wirtinger_eq_ofReal (log_det_norm_diff hr hi), log_det_norm_derivative hr hi,
    log_det_norm_derivative hr hi]
  erw [hA.fderiv_restrictScalars ℝ]
  change (2 : ℂ)⁻¹ • (((2 * ((A x)⁻¹ * fderiv ℂ A x v).trace.re : ℝ) : ℂ) -
    I • ((2 * ((A x)⁻¹ * fderiv ℂ A x (I • v)).trace.re : ℝ) : ℂ)) = _
  simp only [map_smul, Matrix.mul_smul, trace_smul,
    smul_eq_mul, I_mul_re, ofReal_mul, ofReal_ofNat, ofReal_neg]
  conv_rhs => rw [← Complex.re_add_im ((A x)⁻¹ * fderiv ℂ A x v).trace]
  ring

end Density

variable {H : (Fin n → ℂ) → (Fin n → ℂ)} {z : Fin n → ℂ}
    {L R : (Fin n → ℂ) → ℝ}

local notation "J" => (fun y ↦ LinearMap.toMatrix' (ContinuousLinearMap.toLinearMap (fderiv ℂ H y)))

section Composition

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] {u : (Fin n → ℂ) → F}

private theorem wirtinger_smul_dir (f : V → F) (z v : V) (c : ℂ) :
    wirtinger f z (c • v) = c • wirtinger f z v := by
  have he (w : V) : fderiv ℝ f z (c • w) =
      (c.re : ℂ) • fderiv ℝ f z w + (c.im : ℂ) • fderiv ℝ f z (I • w) := by
    have hc : c • w = c.re • w + c.im • (I • w) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul c.im, smul_smul, ← add_smul, Complex.re_add_im]
    rw [hc, map_add, map_smul, map_smul, ← IsScalarTower.algebraMap_smul ℂ c.re,
      ← IsScalarTower.algebraMap_smul ℂ c.im]
    rfl
  rw [wirtinger, wirtinger, smul_comm I c, he, he, smul_smul I I, I_mul_I, neg_one_smul, map_neg]
  conv_rhs =>
    lhs
    rw [← Complex.re_add_im c]
  match_scalars <;> ring_nf
  rw [I_sq]
  ring

private theorem wirtinger_comp_basis (hu : DifferentiableAt ℝ u (H z))
    (hH : DifferentiableAt ℂ H z) (i : Fin n) :
    wirtinger (u ∘ H) z (Pi.single i 1) =
      ∑ k, J z k i • wirtinger u (H z) (Pi.single k 1) := by
  have h (v : V) : wirtinger (u ∘ H) z v = wirtinger u (H z) (fderiv ℂ H z v) := by
    erw [wirtinger, wirtinger, fderiv_comp z hu (hH.restrictScalars ℝ),
      hH.fderiv_restrictScalars ℝ]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_smul]
  have he (v : V) : ∑ k, v k • (Pi.single k 1 : V) = v := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ (Fin n)).sum_repr v
  rw [h]
  conv_lhs =>
    arg 3
    rw [← he (fderiv ℂ H z (Pi.single i 1))]
  simp only [← wirtinger_smul_dir]
  simp only [wirtinger, Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib]
  rfl

/-- Pulling back the weight by a holomorphic map, without a volume correction,
transforms the weighted derivatives as covectors. -/
theorem weightedPartial_comp (hu : DifferentiableAt ℝ u (H z)) (hR : DifferentiableAt ℝ R (H z))
    (hH : DifferentiableAt ℂ H z) (i : Fin n) :
    weightedPartial (R ∘ H) i (u ∘ H) z =
      ∑ k, J z k i • weightedPartial R k u (H z) := by
  have hw := wirtinger_comp_basis (ofRealCLM.differentiableAt.comp (H z) hR) hH i
  unfold weightedPartial
  rw [wirtinger_comp_basis hu hH]
  change _ + wirtinger ((ofRealCLM ∘ R) ∘ H) z (Pi.single i 1) • u (H z) = _
  rw [hw, Finset.sum_smul]
  simp only [smul_eq_mul, smul_add, Finset.sum_add_distrib, smul_smul]
  rfl

end Composition

private theorem jac_diff_symm (hH : ContDiffAt ℂ 2 H z) :
    DifferentiableAt ℂ J z ∧ ∀ i j k,
      ((J z)⁻¹ * fderiv ℂ J z (Pi.single i 1)) k j =
      ((J z)⁻¹ * fderiv ℂ J z (Pi.single j 1)) k i := by
  let T : (V →L[ℂ] V) →L[ℂ] M n :=
    LinearMap.toContinuousLinearMap (LinearMap.toMatrix'.toLinearMap.comp
      (ContinuousLinearMap.coeLM ℂ))
  have hd := (hH.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have ht : HasFDerivAt J (T.comp (fderiv ℂ (fderiv ℂ H) z)) z :=
    T.hasFDerivAt.comp z hd.hasFDerivAt
  refine ⟨ht.differentiableAt, fun i j k ↦ ?_⟩
  rw [ht.fderiv, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (_ * ·) ?_
  exact congrFun ((hH.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)) a

variable {u v : (Fin n → ℂ) → Finset (Fin n) → ℂ}

private theorem weightedPartial_log_change {A : V → M n} (hA : DifferentiableAt ℂ A z)
    (hi : IsUnit (A z)) (hR : DifferentiableAt ℝ R z)
    (hL : ∀ᶠ y in 𝓝 z, L y = R y + Real.log (normSq (A y).det)) (u : V → W) (i : Fin n) :
    weightedPartial L i u z =
      ((A z)⁻¹ * fderiv ℂ A z (Pi.single i 1)).trace • u z + weightedPartial R i u z := by
  let b := fun y ↦ Real.log (normSq (A y).det)
  have he : (fun y ↦ (L y : ℂ)) =ᶠ[𝓝 z] fun y ↦ (b y : ℂ) + (R y : ℂ) := by
    filter_upwards [hL] with y hy
    rw [hy, ofReal_add, add_comm]
  have hb := ofRealCLM.differentiableAt.comp z (log_det_norm_diff (hA.restrictScalars ℝ) hi)
  have hw : wirtinger (fun y ↦ (L y : ℂ)) z (Pi.single i 1) =
      wirtinger (fun y ↦ (b y : ℂ)) z (Pi.single i 1) +
      wirtinger (fun y ↦ (R y : ℂ)) z (Pi.single i 1) := by
    unfold wirtinger
    erw [he.fderiv_eq, fderiv_fun_add hb (ofRealCLM.differentiableAt.comp z hR)]
    simp only [_root_.add_apply, smul_add, add_sub_add_comm]
    rfl
  unfold weightedPartial
  unfold b at hw
  rw [hw, wirtinger_log_normSq_det hA hi, add_smul, add_left_comm]

private theorem weightedPartial_lift {A : V → M n} (hA : DifferentiableAt ℂ A z)
    (hi : IsUnit (A z)) (hu : DifferentiableAt ℝ u z) (R : V → ℝ) (i : Fin n) :
    weightedPartial R i (fun y ↦ lift (A y) *ᵥ u y) z =
      lift (A z) *ᵥ (infinitesimal ((A z)⁻¹ * fderiv ℂ A z (Pi.single i 1)) *ᵥ u z +
        weightedPartial R i u z) := by
  have hw (x : V) : wirtinger A z x = fderiv ℂ A z x := by
    erw [wirtinger, hA.fderiv_restrictScalars ℝ]
    change (2 : ℂ)⁻¹ • (fderiv ℂ A z x - I • fderiv ℂ A z (I • x)) = _
    rw [map_smul, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ,
      inv_smul_smul₀ (by norm_num)]
  have hd : DifferentiableAt ℝ (fun y ↦ lift (A y)) z :=
    ((contDiff_lift n).differentiable (by simp) (A z)).comp z (hA.restrictScalars ℝ)
  rw [weightedPartial_mulVec R i hd hu, wirtinger_lift_of_isUnit (hA.restrictScalars ℝ) hi,
    hw, mulVec_add, mulVec_mulVec]

private theorem weightedPartial_congr {u v : V → W} (he : u =ᶠ[𝓝 z] v)
    (R : V → ℝ) (i : Fin n) : weightedPartial R i u z = weightedPartial R i v z := by
  unfold weightedPartial wirtinger
  rw [he.fderiv_eq, he.eq_of_nhds]

/-- The weighted codifferential is natural for holomorphic changes of coordinates.
The log densities differ by the logarithm of the real Jacobian. -/
theorem polyCodifferential_change (hH : ContDiffAt ℂ 2 H z) (hJ : IsUnit (J z))
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v (H z))
    (hvu : ∀ᶠ y in 𝓝 z, v (H y) = lift (J y) *ᵥ u y)
    (hR : DifferentiableAt ℝ R (H z))
    (hL : ∀ᶠ y in 𝓝 z, L y = R (H y) + Real.log (normSq (J y).det)) :
    polyCodifferential R v (H z) = lift (J z) *ᵥ polyCodifferential L u z := by
  obtain ⟨hd, hs⟩ := jac_diff_symm hH
  have hh := hH.differentiableAt two_ne_zero
  let B := fun i ↦ (J z)⁻¹ * fderiv ℂ J z (Pi.single i 1)
  let U := fun i ↦ infinitesimal (B i) *ᵥ u z + weightedPartial (R ∘ H) i u z
  have he : v ∘ H =ᶠ[𝓝 z] fun y ↦ lift (J y) *ᵥ u y := hvu
  have hdU (i : Fin n) : ∑ k, J z k i • weightedPartial R k v (H z) = lift (J z) *ᵥ U i := by
    rw [← weightedPartial_comp hv hR hh, weightedPartial_congr he, weightedPartial_lift hd hJ hu]
  have hw (i : Fin n) : weightedPartial L i u z =
      (B i).trace • u z + weightedPartial (R ∘ H) i u z :=
    weightedPartial_log_change hd hJ (hR.comp z (hh.restrictScalars ℝ)) hL u i
  have hc : ∑ i, annihilate i *ᵥ U i =
      ∑ i, annihilate i *ᵥ weightedPartial L i u z := by
    simp only [hw, U, mulVec_add, mulVec_mulVec, mulVec_smul, Finset.sum_add_distrib]
    rw [← sum_mulVec, sum_annihilate_mul_infinitesimal B hs, sum_mulVec]
    simp only [smul_mulVec]
  rw [polyCodifferential, polyCodifferential, mulVec_neg, contract_change hJ hdU, hc]

/-- Naturality of the sum of the two first-order operators. -/
theorem polyDirac_change {G K : V → M n} (hH : ContDiffAt ℂ 2 H z) (hJ : IsUnit (J z))
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v (H z))
    (hvu : ∀ᶠ y in 𝓝 z, v (H y) = lift (J y) *ᵥ u y)
    (hG : G z = (J z)ᴴ * K (H z) * J z) (hR : DifferentiableAt ℝ R (H z))
    (hL : ∀ᶠ y in 𝓝 z, L y = R (H y) + Real.log (normSq (J y).det)) :
    polyDirac K R v (H z) = lift (J z) *ᵥ polyDirac G L u z := by
  rw [polyDirac, polyDirac, polyDolbeault_change hH hJ hu hv hvu hG,
    polyCodifferential_change hH hJ hu hv hvu hR hL, mulVec_add]

end Kahler
end LeanGeometry

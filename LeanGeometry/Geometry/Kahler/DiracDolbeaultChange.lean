module

public import LeanGeometry.Geometry.Kahler.DiracBochnerOperators
public import LeanGeometry.LinearAlgebra.DiracExterior
import LeanGeometry.Geometry.Kahler.FiberVarianceDerivative
import LeanGeometry.LinearAlgebra.DiracExteriorDerivative

/-!
# Change of holomorphic coordinates for the polyvector Dolbeault operator

A holomorphic change of frame commutes with the antiholomorphic differential.
Raising its derivative index changes the conjugate transpose of the Jacobian
into the Jacobian acting on a vector. Exterior multiplication combines this
vector index with the polyvector indices.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter LeanGeometry.Exterior
open scoped ContDiff Matrix.Norms.Elementwise Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

variable {z : Fin n → ℂ} {H : (Fin n → ℂ) → Fin n → ℂ}
    {G K : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
local notation "J" => (fun y ↦ LinearMap.toMatrix' (ContinuousLinearMap.toLinearMap (fderiv ℂ H y)))

private theorem bar_mul_hol {a b : V → ℂ} (ha : DifferentiableAt ℂ a z)
    (hb : DifferentiableAt ℝ b z) (v : V) :
    wirtingerBar (fun y ↦ a y * b y) z v = a z * wirtingerBar b z v := by
  rw [wirtingerBar, wirtingerBar, fderiv_fun_mul (ha.restrictScalars ℝ) hb,
    ha.fderiv_restrictScalars ℝ]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_restrictScalars',
    map_smul, smul_eq_mul]
  ring_nf
  rw [I_sq]
  ring

section Frame

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {A : (Fin n → ℂ) → Matrix κ ι ℂ}
    {u : (Fin n → ℂ) → ι → ℂ} {v : (Fin n → ℂ) → κ → ℂ}

private theorem bar_mulVec_hol (hA : DifferentiableAt ℂ A z) (hu : DifferentiableAt ℝ u z)
    (k : κ) (w : V) :
    wirtingerBar (fun y ↦ (A y *ᵥ u y) k) z w = (A z *ᵥ wirtingerBar u z w) k := by
  have ha (i : ι) : DifferentiableAt ℂ (fun y ↦ A y k i) z :=
    (Matrix.entryLinearMap ℂ ℂ k i).toContinuousLinearMap.differentiableAt.comp z hA
  have hb (i : ι) : DifferentiableAt ℝ (fun y ↦ u y i) z := differentiableAt_pi.mp hu i
  have hs (i : ι) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (fun y ↦ A y k i * u y i) z :=
    ((ha i).restrictScalars ℝ).mul (hb i)
  simp only [mulVec, dotProduct]
  rw [wirtingerBar, fderiv_fun_sum hs]
  simp only [_root_.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change wirtingerBar (fun y ↦ A y k i * u y i) z w = _
  rw [bar_mul_hol (ha i) (hb i)]
  exact congrArg (A z k i * ·)
    (wirtingerBar_comp_clm (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ) hu w)

private theorem raisedBar_apply (hv : DifferentiableAt ℝ v z) (i : Fin n) (k : κ) :
    raisedBar G i v z k = ((G z)⁻¹ *ᵥ barCoeffs (fun y ↦ v y k) z) i := by
  simp only [raisedBar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    barCoeffs]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg ((G z)⁻¹ i j * ·)
    (wirtingerBar_comp_clm (ContinuousLinearMap.proj k : (κ → ℂ) →L[ℂ] ℂ) hv
      (Pi.single j 1)).symm

/-- Naturality of the raised differential for a holomorphic matrix between
arbitrary finite coordinate spaces. Only the value of the metric is used. -/
theorem raisedBar_change_mulVec (hH : DifferentiableAt ℂ H z) (hJ : IsUnit (J z))
    (hA : DifferentiableAt ℂ A z) (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v (H z)) (hvu : ∀ᶠ y in 𝓝 z, v (H y) = A y *ᵥ u y)
    (hG : G z = (J z)ᴴ * K (H z) * J z) (i : Fin n) :
    raisedBar K i v (H z) = ∑ j, J z i j • (A z *ᵥ raisedBar G j u z) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hh : IsUnit (J z)ᴴ.det := by rw [Matrix.det_conjTranspose]; exact hd.star
  have hinv : J z * (G z)⁻¹ * (J z)ᴴ = (K (H z))⁻¹ := by
    rw [hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hd, Matrix.one_mul, Matrix.nonsing_inv_mul_cancel_right _ _ hh]
  funext k
  have he : (fun y ↦ v (H y) k) =ᶠ[𝓝 z] fun y ↦ (A y *ᵥ u y) k :=
    hvu.mono fun _ h ↦ congrFun h k
  have hb : barCoeffs ((fun y ↦ v y k) ∘ H) z =
      fun j ↦ (A z *ᵥ wirtingerBar u z (Pi.single j 1)) k := by
    funext j
    rw [barCoeffs, Function.comp_def, wirtingerBar, he.fderiv_eq]
    exact bar_mulVec_hol hA hu k _
  rw [raisedBar_apply hv, ← hinv, ← mulVec_mulVec, ← mulVec_mulVec,
    ← barCoeffs_comp (differentiableAt_pi.mp hv k) hH, hb]
  simp only [raisedBar, mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct]

end Frame

variable {u v : (Fin n → ℂ) → Finset (Fin n) → ℂ}

/-- All raised indices of a polyvector transform by the holomorphic Jacobian. -/
theorem raisedBar_change (hH : ContDiffAt ℂ 2 H z) (hJ : IsUnit (J z))
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v (H z))
    (hvu : ∀ᶠ y in 𝓝 z, v (H y) = lift (J y) *ᵥ u y)
    (hG : G z = (J z)ᴴ * K (H z) * J z) (i : Fin n) :
    raisedBar K i v (H z) = ∑ j, J z i j • (lift (J z) *ᵥ raisedBar G j u z) := by
  have hj : DifferentiableAt ℂ J z := by
    have hd := (hH.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    exact differentiableAt_pi.mpr fun k ↦ differentiableAt_pi.mpr fun j ↦
      differentiableAt_pi.mp (hd.clm_apply (differentiableAt_const (Pi.single j 1))) k
  have hA := ((contDiff_lift_complex n).differentiable WithTop.top_ne_coe (J z)).comp z hj
  exact raisedBar_change_mulVec (hH.differentiableAt two_ne_zero) hJ hA hu hv hvu hG i

/-- The polyvector Dolbeault derivative is independent of holomorphic coordinates. -/
theorem polyDolbeault_change (hH : ContDiffAt ℂ 2 H z) (hJ : IsUnit (J z))
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v (H z))
    (hvu : ∀ᶠ y in 𝓝 z, v (H y) = lift (J y) *ᵥ u y)
    (hG : G z = (J z)ᴴ * K (H z) * J z) :
    polyDolbeault K v (H z) = lift (J z) *ᵥ polyDolbeault G u z := by
  simp only [polyDolbeault, raisedBar_change hH hJ hu hv hvu hG, mulVec_sum, mulVec_smul,
    mulVec_mulVec, lift_mul_create, sum_mulVec, smul_mulVec]
  rw [Finset.sum_comm]

end LeanGeometry.Kahler

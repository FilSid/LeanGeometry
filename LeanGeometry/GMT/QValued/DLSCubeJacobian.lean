module

public import LeanGeometry.GMT.QValued.DLSCubeFilling
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Surface Jacobian in the cubical boundary energy

The derivative of the inverse chart at distance t on a face has columns
Xⱼ/t for j ≠ i, where Xⱼ is the projected coordinate vector. Its area
Jacobian is the square root of the Gram determinant divided by t^d.
We compute this determinant including multiplicities and rewrite the
energy in Lemma E.2 with the actual face weight.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology

variable {d : ℕ} {R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "M" => ((d+1:ℕ):ℝ)
local notation "H" => dlsCubeGauge
variable {x y : Source (d+1)}
open scoped RealInnerProductSpace
local notation "I" => Fin (d+1)
local notation "e" => fun j : I => EuclideanSpace.single j (1:ℝ)

/-- Gram matrix of the projected coordinate vectors along the face, with
a unit diagonal entry in the missing coordinate. -/
@[expose] def dlsCubeFaceGram (θ : S) (i : I) : Matrix I I ℝ :=
  Matrix.of fun j k => if j = i ∨ k = i then (if j = k then 1 else 0)
    else ⟪dlsSphereVector j θ,dlsSphereVector k θ⟫

private theorem proj_inner (θ : S) (j k : I) :
    ⟪dlsSphereVector j θ,dlsSphereVector k θ⟫ = (if j = k then 1 else 0) - θ.val j * θ.val k := by
  simp only [dlsSphereVector,inner_sub_left,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,
    EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_left]
  by_cases h : j = k
  · subst k; simp
  · simp [h,Ne.symm h]

theorem dlsCubeFaceGram_det (θ : S) (i : I) :
    (dlsCubeFaceGram θ i).det = (θ.val i)^2 := by
  let u (j : I) := if j = i then 0 else θ.val j
  have he : dlsCubeFaceGram θ i =
      1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit (-u) := by
    ext j k
    simp only [dlsCubeFaceGram,Matrix.of_apply,Matrix.add_apply,Matrix.one_apply,
      Matrix.mul_apply,Fintype.sum_unique,Matrix.replicateCol_apply,
      Matrix.replicateRow_apply,Pi.neg_apply,proj_inner]
    by_cases hj : j = i <;> by_cases hk : k = i <;> simp [u,hj,hk,sub_eq_add_neg]
  rw [he,Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hsq : ∑ j, θ.val j ^ 2 = 1 := by
    simpa only [Real.norm_eq_abs,sq_abs,norm_eq_of_mem_sphere,one_pow] using
      (EuclideanSpace.norm_sq_eq θ.val).symm
  have hh : ∑ j, u j ^ 2 = 1 - θ.val i ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsq
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),show u i = 0 by simp [u],
      show (0:ℝ)^2=0 by norm_num,add_zero]
    exact (Finset.sum_congr rfl (fun j hj => show u j ^ 2 = θ.val j ^ 2 by
      simp [u,(Finset.mem_erase.mp hj).1])).trans (eq_sub_of_add_eq hsq)
  simp only [dotProduct,Pi.neg_apply,neg_mul,← sq,Finset.sum_neg_distrib,hh]
  ring

/-- The differential of the inverse angular chart in physical
coordinates. Away from the center the chart equals the unit direction. -/
theorem dls_cube_direction_derivative (x : X) {t : ℝ} (ht : 0 < t) (θ : S) (j : I) :
    fderiv ℝ (fun y => (dlsDirection x y).val) (x+t • θ.val) (e j) =
      t⁻¹ • dlsSphereVector j θ := by
  let z := x+t • θ.val
  have hz : z ≠ x := dist_pos.mp ((dls_dist_polar x ht.le θ).symm ▸ ht)
  have hn : ‖z-x‖ = t := (dist_eq_norm _ _).symm.trans (dls_dist_polar x ht.le θ)
  have hu := (hasFDerivAt_id (𝕜:=ℝ) z).sub_const x
  have hr := hu.norm_sq.sqrt (pow_ne_zero 2 (norm_pos_iff.mpr (sub_ne_zero.mpr hz)).ne')
  simp only [id_eq,Real.sqrt_sq (norm_nonneg _)] at hr
  have hv := ((hasDerivAt_inv (by rw [hn]; exact ht.ne' : ‖z-x‖ ≠ 0)).comp_hasFDerivAt
    z hr).smul hu
  have he : (fun y => (dlsDirection x y).val) =ᶠ[𝓝 z] fun y => ‖y-x‖⁻¹ • (y-x) := by
    filter_upwards [eventually_ne_nhds hz] with y hy
    simp [dlsDirection,hy]
  rw [he.fderiv_eq]
  have hf := hv.fderiv
  simp only [Function.comp_def,id_eq] at hf
  rw [show (fun y : X => ‖y-x‖⁻¹ • (y-x)) = (fun y => ‖y-x‖⁻¹) • (fun y => y-x) from rfl,hf]
  simp only [dlsSphereVector,add_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,ContinuousLinearMap.comp_apply,
    smul_eq_mul,show z-x=t • θ.val by simp [z],
    EuclideanSpace.inner_single_right,smul_sub,smul_smul,two_smul]
  ext k
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  simp [norm_smul,norm_eq_of_mem_sphere,Real.norm_of_nonneg ht.le]
  field_simp
  ring


/-- Area Jacobian of the map from the physical face to the unit sphere.
The d tangent columns each contribute a factor 1/t, with t = R/h. -/
@[expose] def dlsCubeInverseJacobian (R : ℝ) (i : I) (θ : S) : ℝ :=
  Real.sqrt (dlsCubeFaceGram θ i).det / (R/H θ)^d

/-- The matrix used in the Jacobian consists of the inner products of
the actual angular derivatives on the physical face, scaled by t².
The unused coordinate is padded by a unit vector orthogonal to this block. -/
theorem dlsCubeFaceGram_of_derivative (x : X) (hR : 0 < R) (θ : S) (i : I) :
    let t := R / H θ
    let A := fderiv ℝ (fun y => (dlsDirection x y).val) (dlsCubePolar x R θ)
    dlsCubeFaceGram θ i = Matrix.of fun j k =>
      if j = i ∨ k = i then (if j = k then 1 else 0) else ⟪t • A (e j), t • A (e k)⟫ := by
  have ht := div_pos hR (dlsCubeGauge_pos θ)
  simp only [dlsCubeFaceGram,dlsCubePolar,dls_cube_direction_derivative x ht,
    smul_inv_smul₀ ht.ne']

theorem dlsCubeInverseJacobian_eq (R : ℝ) {i : I} {θ : S}
    (hi : θ ∈ dlsCubeSector i) :
    dlsCubeInverseJacobian R i θ = H θ / (R/H θ)^d := by
  rw [dlsCubeInverseJacobian,dlsCubeFaceGram_det,Real.sqrt_sq_eq_abs,hi.1]

/-- Physical derivative squared on the face, integrated using the inverse
surface Jacobian. The factor 1/t² comes from the chart derivative. -/
@[expose] def dlsCubePhysicalDensity (R : ℝ) (b : I → S → ℝ) (θ : S) : ℝ :=
  ∑ i, (dlsCubeSector i).indicator
    (fun z => (∑ j ∈ Finset.univ.erase i, b j z ^ 2)/(R/H z)^2 /
      dlsCubeInverseJacobian R i z) θ

theorem dlsCubePhysicalDensity_eq (hR : 0 < R) (b : I → S → ℝ) (θ : S) :
    dlsCubePhysicalDensity R b θ = R^d / R^2 * dlsCubeAngularDensity b θ := by
  rw [dlsCubePhysicalDensity,dlsCubeAngularDensity,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : θ ∈ dlsCubeSector i
  · rw [indicator_of_mem hi,indicator_of_mem hi,dlsCubeInverseJacobian_eq R hi,div_pow,div_pow]
    have hh := dlsCubeGauge_pos θ
    field_simp
  · rw [indicator_of_notMem hi,indicator_of_notMem hi,zero_mul,mul_zero]

/-- Face-by-face expression of the energy hypothesis of Lemma E.2. -/
theorem hasCubeBoundaryEnergy_iff_physical {n Q : ℕ} {φ : X → Sym (Source n) Q}
    {F : ℝ} (hR : 0 < R) :
    HasCubeBoundaryEnergy x R φ F ↔ MemCubeBoundarySobolev x R φ ∧
      ∃ b, IsLeastSphereSobolevBound 2 (φ ∘ dlsCubePolar x R) b ∧
        F = ∫ θ, dlsCubePhysicalDensity R b θ ∂σ := by
  simp only [dlsCubePhysicalDensity_eq hR,integral_const_mul,HasCubeBoundaryEnergy]

end LeanGeometry.QValued

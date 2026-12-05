module

public import LeanGeometry.Ilmanen1995.RegularClosedInwardTrack
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The two physical columns of a regular inward edge track -/

namespace LeanGeometry.Ilmanen1995

open Function Filter Set Topology
open scoped ComplexConjugate Topology

local notation "I" => unitInterval
local notation "J₀" => Icc (0 : ℝ) 1

/-- A smooth extension agreeing on the closed edge has the actual
horizontal parameter tangent and the actual inward field as its
columns. The horizontal identification uses the one-sided derivative
at endpoints, so no differentiability across successive edges is used. -/
public theorem fderiv_closedEdgeInwardTrack_extension_basis
    {B : Type*} (b : I → B) (γ : ℝ → ℂ) (v : B → ℂ)
    {x s : ℝ} (hx : x ∈ J₀)
    {O : Set ℝ} (hO : IsOpen O) (hxO : x ∈ O)
    (P : ℝ × ℝ → ℂ) (hP : DifferentiableAt ℝ P (x,s))
    (hEq : EqOn P (closedEdgeInwardTrack γ b v) ((O ∩ J₀) ×ˢ (univ : Set ℝ))) :
    fderiv ℝ P (x,s) (1,0) = derivWithin (fun t ↦ closedEdgeInwardTrack γ b v (t,s)) J₀ x ∧
      fderiv ℝ P (x,s) (0,1) = closedEdgeInwardDirection b v x := by
  constructor
  · have hLine : HasDerivAt (fun t : ℝ ↦ (t,s)) (1,0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x s)
    have hComp := hP.hasFDerivAt.comp_hasDerivAt x hLine
    have hNear : (fun t ↦ closedEdgeInwardTrack γ b v (t,s)) =ᶠ[𝓝[J₀] x] P ∘ (fun t ↦ (t,s)) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), self_mem_nhdsWithin] with t htO ht
      exact (hEq ⟨⟨htO,ht⟩,mem_univ _⟩).symm
    exact (hComp.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hNear hx).derivWithin
      (uniqueDiffOn_Icc_zero_one x hx) |>.symm
  · have hLine : HasDerivAt (fun t : ℝ ↦ (x,t)) (0,1) s :=
      (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
    have hComp := hP.hasFDerivAt.comp_hasDerivAt s hLine
    have hTrack : HasDerivAt (fun t ↦ closedEdgeInwardTrack γ b v (x,t))
        (closedEdgeInwardDirection b v x) s := by
      simpa only [closedEdgeInwardTrack,one_smul] using
        (((hasDerivAt_id' s).smul_const (closedEdgeInwardDirection b v x)).const_add (γ x))
    have hFun : P ∘ (fun t : ℝ ↦ (x,t)) = fun t ↦ closedEdgeInwardTrack γ b v (x,t) :=
      funext fun t ↦ hEq ⟨⟨hxO,hx⟩,mem_univ t⟩
    exact hComp.deriv.symm.trans (by rw [hFun,hTrack.deriv])

/-- A nonzero determinant of the two actual columns gives an
invertible real derivative in the common complex coordinates. -/
public theorem bijective_realPlaneMap_of_im_conj_mul_ne_zero (L : (ℝ × ℝ) →L[ℝ] ℂ)
    (hDet : (conj (L (1,0)) * L (0,1)).im ≠ 0) : Bijective L := by
  let a := L (1,0)
  let b := L (0,1)
  have hA : a ≠ 0 := fun h ↦ by simp [a] at h; simp [h] at hDet
  have hL (z : ℝ × ℝ) : L z = z.1 • a + z.2 • b := by
    have hz : z.1 • ((1,0) : ℝ × ℝ) + z.2 • ((0,1) : ℝ × ℝ) = z := by
      ext <;> simp
    conv_lhs => rw [← hz]
    rw [map_add,map_smul,map_smul]
  have hKernel (z : ℝ × ℝ) (hz : L z = 0) : z = 0 := by
    have hCross : (conj a * L z).im = z.2 * (conj a * b).im := by
      rw [hL]
      simp only [Complex.real_smul,mul_add,Complex.add_im]
      rw [mul_left_comm (conj a) (z.1 : ℂ) a,mul_left_comm (conj a) (z.2 : ℂ) b]
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_im,
        Complex.conj_re,zero_mul,add_zero]
      ring
    rw [hz,mul_zero,Complex.zero_im] at hCross
    have hZ₂ : z.2 = 0 := (mul_eq_zero.mp hCross.symm).resolve_right hDet
    have hz₁ : z.1 • a = 0 := by simpa only [hL,hZ₂,zero_smul,add_zero] using hz
    have hZ₁ := (smul_eq_zero.mp hz₁).resolve_right hA
    exact Prod.ext hZ₁ hZ₂
  have hInj : Injective L := by
    intro z w he
    apply sub_eq_zero.mp
    exact hKernel (z-w) (by rw [map_sub,he,sub_self])
  refine ⟨hInj,?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ from by
      rw [Module.finrank_prod,Module.finrank_self,Complex.finrank_real_complex])).mp
  exact hInj

/-- A C¹ extension of a shifted closed regular edge supplies the
bijective derivative needed for the inverse-function chart. -/
public theorem bijective_fderiv_closedEdgeInwardTrack_extension
    {B : Type*} (b : I → B) (γ : ℝ → ℂ) (v : B → ℂ)
    {x s : ℝ} (hx : x ∈ J₀)
    {O : Set ℝ} (hO : IsOpen O) (hxO : x ∈ O)
    (P : ℝ × ℝ → ℂ) (hP : DifferentiableAt ℝ P (x,s))
    (hEq : EqOn P (closedEdgeInwardTrack γ b v) ((O ∩ J₀) ×ˢ (univ : Set ℝ)))
    (hDet : (conj (derivWithin (fun t ↦ closedEdgeInwardTrack γ b v (t,s)) J₀ x) *
      closedEdgeInwardDirection b v x).im ≠ 0) :
    Bijective (fderiv ℝ P (x,s)) := by
  obtain ⟨hHoriz,hVert⟩ := fderiv_closedEdgeInwardTrack_extension_basis b γ v hx hO hxO P hP hEq
  apply bijective_realPlaneMap_of_im_conj_mul_ne_zero
  rwa [hHoriz,hVert]

end LeanGeometry.Ilmanen1995

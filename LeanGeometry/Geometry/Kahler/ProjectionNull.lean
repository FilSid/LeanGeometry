module

public import LeanGeometry.Geometry.Kahler.MixedCofactor
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Determinant

/-! # Null sets pulled back by a short projection

On the full-rank locus, complete the projection by one coordinate.
The local inverse of this completion sends null sets to null sets.
On the remaining locus every cofactor vanishes.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Matrix Filter Set
open scoped Topology

variable {n : ℕ}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin n → ℂ)

private theorem completion_derivative (u : V → W) {z : V} (hu : ContDiffAt ℂ 2 u z)
    (j : Fin (n + 1)) :
    let F : V → V := fun y ↦ Fin.cons (y j) (u y)
    ContDiffAt ℂ 2 F z ∧
      (fderiv ℂ F z).toLinearMap.det =
        cofactorVector (LinearMap.toMatrix' (fderiv ℂ u z).toLinearMap) j := by
  let F : V → V := fun y ↦ Fin.cons (y j) (u y)
  let J : Fin n → V := LinearMap.toMatrix' (fderiv ℂ u z).toLinearMap
  have hf : ContDiffAt ℂ 2 F z := by
    refine contDiffAt_pi.mpr fun i ↦ ?_
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp only [F, Fin.cons_zero]
      exact (contDiff_apply ℂ (fun _ ↦ ℂ) j).contDiffAt
    · simp only [F, Fin.cons_succ]
      exact contDiffAt_pi.mp hu k
  have he : LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap =
      Matrix.of (Fin.cons (Pi.single j 1) J) := by
    refine Matrix.ext fun i k ↦ ?_
    have h (i : Fin (n + 1)) :
        fderiv ℂ (fun y ↦ F y i) z = (ContinuousLinearMap.proj i).comp (fderiv ℂ F z) :=
      fderiv_apply (hf.differentiableAt two_ne_zero) i
    change ((ContinuousLinearMap.proj i).comp (fderiv ℂ F z)) (Pi.single k 1) = _
    rw [← h]
    refine Fin.cases ?_ (fun l ↦ ?_) i
    · simp only [F, Fin.cons_zero, of_apply]
      have hder : fderiv ℂ (fun y : V ↦ y j) z = ContinuousLinearMap.proj j :=
        (ContinuousLinearMap.proj j : V →L[ℂ] ℂ).hasFDerivAt.fderiv
      rw [hder]
      simp only [ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]
    · simp only [F, Fin.cons_succ, of_apply]
      rw [fderiv_apply (hu.differentiableAt two_ne_zero)]
      rfl
  refine ⟨hf, ?_⟩
  rw [← LinearMap.det_toMatrix', he, det_cons_cofactorVector, single_dotProduct, one_mul]

private theorem local_inverse_null {F : V → V} {z : V} (hF : ContDiffAt ℂ 2 F z)
    (hd : (fderiv ℂ F z).toLinearMap.det ≠ 0)
    {S T : Set V} (hST : MapsTo F S T) (hT : volume T = 0) :
    ∃ U ∈ 𝓝[S] z, volume U = 0 := by
  let L := ((fderiv ℂ F z).toLinearMap.equivOfDetNeZero hd).toContinuousLinearEquiv
  have hL : HasFDerivAt F (L : V →L[ℂ] V) z :=
    (hF.differentiableAt two_ne_zero).hasFDerivAt
  let G := hF.localInverse hL two_ne_zero
  have hG : ContDiffAt ℂ 2 G (F z) := hF.to_localInverse hL two_ne_zero
  have hleft : ∀ᶠ y in 𝓝 z, G (F y) = y :=
    (hF.hasStrictFDerivAt hL two_ne_zero).eventually_left_inverse
  have hg : ∀ᶠ y in 𝓝 z, ContDiffAt ℂ 2 G (F y) :=
    hF.continuousAt.tendsto.eventually (hG.eventually (by simp))
  let D : Set V := T ∩ {y | ContDiffAt ℂ 2 G y}
  refine ⟨G '' D, ?_, ?_⟩
  · change ∀ᶠ y in 𝓝[S] z, y ∈ G '' D
    filter_upwards [self_mem_nhdsWithin, hleft.filter_mono nhdsWithin_le_nhds,
      hg.filter_mono nhdsWithin_le_nhds] with y hy h₁ h₂
    exact ⟨F y, ⟨hST hy, h₂⟩, h₁⟩
  · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
      (measure_mono_null inter_subset_left hT)
    intro y hy
    exact (((show ContDiffAt ℂ 2 G y from hy.2).restrict_scalars ℝ).differentiableAt
      two_ne_zero).differentiableWithinAt

/-- Outside a null set the cofactor vector vanishes wherever the
projection lands in a set with null cylinder. No global smoothness or
measurability of the map is required. -/
theorem volume_projection_exceptional (u : V → W) (s : Set W)
    (hs : volume {y : V | y ∘ Fin.succ ∈ s} = 0) :
    volume {z : V | ContDiffAt ℂ 2 u z ∧ u z ∈ s ∧
      cofactorVector (LinearMap.toMatrix' (fderiv ℂ u z).toLinearMap) ≠ 0} = 0 := by
  refine measure_null_of_locally_null _ ?_
  rintro z ⟨hu, -, h⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  obtain ⟨hF, hd⟩ := completion_derivative u hu j
  refine local_inverse_null hF (hd ▸ hj) ?_ hs
  intro y hy
  have he : (Fin.cons (y j) (u y) : V) ∘ Fin.succ = u y := by
    funext i
    simp only [Function.comp_apply, Fin.cons_succ]
  change (Fin.cons (y j) (u y) : V) ∘ Fin.succ ∈ s
  rw [he]
  exact hy.2.1

end LeanGeometry.Kahler

module

public import LeanGeometry.GMT.QValued.DLSComplexDescent

/-! # Converting weak gradients between the complex and real planes

We use the real orthonormal basis 1, i of the complex plane. Both the
weak gradient and its integral squared norm agree with the standard
two real columns used in the existing Sobolev definitions.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric TauCeti TopologicalSpace

local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝔹" => (ball (0:Source 2) 1)

variable {n : ℕ}

/-- The Euclidean coordinates of DLS Remark 3.11. -/
abbrev dlsPlane : ℂ ≃ₗᵢ[ℝ] Source 2 := Complex.orthonormalBasisOneI.repr

private theorem plane_zero : dlsPlane 1 = EuclideanSpace.single 0 1 := by
  simpa only [Complex.coe_orthonormalBasisOneI,Matrix.cons_val_zero] using
    Complex.orthonormalBasisOneI.repr_self 0

private theorem plane_one : dlsPlane Complex.I = EuclideanSpace.single 1 1 := by
  simpa only [Complex.coe_orthonormalBasisOneI,Matrix.cons_val_one,Matrix.cons_val_zero] using
    Complex.orthonormalBasisOneI.repr_self 1

/-- Read the two columns of the complex-domain weak differential. -/
theorem DLSBallGradient.to_vector {f : ℂ → Source n} {A : ℂ → ℂ →L[ℝ] Source n}
    (hf : DLSBallGradient f A) :
    ∃ G, DLSVectorGradient (dlsUnitBall (Source 2)) 2 (f ∘ dlsPlane.symm) G ∧
      (∫ x in 𝔹, ∑ j, ‖G j x‖^2) = ∫ z in 𝔻, dlsPlaneDensity (A z) := by
  have h := hf.isometry dlsPlane.symm
  let G (j : Fin 2) (x : Source 2) :=
    A (dlsPlane.symm x) (dlsPlane.symm (EuclideanSpace.single j 1))
  refine ⟨G,⟨h.1,fun j => ⟨h.2.1 _,h.2.2.hasWeakLineDerivOn _⟩⟩,?_⟩
  rw [← (dls_ball_measurePreserving dlsPlane.symm).integral_comp
    dlsPlane.symm.toHomeomorph.measurableEmbedding (fun z => dlsPlaneDensity (A z))]
  simp only [Fin.sum_univ_two,G,← plane_zero,← plane_one,dlsPlane.symm_apply_apply,
    dlsPlaneDensity]

private def columns (G : Fin 2 → Source 2 → Source n) (x : Source 2) :
    Source 2 →L[ℝ] Source n :=
  (EuclideanSpace.proj 0).smulRight (G 0 x) + (EuclideanSpace.proj 1).smulRight (G 1 x)

private theorem columns_apply (G : Fin 2 → Source 2 → Source n) (x v : Source 2) :
    columns G x v = v 0 • G 0 x + v 1 • G 1 x := rfl

/-- Assemble two real columns and change coordinates to the complex disk. -/
theorem DLSVectorGradient.to_disk {f : Source 2 → Source n} {G : Fin 2 → Source 2 → Source n}
    (hf : DLSVectorGradient (dlsUnitBall (Source 2)) 2 f G) :
    ∃ A, DLSBallGradient (f ∘ dlsPlane) A ∧
      (∫ z in 𝔻, dlsPlaneDensity (A z)) = ∫ x in 𝔹, ∑ j, ‖G j x‖^2 := by
  have h : DLSBallGradient f (columns G) := by
    refine ⟨hf.1,fun v =>
      ((hf.2 0).1.const_smul (v 0)).add ((hf.2 1).1.const_smul (v 1)),?_⟩
    apply hasWeakFDerivOn_iff.mpr
    intro v
    have he : v 0 • EuclideanSpace.single (0 : Fin 2) (1:ℝ) +
        v 1 • EuclideanSpace.single (1 : Fin 2) (1:ℝ) = v := by
      ext j
      fin_cases j <;> simp
    have hh := ((hf.2 0).2.smul_direction (v 0)).add_direction ((hf.2 1).2.smul_direction (v 1))
    rw [he] at hh
    exact hh
  refine ⟨_,h.isometry dlsPlane,?_⟩
  rw [← (dls_ball_measurePreserving dlsPlane).integral_comp
    dlsPlane.toHomeomorph.measurableEmbedding (fun x => ∑ j, ‖G j x‖^2)]
  have he (z : ℂ) (w : ℂ) :
      ((columns G (dlsPlane z)).comp dlsPlane.toContinuousLinearEquiv.toContinuousLinearMap) w =
      columns G (dlsPlane z) (dlsPlane w) := rfl
  simp [dlsPlaneDensity,he,columns_apply,plane_zero,plane_one,Fin.sum_univ_two]

end LeanGeometry.QValued

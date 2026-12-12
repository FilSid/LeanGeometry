module

public import LeanGeometry.GMT.QValued.DLSComplexColumns
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Sobolev orbits of a disk map under rotations

The ordered family of all Q rotations has Dirichlet energy Q times
that of the original map. Every weak column is constructed before
forgetting labels.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric TauCeti TopologicalSpace

local notation "𝔻" => (ball (0:ℂ) 1)
local notation "μ" => (volume.restrict 𝔻)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Q : ℕ}

private theorem piGradient {f : Fin Q → ℂ → E} {A : Fin Q → ℂ → ℂ →L[ℝ] E}
    (hf : ∀ i, DLSBallGradient (f i) (A i)) :
    ∃ D, DLSBallGradient (fun z => WithLp.toLp 2 (fun i => f i z)) D ∧
      ∀ z, dlsPlaneDensity (D z) = ∑ i, dlsPlaneDensity (A i z) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Q => E)).symm.toContinuousLinearMap
  let L (i : Fin Q) := e.comp (ContinuousLinearMap.single ℝ (fun _ : Fin Q => E) i)
  let D (z : ℂ) := e.comp (ContinuousLinearMap.pi fun i => A i z)
  have sum (a : Fin Q → E) : ∑ i, L i (a i) = WithLp.toLp 2 a := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Q => E)).injective
    rw [map_sum]
    change ∑ i, Pi.single i (a i) = a
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  refine ⟨D,⟨MemLp.of_eval_piLp fun i => (hf i).1,
    fun v => MemLp.of_eval_piLp fun i => (hf i).2.1 v,?_⟩,?_⟩
  · apply hasWeakFDerivOn_iff.mpr
    intro v
    have h := HasWeakLineDerivOn.sum (w := fun i z => L i (f i z))
      (w' := fun i z => L i (A i z v)) Finset.univ
      (fun i _ => ((hf i).2.2.hasWeakLineDerivOn v).clm_comp (L i))
    simp_rw [sum] at h
    exact h
  · intro z
    rw [dlsPlaneDensity,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,← Finset.sum_add_distrib]
    rfl

omit [CompleteSpace E] in
private theorem rotated_density (i : Fin Q) (A : ℂ →L[ℝ] E) :
    dlsPlaneDensity (A.comp (dlsRootRotation i).toContinuousLinearEquiv.toContinuousLinearMap) =
      dlsPlaneDensity A := by
  let e := dlsRootRotation i
  have he : e Complex.I = Complex.I * e 1 := by
    change Complex.I * _ = Complex.I * (1 * _)
    rw [one_mul]
  change ‖A (e 1)‖^2 + ‖A (e Complex.I)‖^2 = _
  rw [he,dlsPlaneDensity_mul,e.norm_map,norm_one,one_pow,one_mul]

/-- The ordered pullback over the power map has Q times the energy of
the original weak gradient. -/
theorem DLSBallGradient.root_orbit {ζ : ℂ → E} {A : ℂ → ℂ →L[ℝ] E}
    (hζ : DLSBallGradient ζ A) (Q : ℕ) :
    ∃ D, DLSBallGradient (fun z => WithLp.toLp 2 (fun i : Fin Q => ζ (dlsRootRotation i z))) D ∧
      (∫ z in 𝔻, dlsPlaneDensity (D z)) = Q * ∫ z in 𝔻, dlsPlaneDensity (A z) := by
  obtain ⟨D,hD,he⟩ := piGradient (fun i : Fin Q => hζ.isometry (dlsRootRotation i))
  refine ⟨D,hD,?_⟩
  have hi (i : Fin Q) : Integrable (fun z => dlsPlaneDensity (A (dlsRootRotation i z))) μ :=
    (dls_ball_measurePreserving (dlsRootRotation i)).integrable_comp_of_integrable
      (g := fun z => dlsPlaneDensity (A z)) hζ.integrable_density
  have hp (i : Fin Q) :
      (∫ z in 𝔻, dlsPlaneDensity (A (dlsRootRotation i z))) = ∫ z in 𝔻, dlsPlaneDensity (A z) :=
    (dls_ball_measurePreserving (dlsRootRotation i)).integral_comp
      (dlsRootRotation i).toHomeomorph.measurableEmbedding (fun z => dlsPlaneDensity (A z))
  simp_rw [he,rotated_density]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [hp]

end LeanGeometry.QValued

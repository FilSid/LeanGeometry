module

public import LeanGeometry.Bridges.Kahler.ShrinkerReductionDensity
public import LeanGeometry.Geometry.Kahler.CircleReductionJacobian
public import LeanGeometry.Geometry.Kahler.HolomorphicPullbackMetric

/-! # The soliton density potential after holomorphic straightening

The density in the new coordinates acquires the squared modulus of the
Jacobian determinant. Its negative logarithm gives a pluriharmonic
correction to the potential in Sun–Zhang (3.9).
-/

public section
namespace LeanGeometry.Kahler

open KAWA
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}
  {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The local potential in coordinates mapped to chart `e` by `G`. -/
@[expose] noncomputable def pullbackReductionPotential (w : ↥(closedForms n X)) (f : FunR)
    (e : Chart n X) (G : V → V) : V → ℝ :=
  reductionPotential w f e ∘ G - logJacobianNormSq G

/-- The corrected potential uses exactly the pulled-back metric determinant. -/
theorem IsPositiveForm.pullbackReductionPotential_apply (hw : IsPositiveForm w)
    (f : FunR) (e : Chart n X) (G : V → V) {z : V}
    (hz : G z ∈ e.val.target) (hi : (fderiv ℂ G z).IsInvertible) :
    pullbackReductionPotential w f e G z =
      f (e.val.symm (G z)) - Real.log (holomorphicPullbackMatrix w e G z).det.re := by
  rw [hw.log_det_holomorphicPullbackMatrix e G hz hi, ← sub_sub]
  rfl

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]


/-- Smoothness of the corrected potential at every regular point. -/
theorem IsPositiveForm.pullbackReductionPotential_smooth (hw : IsPositiveForm w)
    (f : FunR) (e : Chart n X) (G : V → V) {z : V} (hz : G z ∈ e.val.target)
    (hG : ContDiffAt ℂ ω G z) (hi : (fderiv ℂ G z).IsInvertible) :
    ContDiffAt ℝ ∞ (pullbackReductionPotential w f e G) z :=
  ((hw.reductionPotential_smooth f e hz).comp z
    ((hG.of_le (m := ∞) (by simp)).restrict_scalars ℝ)).sub (contDiffAt_logJacobianNormSq hG hi)

namespace IsKahlerRicciShrinker

variable [T3Space X]

/-- The soliton equation persists in the new frame as equality of real two-forms. -/
theorem localDDC_pullbackReductionPotential_eq (hs : IsKahlerRicciShrinker w f a)
    (e : Chart n X) (G : V → V) {z : V} (hz : G z ∈ e.val.target)
    (hG : ContDiffAt ℂ ω G z) (hi : (fderiv ℂ G z).IsInvertible) :
    localDDC (pullbackReductionPotential w f e G) z =
      a • (w.val e (G z)).compContinuousLinearMap (fderiv ℝ G z) := by
  rw [pullbackReductionPotential, localDDC_comp_sub_logJacobianNormSq hG hi
    ((hs.positive.reductionPotential_smooth f e hz).of_le (by simp)),
    hs.localDDC_reductionPotential e hz]
  rfl

/-- Evaluation of the corrected Hessian using the complex differential. -/
theorem localDDC_pullbackReductionPotential (hs : IsKahlerRicciShrinker w f a)
    (e : Chart n X) (G : V → V) {z : V} (hz : G z ∈ e.val.target)
    (hG : ContDiffAt ℂ ω G z) (hi : (fderiv ℂ G z).IsInvertible) (u v : V) :
    localDDC (pullbackReductionPotential w f e G) z ![u,v] =
      a * w.val e (G z) ![fderiv ℂ G z u, fderiv ℂ G z v] := by
  rw [hs.localDDC_pullbackReductionPotential_eq e G hz hG hi,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    holomorphicPullbackMatrix_eval_real w e G hz (hG.differentiableAt (by simp)),
    holomorphicPullbackMatrix_eval w e G hz]

end IsKahlerRicciShrinker
end LeanGeometry.Kahler

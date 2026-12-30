module

import LeanGeometry.Bridges.Kahler.ShrinkerPullbackReductionPotential
import LeanGeometry.Geometry.Kahler.CircleReductionPotential
import LeanGeometry.Geometry.Kahler.CircleReductionMetric
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Matrix Complex Filter
open scoped ContDiff Manifold Topology ComplexOrder

section
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)} (hw : IsPositiveForm w) {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
  (e : Chart n X) (G : (Fin n → ℂ) → (Fin n → ℂ)) {z : Fin n → ℂ}
  (hz : G z ∈ e.val.target) (hG : ContDiffAt ℂ ω G z) (hi : (fderiv ℂ G z).IsInvertible)
local notation "V" => (Fin n → ℂ)

example : pullbackReductionPotential w f e G = reductionPotential w f e ∘ G - logJacobianNormSq G :=
  rfl

example : pullbackReductionPotential w f e G z =
    f (e.val.symm (G z)) - Real.log (holomorphicPullbackMatrix w e G z).det.re :=
  hw.pullbackReductionPotential_apply f e G hz hi

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example : ContDiffAt ℝ ∞ (pullbackReductionPotential w f e G) z :=
  hw.pullbackReductionPotential_smooth f e G hz hG hi

variable [T3Space X] {a : ℝ} (hs : IsKahlerRicciShrinker w f a)

example : localDDC (pullbackReductionPotential w f e G) z =
    a • (w.val e (G z)).compContinuousLinearMap (fderiv ℝ G z) :=
  hs.localDDC_pullbackReductionPotential_eq e G hz hG hi

example (u v : V) : localDDC (pullbackReductionPotential w f e G) z ![u,v] =
    a * w.val e (G z) ![fderiv ℂ G z u, fderiv ℂ G z v] :=
  hs.localDDC_pullbackReductionPotential e G hz hG hi u v

end

-- With the two orbit derivative identities and level tangency, the corrected
-- density potential on the section has the reduced Hermitian Hessian.
variable {m : ℕ}
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "η" => (Pi.single 0 1 : W)

example {X : Type*} [TopologicalSpace X] [T3Space X] [ChartedSpace W X]
    [IsManifold 𝓘(ℂ, W) ω X] {w : ↥(closedForms (m + 1) X)}
    {f : C^∞⟮𝓘(ℝ, W), X; ℝ⟯} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (e : Chart (m + 1) X) (G : W → W) {y : V → ℝ} {z : V}
    (hy : ContDiffAt ℝ 2 y z) (hz : G (circleReductionSection y z) ∈ e.val.target)
    (hG : ContDiffAt ℂ ω G (circleReductionSection y z))
    (hi : (fderiv ℂ G (circleReductionSection y z)).IsInvertible)
    (b : ℝ) (hd : ∀ᶠ x in 𝓝 z,
      fderiv ℝ (pullbackReductionPotential w f e G) (circleReductionSection y x) η = 0 ∧
      fderiv ℝ (pullbackReductionPotential w f e G) (circleReductionSection y x) (I • η) = -b)
    (ht : ∀ v, ((w.val e (G (circleReductionSection y z))).compContinuousLinearMap
      (fderiv ℝ G (circleReductionSection y z))) ![η,fderiv ℝ (circleReductionSection y) z v] = 0) :
    let S := circleReductionMatrix (holomorphicPullbackMatrix w e G (circleReductionSection y z))
    S.PosDef ∧ ∀ u v, localDDC (pullbackReductionPotential w f e G ∘ circleReductionSection y +
      b • y) z ![u,v] = a * (2 * (star u ⬝ᵥ (S *ᵥ v)).im) := by
  have hF := hs.positive.pullbackReductionPotential_smooth f e G hz hG hi
  obtain ⟨hp, he, _⟩ := circleReduction_metric _ _
    (hs.positive.holomorphicPullbackMatrix_posDef e G hz hi)
    (holomorphicPullbackMatrix_eval_real w e G hz (hG.differentiableAt (by simp))) _
    (fderiv_circleReductionSection_succ (hy.differentiableAt two_ne_zero)) ht
  refine ⟨hp, fun u v ↦ ?_⟩
  rw [localDDC_circleReductionSection_apply b hy (hF.of_le (by simp)) hd,
    hs.localDDC_pullbackReductionPotential_eq e G hz hG hi,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, he]

assert_no_sorry LeanGeometry.Kahler.pullbackReductionPotential
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.pullbackReductionPotential_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.pullbackReductionPotential_smooth
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.localDDC_pullbackReductionPotential_eq
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.localDDC_pullbackReductionPotential

module

import LeanGeometry.Bridges.Kahler.ShrinkerLevelReductionMetric
import LeanGeometry.Bridges.Kahler.ShrinkerPullbackReductionPotential
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Matrix Complex Filter
open scoped ContDiff Manifold Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
  (u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯) (e : Chart (m + 1) X)
  (G : (Fin (m + 1) → ℂ) → (Fin (m + 1) → ℂ))
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "η" => (Pi.single 0 1 : W)

example (hw : IsPositiveForm w) {p : W} (hz : G p ∈ e.val.target)
    (hv : fderiv ℂ G p η = I • hw.chartGradient u e (G p)) :
    holomorphicPullbackMatrix w e G p 0 0 =
      ((hw.gradientSq u (e.val.symm (G p)) / 2 : ℝ) : ℂ) :=
  hw.holomorphicPullbackMatrix_zero_zero u e G hz hv

variable {y : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ} {s : ℝ}
  (hy : ContDiffAt ℝ 2 y z) (hi : (fderiv ℂ G (circleReductionSection y z)).IsInvertible)
  (hlevel : ∀ᶠ x in 𝓝 z, G (circleReductionSection y x) ∈ e.val.target ∧
    u (e.val.symm (G (circleReductionSection y x))) = s)

section
variable (hw : IsPositiveForm w) (hG : DifferentiableAt ℂ G (circleReductionSection y z))
    (hv : fderiv ℂ G (circleReductionSection y z) (Pi.single 0 1) =
      I • hw.chartGradient u e (G (circleReductionSection y z)))

example (v : V) :
    (w.val e (G (circleReductionSection y z))).compContinuousLinearMap
      (fderiv ℝ G (circleReductionSection y z)) ![η,fderiv ℝ (circleReductionSection y) z v] = 0 :=
  hw.circleReductionSection_tangent u e G hy hG hv hlevel v

example :
    let p := circleReductionSection y z
    let A := holomorphicPullbackMatrix w e G p
    let S := circleReductionMatrix A
    let q := hw.gradientSq u (e.val.symm (G p))
    let D := fderiv ℝ (circleReductionSection y) z
    let Ω := (w.val e (G p)).compContinuousLinearMap (fderiv ℝ G p)
    S.PosDef ∧
    (∀ v r, Ω ![D v,D r] = 2 * (star v ⬝ᵥ (S *ᵥ r)).im) ∧
    (∀ v, v ≠ 0 → 0 < Ω ![D v,D (I • v)]) ∧
    0 < q ∧ A 0 0 = ((q / 2 : ℝ) : ℂ) ∧ A.det.re = q / 2 * S.det.re :=
  hw.circleReductionSection_metric u e G hy hG hi hv hlevel

-- The constant in the logarithmic density identity is log 2.
include hy hG hi hv hlevel in
example (f : C^∞⟮𝓘(ℝ, W), X; ℝ⟯) :
    let p := circleReductionSection y z
    let S := circleReductionMatrix (holomorphicPullbackMatrix w e G p)
    let x := e.val.symm (G p)
    pullbackReductionPotential w f e G p =
      f x - (Real.log (hw.gradientSq u x) + Real.log S.det.re - Real.log 2) := by
  intro p S x
  obtain ⟨hp, _, _, hq, _, hd⟩ := hw.circleReductionSection_metric u e G hy hG hi hv hlevel
  have hS : 0 < S.det.re := (Complex.pos_iff.mp hp.det_pos).1
  rw [hw.pullbackReductionPotential_apply f e G hlevel.self_of_nhds.1 hi, hd,
    Real.log_mul (div_pos hq zero_lt_two).ne' hS.ne', Real.log_div hq.ne' two_ne_zero,
    sub_add_eq_add_sub]
end

-- The soliton density potential restricted to the level now uses only the
-- two orbit derivative identities and the given velocity and level data.
include hy hi hlevel in
example [T3Space X] {f : C^∞⟮𝓘(ℝ, W), X; ℝ⟯} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hG : ContDiffAt ℂ ω G (circleReductionSection y z))
    (hv : fderiv ℂ G (circleReductionSection y z) η =
      I • hs.positive.chartGradient u e (G (circleReductionSection y z)))
    (hd : ∀ᶠ x in 𝓝 z,
      fderiv ℝ (pullbackReductionPotential w f e G) (circleReductionSection y x) η = 0 ∧
      fderiv ℝ (pullbackReductionPotential w f e G) (circleReductionSection y x) (I • η) =
        -(2 * a * s)) :
    let S := circleReductionMatrix (holomorphicPullbackMatrix w e G (circleReductionSection y z))
    S.PosDef ∧ ∀ v r, localDDC (pullbackReductionPotential w f e G ∘ circleReductionSection y +
      (2 * a * s) • y) z ![v,r] = a * (2 * (star v ⬝ᵥ (S *ᵥ r)).im) := by
  have hz := hlevel.self_of_nhds.1
  have hF := hs.positive.pullbackReductionPotential_smooth f e G hz hG hi
  obtain ⟨hp, he, _⟩ := hs.positive.circleReductionSection_metric u e G hy
    (hG.differentiableAt (by simp)) hi hv hlevel
  refine ⟨hp, fun v r ↦ ?_⟩
  rw [localDDC_circleReductionSection_apply _ hy (hF.of_le (by simp)) hd,
    hs.localDDC_pullbackReductionPotential_eq e G hz hG hi,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, he]

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.holomorphicPullbackMatrix_zero_zero
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.circleReductionSection_tangent
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.circleReductionSection_metric

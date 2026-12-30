module

public import LeanGeometry.Geometry.Kahler.CircleReductionMetric
public import LeanGeometry.Geometry.Kahler.CircleReductionPotential
public import LeanGeometry.Geometry.Kahler.HolomorphicPullbackMetric
public import LeanGeometry.Geometry.Kahler.ConeGradient
import LeanGeometry.Bridges.Kahler.ShrinkerMomentHamiltonian
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import Mathlib.Tactic.Ring

/-! # Reduction of the metric on a Hamiltonian level

In straightened coordinates the real first basis vector generates
the circle. The section has constant Hamiltonian, so its differential
is tangent to the level. Sun–Zhang (3.8) then factors the metric
determinant by the gradient length squared, with the constant fixed
by the KAWA convention.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix Complex Filter
open scoped ContDiff Manifold Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "η" => (Pi.single 0 1 : W)
local notation "FunR" => C^∞⟮𝓘(ℝ, W), X; ℝ⟯

/-- The complex orbit coefficient is half the squared length of the
real metric gradient of the Hamiltonian. -/
theorem holomorphicPullbackMatrix_zero_zero (hw : IsPositiveForm w) (u : FunR)
    (e : Chart (m + 1) X) (G : W → W) {p : W} (hz : G p ∈ e.val.target)
    (hv : fderiv ℂ G p η = I • hw.chartGradient u e (G p)) :
    holomorphicPullbackMatrix w e G p 0 0 =
      ((hw.gradientSq u (e.val.symm (G p)) / 2 : ℝ) : ℂ) := by
  let A := holomorphicPullbackMatrix w e G p
  have hA : A.IsHermitian :=
    isHermitian_conjTranspose_mul_mul _ (hw.posDef e hz).isHermitian
  have hr : (A 0 0).im = 0 := Complex.conj_eq_iff_im.mp (hA.apply 0 0)
  have he := holomorphicPullbackMatrix_eval w e G hz η (I • η)
  rw [(hw.eq_rotated_gradient_iff u e hz _).mp hv, map_smul, hv, smul_smul,
    I_mul_I, neg_one_smul, map_neg, neg_neg, ← hw.chartGradient_pairing u e hz,
    ← hw.gradientSq_apply u e hz, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im,
    Pi.star_single, star_one, single_dotProduct, one_mul, mulVec_single_one] at he
  refine Complex.ext ?_ (hr.trans (ofReal_im _).symm)
  rw [ofReal_re, he]
  change (A 0 0).re = 2 * (A 0 0).re / 2
  ring

/-- A section lying in the level has differential in the kernel of
the contraction with the orbit field. -/
theorem circleReductionSection_tangent (hw : IsPositiveForm w) (u : FunR)
    (e : Chart (m + 1) X) (G : W → W) {y : V → ℝ} {z : V} {s : ℝ}
    (hy : ContDiffAt ℝ 2 y z) (hG : DifferentiableAt ℂ G (circleReductionSection y z))
    (hv : fderiv ℂ G (circleReductionSection y z) η =
      I • hw.chartGradient u e (G (circleReductionSection y z)))
    (hlevel : ∀ᶠ x in 𝓝 z, G (circleReductionSection y x) ∈ e.val.target ∧
      u (e.val.symm (G (circleReductionSection y x))) = s) (v : V) :
    (w.val e (G (circleReductionSection y z))).compContinuousLinearMap
      (fderiv ℝ G (circleReductionSection y z)) ![η,fderiv ℝ (circleReductionSection y) z v] = 0 := by
  have hz := hlevel.self_of_nhds.1
  have he : (u ∘ e.val.symm) ∘ (G ∘ circleReductionSection y) =ᶠ[𝓝 z] fun _ ↦ s :=
    hlevel.mono fun _ hx ↦ hx.2
  have hs := (contDiffAt_circleReductionSection hy).differentiableAt two_ne_zero
  have hu := (smooth_in_chart u e hz).differentiableAt (by simp)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hu ((hG.restrictScalars ℝ).comp z hs),
    fderiv_comp z (hG.restrictScalars ℝ) hs, fderiv_const_apply] at hd
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two,
    hG.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars',
    (hw.eq_rotated_gradient_iff u e hz _).mp hv]
  rw [neg_eq_zero]
  rw [hG.fderiv_restrictScalars ℝ] at hd
  exact DFunLike.congr_fun hd v

/-- On the section the reduced form has the positive Schur complement as
its matrix. In the determinant identity the orbit coefficient is exactly
half the squared gradient length. -/
theorem circleReductionSection_metric (hw : IsPositiveForm w) (u : FunR)
    (e : Chart (m + 1) X) (G : W → W) {y : V → ℝ} {z : V} {s : ℝ}
    (hy : ContDiffAt ℝ 2 y z) (hG : DifferentiableAt ℂ G (circleReductionSection y z))
    (hi : (fderiv ℂ G (circleReductionSection y z)).IsInvertible)
    (hv : fderiv ℂ G (circleReductionSection y z) η =
      I • hw.chartGradient u e (G (circleReductionSection y z)))
    (hlevel : ∀ᶠ x in 𝓝 z, G (circleReductionSection y x) ∈ e.val.target ∧
      u (e.val.symm (G (circleReductionSection y x))) = s) :
    let p := circleReductionSection y z
    let A := holomorphicPullbackMatrix w e G p
    let S := circleReductionMatrix A
    let q := hw.gradientSq u (e.val.symm (G p))
    let D := fderiv ℝ (circleReductionSection y) z
    let Ω := (w.val e (G p)).compContinuousLinearMap (fderiv ℝ G p)
    S.PosDef ∧
    (∀ v r, Ω ![D v,D r] = 2 * (star v ⬝ᵥ (S *ᵥ r)).im) ∧
    (∀ v, v ≠ 0 → 0 < Ω ![D v,D (I • v)]) ∧
    0 < q ∧ A 0 0 = ((q / 2 : ℝ) : ℂ) ∧ A.det.re = q / 2 * S.det.re := by
  intro p A S q D Ω
  have hz := hlevel.self_of_nhds.1
  have hA : A.PosDef := hw.holomorphicPullbackMatrix_posDef e G hz hi
  have h0 : A 0 0 = ((q / 2 : ℝ) : ℂ) := hw.holomorphicPullbackMatrix_zero_zero u e G hz hv
  obtain ⟨hp, he, hpos, _, hd⟩ := circleReduction_metric Ω A hA
    (holomorphicPullbackMatrix_eval_real w e G hz hG) D
    (fderiv_circleReductionSection_succ (hy.differentiableAt two_ne_zero))
    (hw.circleReductionSection_tangent u e G hy hG hv hlevel)
  refine ⟨hp, he, hpos, ?_, h0, ?_⟩
  · have h := (Complex.pos_iff.mp (hA.diag_pos (i := 0))).1
    rw [h0, ofReal_re] at h
    exact (div_pos_iff_of_pos_right zero_lt_two).mp h
  · rw [hd, h0, re_ofReal_mul]

end LeanGeometry.Kahler.IsPositiveForm

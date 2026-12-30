module

public import LeanGeometry.Bridges.Kahler.ShrinkerMoment
import LeanGeometry.Geometry.Kahler.GradientCartan
import LeanGeometry.Geometry.Kahler.VolumeVariation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! # Normalized holomorphic Hamiltonians on a Kähler shrinker

Sun–Zhang (3.2) uses the soliton potential f in the drift even when
the Hamiltonian is a different function u. The corrected potential in
a holomorphic chart is f − log det g. Its derivative along J∇u comes
entirely from the volume since J∇u preserves f.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix Filter Set
open scoped Manifold ContDiff Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

namespace IsPositiveForm

/-- The sign convention ιηω = −du is equivalent to η = J∇u. -/
theorem eq_rotated_gradient_iff (hw : IsPositiveForm w) (u : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (η : V) :
    η = I • hw.chartGradient u e z ↔
      ∀ v, w.val e z ![η,v] = -fderiv ℝ (u ∘ e.val.symm) z v := by
  have hp (v : V) : w.val e z ![I • hw.chartGradient u e z,v] =
      -fderiv ℝ (u ∘ e.val.symm) z v := by
    obtain ⟨A, _, ha⟩ := (w.property.2.1 e z hz).2.2
    rw [← hw.chartGradient_pairing u e hz, ha, ha, star_smul, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, star_def, conj_I, neg_smul, neg_im, mul_neg]
  refine ⟨fun h ↦ h.symm ▸ hp, fun h ↦ ?_⟩
  apply (hw.contraction_invertible e hz).injective
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  rw [hv]
  exact (h _).trans (hp _).symm

private theorem moment_deriv (hw : IsPositiveForm w) (he : hw.ricci + ddC n X f = a • w)
    (u : FunR) (e : Chart n X)
    (hA : ∀ z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient u e) z)
    (hi : ∀ z, z ∈ e.val.target →
      fderiv ℝ (f ∘ e.val.symm) z (I • hw.chartGradient u e z) = 0)
    {z : V} (hz : z ∈ e.val.target) :
    HasFDerivAt (hw.momentOperator f a u ∘ e.val.symm) (0 : V →L[ℝ] ℝ) z := by
  let A := hw.chartGradient u e
  let J := fun y ↦ -(LinearMap.toMatrix' (fderiv ℂ A y).toLinearMap).trace
  let L := fun y ↦ Real.log (metricMatrix w e y).det.re
  let F := f ∘ e.val.symm
  let U := u ∘ e.val.symm
  have hL (y) (hy : y ∈ e.val.target) : ContDiffAt ℝ 2 L y :=
    ((Complex.reCLM.contDiff.contDiffAt.comp y (metricMatrix_det_contDiffAt w e hy)).log
      (hw.det_pos e hy).ne').of_le (by simp)
  have hF (y) (hy : y ∈ e.val.target) : ContDiffAt ℝ 2 F y :=
    (smooth_in_chart f e hy).of_le (by simp)
  have hs (y) (hy : y ∈ e.val.target) (v : V) :
      fderiv ℝ (F - L) y v = fderiv ℝ F y v - fderiv ℝ L y v := by
    rw [fderiv_sub ((hF y hy).differentiableAt two_ne_zero)
      ((hL y hy).differentiableAt two_ne_zero)]
    rfl
  have hJ : DifferentiableAt ℂ J z := by
    have hd := ((hA z hz).fderiv_right (m := ω) (by simp)).differentiableAt (by simp)
    change DifferentiableAt ℂ (fun y ↦ -∑ i : Fin n, fderiv ℂ A y (Pi.single i 1) i) z
    exact (DifferentiableAt.fun_sum fun i _ ↦
      differentiableAt_pi.mp (hd.clm_apply (differentiableAt_const (Pi.single i 1))) i).neg
  have hr : ∀ᶠ y in 𝓝 z, fderiv ℝ (F - L) y (I • A y) = 2 * (J y).im := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    rw [hs y hy, hi y hy, hw.rotated_divergence u e hy ((hA y hy).differentiableAt (by simp))]
    simp only [J, A, neg_im, mul_neg, zero_sub]
  have hb (v : V) : localDDC (F - L) z ![A z, I • v] = fderiv ℝ (a • U) z v := by
    have h := congrArg (fun b : ↥(closedForms n X) ↦ b.val e z ![A z,I • v]) he
    change hw.ricci.val e z ![A z,I • v] + (ddC n X f).val e z ![A z,I • v] =
      a * w.val e z ![A z,I • v] at h
    rw [hw.ricci_apply e hz, ddC_apply f e hz, hw.chartGradient_pairing u e hz,
      ContinuousAlternatingMap.neg_apply] at h
    rw [localDDC_sub (hF z hz) (hL z hz), ContinuousAlternatingMap.sub_apply,
      sub_eq_add_neg, add_comm, fderiv_const_smul_field]
    exact h
  have hh := hasFDerivAt_zero_of_rotated_identity (p := F - L) ((hF z hz).sub (hL z hz))
    (((smooth_in_chart u e hz).differentiableAt (by simp)).const_smul a)
    ((hA z hz).differentiableAt (by simp)) hJ hr hb
  have hh' := hh.const_smul (-(1 / 2 : ℝ))
  rw [smul_zero] at hh'
  apply hh'.congr_of_eventuallyEq
  filter_upwards [e.val.open_target.eventually_mem hz] with y hy
  have hd := hw.log_det_variation e hy ((hA y hy).differentiableAt (by simp))
    ((2 : ℝ) • ddC n X u) (hw.gradient_cartan u e hy)
  rw [metricMatrix_smul, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul] at hd
  rw [Function.comp_apply, hw.momentOperator_apply f a u e hy, smul_smul, I_mul_I,
    neg_one_smul, map_neg, Pi.smul_apply, hs y hy]
  simp only [J, F, L, A, neg_re, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  linarith only [hd]

/-- The Hamiltonian expression is locally constant. Only the local
soliton equation, holomorphicity of the gradient and invariance of f
are used, with no connectedness or completeness hypothesis. -/
theorem isLocallyConstant_momentOperator (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w) (u : FunR)
    (hA : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient u e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (f ∘ e.val.symm) z (I • hw.chartGradient u e z) = 0) :
    IsLocallyConstant (hw.momentOperator f a u) := by
  intro s
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let e := achart V x
  have he' : x ∈ e.val.source := mem_chart_source _ _
  have hd := fun z hz ↦ hw.moment_deriv he u e (hA e) (hi e) (z := z) hz
  have ho := e.val.open_target.isOpen_inter_preimage_of_fderiv_eq_zero
    (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hd z hz).fderiv) s
  have hx' : e.val x ∈ e.val.target ∩ (hw.momentOperator f a u ∘ e.val.symm) ⁻¹' s :=
    ⟨e.val.map_source he', by simpa only [mem_preimage, Function.comp_apply, e.val.left_inv he']
      using hx⟩
  filter_upwards [e.val.open_source.eventually_mem he',
    (e.val.continuousAt he').eventually (ho.eventually_mem hx')] with y hy h
  simpa only [mem_preimage, Function.comp_apply, e.val.left_inv hy] using h.2

end IsPositiveForm

/-- Sun–Zhang (3.2) at an arbitrary positive scale, for any given
Hamiltonian u whose rotated gradient is holomorphic and preserves f.
Only one constant is subtracted from u on the whole manifold. -/
theorem IsKahlerRicciShrinker.existsUnique_hamiltonian_normalization
    [T3Space X] [ConnectedSpace X] (hs : IsKahlerRicciShrinker w f a) (u : FunR)
    (hA : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hs.positive.chartGradient u e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (f ∘ e.val.symm) z (I • hs.positive.chartGradient u e z) = 0) :
    ∃! c : ℝ, ∀ x, hs.positive.momentOperator f a (u - ContMDiffMap.const c) x = 0 := by
  obtain ⟨b, hb⟩ := (hs.positive.isLocallyConstant_momentOperator hs.equation u hA hi).exists_eq_const
  refine ⟨b / a, fun x ↦ ?_, ?_⟩
  · rw [hs.positive.momentOperator_sub_const, congrFun hb x, mul_div_cancel₀ _ hs.scale_pos.ne']
    exact sub_self _
  · intro c hc
    obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
    have h := hc x
    rw [hs.positive.momentOperator_sub_const, congrFun hb x] at h
    apply (eq_div_iff hs.scale_pos.ne').mpr
    rw [mul_comm]
    exact (sub_eq_zero.mp h).symm

/-- Source form of (3.2), starting with a holomorphic Hamiltonian
field η and its given Hamiltonian u. The correction uses η itself. -/
theorem IsKahlerRicciShrinker.exists_normalized_hamiltonian
    [T3Space X] [ConnectedSpace X] (hs : IsKahlerRicciShrinker w f a) (u : FunR)
    (η : Chart n X → V → V)
    (hη : ∀ e z, z ∈ e.val.target → ContDiffAt ℂ ω (η e) z)
    (hu : ∀ e z, z ∈ e.val.target → ∀ v, w.val e z ![η e z,v] =
      -fderiv ℝ (u ∘ e.val.symm) z v)
    (hi : ∀ e z, z ∈ e.val.target → fderiv ℝ (f ∘ e.val.symm) z (η e z) = 0) :
    ∃ c : ℝ, let U : FunR := u - ContMDiffMap.const c
      ∀ e : Chart n X, ∀ z ∈ e.val.target, η e z = I • hs.positive.chartGradient U e z ∧
        ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X U) e z).trace.re + a * U (e.val.symm z) +
          fderiv ℝ (f ∘ e.val.symm) z (I • η e z) / 2 = 0 := by
  have he (e z) (hz : z ∈ e.val.target) :=
    (hs.positive.eq_rotated_gradient_iff u e hz (η e z)).mpr (hu e z hz)
  have hA (e : Chart n X) z (hz : z ∈ e.val.target) :
      ContDiffAt ℂ ω (hs.positive.chartGradient u e) z := by
    apply ((hη e z hz).const_smul (-I)).congr_of_eventuallyEq
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    rw [he e y hy, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
  obtain ⟨c, hc, -⟩ := hs.existsUnique_hamiltonian_normalization u hA
    (fun e z hz ↦ by rw [← he e z hz]; exact hi e z hz)
  refine ⟨c, fun e z hz ↦ ?_⟩
  have h : η e z = I • hs.positive.chartGradient (u - ContMDiffMap.const c) e z := by
    rw [hs.positive.chartGradient_sub_const u c e hz, he e z hz]
  refine ⟨h, ?_⟩
  rw [h, ← hs.positive.momentOperator_apply f a _ e hz]
  exact hc _

end LeanGeometry.Kahler

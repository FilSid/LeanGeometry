module

public import LeanGeometry.Geometry.Kahler.RicciShrinker
public import LeanGeometry.Geometry.Kahler.FiberVarianceOperator
public import LeanGeometry.Geometry.Kahler.GradientTrajectory
public import Mathlib.Dynamics.Flow
import LeanGeometry.Bridges.Kahler.EquivariantVolumePrimitive
import LeanGeometry.Bridges.Kahler.FiberVariancePullback
import LeanGeometry.Geometry.Kahler.GradientCartan
import LeanGeometry.Geometry.Kahler.PrimitiveOrder
import LeanGeometry.Geometry.Kahler.ConePositivity
import LeanGeometry.Geometry.Kahler.Pluriharmonic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Curvature and score of a finite rescaled tilt

The weight contains the rescaled initial potential with twice its
cohomology coefficient. The resulting curvature controls the differential
of the finite rescaled potential. Both the weight and the score are
invariant in the rotated-gradient direction.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open Filter Set KAWA Real Matrix
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private theorem rescaled_pair_gradient (hw : IsPositiveForm w) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → ContDiffAt ℂ 2 (q.val ∘ Φ t ∘ e.val.symm) z)
    (a b s : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let Q := hw.chartGradient f e z
    let A := rescaledMetricMatrix w Φ a e z s
    2 * (star Q ⬝ᵥ (A *ᵥ Q)).re = Real.exp (-2 * a * s) * hw.gradientSq f (Φ s (e.val.symm z)) := by
  intro Q A
  have h := (hw.rescaled_potential_derivative f Φ hγ a b s e hz (hreg s e · z hz)).2.2
  have h' := hw.hasDerivAt_gradient_flow Φ (fun x r ↦ (hγ x r trivial).2) f (hw.gradientSq f)
    (fun e' z' hz' ↦ by
      rw [← hw.chartGradient_pairing f e' hz', hw.gradientSq_apply f e' hz']) (e.val.symm z) s
  have he := h.unique (((hasDerivAt_id' s).const_mul (-2 * a)).exp.mul (h'.add_const b))
  change rexp (-2 * a * s) * pullbackPairing w (Φ s) e z Q (Complex.I • Q) -
    2 * a * (rexp (-2 * a * s) * (f (Φ s (e.val.symm z)) + b)) = _ at he
  rw [(rescaledMetricMatrix_eval w Φ a e z s).2 Q (Complex.I • Q),
    mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.I_mul_im] at he
  change 2 * (star Q ⬝ᵥ (A *ᵥ Q)).re - 2 * a *
    (rexp (-2 * a * s) * (f (Φ s (e.val.symm z)) + b)) = _ at he
  linarith only [he]

private theorem rescaled_rotated_derivative_zero (hw : IsPositiveForm w) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → ContDiffAt ℂ 2 (q.val ∘ Φ t ∘ e.val.symm) z)
    (a b t : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let Q := hw.chartGradient f e z
    fderiv ℝ (fun y ↦ f (Φ t (e.val.symm y)) + b) z (Complex.I • Q) = 0 := by
  intro Q
  let A := rescaledMetricMatrix w Φ a e z t
  obtain ⟨ha,he⟩ := rescaledMetricMatrix_eval w Φ a e z t
  have hr : (star Q ⬝ᵥ (A *ᵥ Q)).im = 0 :=
    Complex.conj_eq_iff_im.mp (star_hermitian_pairing ha Q Q)
  have hd := (hw.rescaled_potential_derivative f Φ hγ a b t e hz (hreg t e · z hz)).2.1
    (Complex.I • Q)
  change _ = rexp (-2 * a * t) * pullbackPairing w (Φ t) e z Q (Complex.I • (Complex.I • Q)) at hd
  rw [he Q (Complex.I • (Complex.I • Q)), smul_smul, Complex.I_mul_I, neg_one_smul,
    mulVec_neg, dotProduct_neg, Complex.neg_im, show
      (star Q ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ Q)).im = 0 from hr, neg_zero, mul_zero] at hd
  change fderiv ℝ (rexp (-2 * a * t) • (fun y ↦ f (Φ t (e.val.symm y)) + b)) z
    (Complex.I • Q) = 0 at hd
  rw [fderiv_const_smul_field] at hd
  change rexp (-2 * a * t) * fderiv ℝ (fun y ↦ f (Φ t (e.val.symm y)) + b) z
    (Complex.I • Q) = 0 at hd
  exact (mul_eq_zero.mp hd).resolve_left (Real.exp_pos _).ne'

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem real11_matrix_nonneg {θ : ↥(closedForms n X)} (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (h : ∀ y, 0 ≤ θ.val e z ![y,Complex.I • y]) :
    (metricMatrix θ e z).PosSemidef := by
  have hA := metricMatrix_isHermitian θ e hz
  refine PosSemidef.of_dotProduct_mulVec_nonneg hA fun y ↦ ?_
  have hy := h y
  rw [metricMatrix_eval θ e hz, mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.I_mul_im] at hy
  exact Complex.nonneg_iff.mpr ⟨(mul_nonneg_iff_of_pos_left zero_lt_two).mp hy,
    (Complex.conj_eq_iff_im.mp (star_hermitian_pairing hA y y)).symm⟩

variable [T3Space X]

/-- The finite tilt has nonnegative curvature, a curvature cost bounded by
`Fₛ / v`, and a weight and score constant in the Hamiltonian direction. -/
theorem rescaled_tilt_curvature (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ y,
      0 ≤ hs.positive.ricci.val e z ![y,Complex.I • y])
    (b : ℝ) (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (s : ℝ) {v : ℝ} (hv : 0 < v) (hvs : 2 * v * Real.exp (-2 * a * s) ≤ 1)
    (U Fₛ : FunR) (S : FunC)
    (hU₀ : ∀ x, U x = 2 * Real.exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b))
    (hFₛ : ∀ x, Fₛ x = Real.exp (-2 * a * s) * (f (Φ s x) + b))
    (hS : ∀ x, S x = (Fₛ x : ℂ)) :
    let ε := Real.exp (-2 * a * s)
    let M : FunR := (2 * ε) • (f + ContMDiffMap.const b) + a • U
    let Ω := scaleVolume hs.positive.volume ((-v) • M)
    ∀ (e : Chart n X) z, z ∈ e.val.target →
      let R := metricMatrix (ricciVolume Ω) e z
      let Q := hs.positive.chartGradient f e z
      R.PosSemidef ∧
      (∀ y, ‖star (barCoeffs (S ∘ e.val.symm) z) ⬝ᵥ y‖ ^ 2 ≤
        (Fₛ (e.val.symm z) / v) * (star y ⬝ᵥ (R *ᵥ y)).re) ∧
      fderiv ℝ (volumeLogRatio Ω hs.positive.volume ∘ e.val.symm) z (Complex.I • Q) = 0 ∧
      fderiv ℝ (S ∘ e.val.symm) z (Complex.I • Q) = 0 := by
  intro ε M Ω e z hz R Q
  let hw := hs.positive
  obtain ⟨U',Fₛ',hU',hFₛ',h⟩ := hw.exists_equivariant_primitive f Φ hγ hreg a b s
  have hUe : U' = U := ContMDiffMap.ext fun x ↦ (hU' x).trans (hU₀ x).symm
  have hFe : Fₛ' = Fₛ := ContMDiffMap.ext fun x ↦ (hFₛ' x).trans (hFₛ x).symm
  rw [hUe,hFe] at h
  let A := rescaledMetricMatrix w Φ a e z s
  let wₛ : ↥(closedForms n X) := ε • w + ddC n X U
  have hA : metricMatrix wₛ e z = A :=
    metricMatrix_eq_of_eval wₛ e fun y y' ↦ ((h e z hz).1 y y').trans
      ((rescaledMetricMatrix_eval w Φ a e z s).2 y y')
  have hreg' (t : ℝ) (e' q : Chart n X) (z' : V) (hz' : z' ∈ e'.val.target)
      (hq : Φ t (e'.val.symm z') ∈ q.val.source) := (hreg t e' q z' hz' hq).1
  have hAp : A.PosSemidef := (hw.posDef_rescaledMetricMatrix Φ
    (fun t e' q z' hz' hq ↦ (hreg' t e' q z' hz' hq).differentiableAt two_ne_zero) a e hz s).posSemidef
  have hconst : ddC n X (ContMDiffMap.const b : FunR) = 0 :=
    ddC_zero_of_locally_constant _ (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  have hddc : ddC n X (f + ContMDiffMap.const b) = ddC n X f := by
    rw [map_add, hconst, add_zero]
  have hRic : ricciVolume Ω =
      (1 - 2 * v * ε) • hw.ricci + (v * a) • wₛ + (v * a * ε) • w := by
    dsimp only [Ω,M]
    rw [ricciVolume_scale, map_smul, map_add, map_smul, map_smul, hddc]
    have hEq : ddC n X f = a • w - hw.ricci := by
      have he : hw.ricci + ddC n X f = a • w := hs.equation
      rw [← he]
      abel
    rw [hEq]
    unfold wₛ
    change hw.ricci - (-v) • ((2 * ε) • (a • w - hw.ricci) + a • ddC n X U) = _
    module
  have hRic' : R = (1 - 2 * v * ε) • metricMatrix hw.ricci e z + (v * a) • A +
      (v * a * ε) • metricMatrix w e z := by
    dsimp only [R]
    rw [hRic, metricMatrix_add, metricMatrix_add, metricMatrix_smul, metricMatrix_smul,
      metricMatrix_smul, hA]
  have hR₀ : ((1 - 2 * v * ε) • metricMatrix hw.ricci e z +
      (v * a * ε) • metricMatrix w e z).PosSemidef :=
    ((real11_matrix_nonneg e hz (hR e z hz)).smul (sub_nonneg.mpr hvs)).add
      ((hw.posDef e hz).posSemidef.smul (mul_nonneg (mul_nonneg hv.le hs.scale_pos.le)
        (Real.exp_pos _).le))
  have hdiff : (R - (v * a) • A).PosSemidef := by
    rw [hRic', add_right_comm, add_sub_cancel_right]
    exact hR₀
  have hRpos : R.PosSemidef := by
    have hp := hdiff.add (hAp.smul (mul_nonneg hv.le hs.scale_pos.le))
    rwa [sub_add_cancel] at hp
  have hdd : fderiv ℝ (S ∘ e.val.symm) z = Complex.ofRealCLM.comp (fderiv ℝ (Fₛ ∘ e.val.symm) z) := by
    have he : S ∘ e.val.symm = Complex.ofRealCLM ∘ Fₛ ∘ e.val.symm :=
      funext fun y ↦ hS (e.val.symm y)
    rw [he, fderiv_comp z Complex.ofRealCLM.differentiableAt
      ((smooth_in_chart Fₛ e hz).differentiableAt (by simp)), Complex.ofRealCLM.fderiv]
  have hBcoef : barCoeffs (S ∘ e.val.symm) z = A *ᵥ Q := by
    apply barCoeffs_eq_of_real_pairing
    intro y
    rw [hdd, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, (h e z hz).2.1,
      metricMatrix_eval wₛ e hz, hA, mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.I_mul_im,
      star_mulVec, hAp.isHermitian.eq, ← dotProduct_mulVec]
  have hQ : (star Q ⬝ᵥ (A *ᵥ Q)).re ≤ a * Fₛ (e.val.symm z) := by
    have hEq := rescaled_pair_gradient hw Φ hγ hreg' a b s e hz
    have hh := mul_le_mul_of_nonneg_left (hen (Φ s (e.val.symm z))) (Real.exp_pos (-2 * a * s)).le
    rw [hFₛ]
    dsimp only at hEq
    change 2 * (star Q ⬝ᵥ (A *ᵥ Q)).re = ε * hw.gradientSq f (Φ s (e.val.symm z)) at hEq
    nlinarith only [hEq, hh]
  have hF₀ (x : X) : 0 ≤ f x + b :=
    (mul_nonneg_iff_of_pos_left (mul_pos zero_lt_two hs.scale_pos)).mp
      ((hw.gradientSq_nonneg f x).trans (hen x))
  refine ⟨hRpos, ?_, ?_, ?_⟩
  · intro y
    have hAq := (Complex.nonneg_iff.mp (hAp.dotProduct_mulVec_nonneg y)).1
    have hRy : (v * a) * (star y ⬝ᵥ (A *ᵥ y)).re ≤ (star y ⬝ᵥ (R *ᵥ y)).re := by
      have hh := (Complex.nonneg_iff.mp (hdiff.dotProduct_mulVec_nonneg y)).1
      rwa [sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, dotProduct_smul,
        Complex.smul_re, smul_eq_mul, sub_nonneg] at hh
    rw [hBcoef, star_mulVec, hAp.isHermitian.eq, ← dotProduct_mulVec]
    refine (norm_curvature_pair_sq_le hAp Q y).trans ?_
    calc
      _ ≤ (a * Fₛ (e.val.symm z)) * (star y ⬝ᵥ (A *ᵥ y)).re := mul_le_mul_of_nonneg_right hQ hAq
      _ = Fₛ (e.val.symm z) / v * ((v * a) * (star y ⬝ᵥ (A *ᵥ y)).re) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hRy (div_nonneg (by
        rw [hFₛ]; exact mul_nonneg (Real.exp_pos _).le (hF₀ _)) hv.le)
  · dsimp only [Ω]
    rw [volumeLogRatio_scale]
    have hf₀ := ((smooth_in_chart (f + ContMDiffMap.const b) e hz).differentiableAt (by simp)).hasFDerivAt
    have hU := ((smooth_in_chart U e hz).differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ ((-v) • ((2 * ε) • ((f + ContMDiffMap.const b : FunR) ∘ e.val.symm) +
      a • (U ∘ e.val.symm))) z (Complex.I • Q) = 0
    rw [(((hf₀.const_smul (2 * ε)).add (hU.const_smul a)).const_smul (-v)).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have hff : fderiv ℝ ((f + ContMDiffMap.const b : FunR) ∘ e.val.symm) z =
        fderiv ℝ (f ∘ e.val.symm) z := by
      change fderiv ℝ (fun y ↦ (f ∘ e.val.symm) y + b) z = _
      exact fderiv_add_const b
    rw [hff, hw.chartGradient_rotated_zero f e hz, (h e z hz).2.2.1]
    have hzero : (fun t : ℝ ↦ fderiv ℝ (fun y ↦ f (Φ t (e.val.symm y)) + b) z
        (Complex.I • Q)) = (fun _ ↦ 0) :=
      funext fun t ↦ rescaled_rotated_derivative_zero hw Φ hγ hreg' a b t e hz
    rw [hzero, intervalIntegral.integral_zero, mul_zero, mul_zero, add_zero, mul_zero]
  · rw [hdd, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      show Fₛ ∘ e.val.symm = ε • (fun y ↦ f (Φ s (e.val.symm y)) + b) from funext fun y ↦ hFₛ _]
    rw [fderiv_const_smul_field]
    change ((ε * fderiv ℝ (fun y ↦ f (Φ s (e.val.symm y)) + b) z (Complex.I • Q) : ℝ) : ℂ) = 0
    rw [rescaled_rotated_derivative_zero hw Φ hγ hreg' a b s e hz, mul_zero, Complex.ofReal_zero]

end LeanGeometry.Kahler.IsKahlerRicciShrinker

module

public import LeanGeometry.Geometry.Kahler.VolumeRicci
public import LeanGeometry.Geometry.Kahler.FiberDensity
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-! # The curvature of a logarithmic density along a complexified orbit

For Xu–Zhang Lemma 3.3 use a holomorphic parametrization of the orbit near
each time. The logarithm of the squared Jacobian is pluriharmonic. Invariance
in the imaginary direction then leaves just the real time second derivative
in the Levi form. This also covers stationary orbits.
-/

public section

namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Topology ContDiff Manifold

local notation "V(" n ")" => (Fin n → ℂ)

variable {n k : ℕ} {a c s : ℝ} {h : ℝ → ℝ} {u : V(k)}

private theorem hasDerivAt_of_translate {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt (fun r ↦ f (s + r)) d 0) : HasDerivAt f d s := by
  rw [← sub_self s] at hf
  simpa only [add_sub_cancel] using hf.comp_sub_const s s

/-- In a flow parameter the imaginary line is constant. The real line
may have the affine correction from the exponential normalization. -/
theorem hasDerivAt_deriv_of_imaginary_invariant {L : V(k) → ℝ}
    (hL : ContDiffAt ℝ 2 L 0)
    (hr : ∀ᶠ r : ℝ in 𝓝 0, h (s + r) = L (r • u) - a * r + c)
    (hi : ∀ᶠ r : ℝ in 𝓝 0, L (r • (Complex.I • u)) = L 0) :
    DifferentiableAt ℝ h s ∧
      HasDerivAt (deriv h) (2 * localDDC L 0 ![u, Complex.I • u]) s := by
  obtain ⟨D, hd, hd'⟩ := chartHessian_directional (f := L) (x := 0) hL u
  have he : (fun r ↦ h (s + r)) =ᶠ[𝓝 (0 : ℝ)]
      fun r ↦ ((L (0 + r • u) + L (0 + r • (Complex.I • u))) - L 0) - a * r + c := by
    filter_upwards [hr, hi] with r hr' hi'
    rw [hr', zero_add, zero_add, hi', add_sub_cancel_right]
  have ht : ∀ᶠ r : ℝ in 𝓝 0, HasDerivAt (fun t ↦ h (s + t)) (D r - a) r := by
    filter_upwards [hd, eventually_eventually_nhds.mpr he] with r hr' he'
    have ha : HasDerivAt (fun t ↦ a * t) a r := by
      simpa only [mul_one] using (hasDerivAt_id' r).const_mul a
    exact (((hr'.sub_const (L 0)).sub ha).add_const c).congr_of_eventuallyEq he'
  refine ⟨(hasDerivAt_of_translate ht.self_of_nhds).differentiableAt, ?_⟩
  apply hasDerivAt_of_translate
  unfold localDDC
  rw [extDeriv_dC_apply_I hL, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]
  apply (hd'.sub_const a).congr_of_eventuallyEq
  filter_upwards [ht] with r hr'
  rw [← deriv_comp_const_add h, hr'.deriv]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

/-- Density at a fixed initial point, in local complex flow parameters.
Here `F` gives the point in the target chart and `J` the holomorphic
Jacobian factor on the canonical line. -/
@[expose] noncomputable def orbitDensity (μ : PositiveVolume n X) (e : Chart n X)
    (F : V(k) → V(n)) (J : V(k) → ℂ) (z : V(k)) : ℝ :=
  Complex.normSq (J z) * μ.density e (F z)

variable [IsManifold 𝓘(ℂ, V(n)) ω X]

/-- Xu–Zhang Lemma 3.3 in a local holomorphic parametrization of the flow.
`hr` gives the normalized density on the real orbit and `hi` expresses
invariance on the imaginary orbit. The chart and parameterization only
need to exist locally at time `s`. -/
theorem hasDerivAt_deriv_log_orbitDensity (μ : PositiveVolume n X) (e : Chart n X)
    {F : V(k) → V(n)} {J : V(k) → ℂ} {b : ℝ}
    (hF : ContDiffAt ℂ 2 F 0) (hz : F 0 ∈ e.val.target)
    (hJ : ContDiffAt ℂ ω J 0) (hj : J 0 ≠ 0) (hb : 0 < b)
    (hr : ∀ᶠ r : ℝ in 𝓝 0, h (s + r) =
      Real.log (Real.exp (-a * (s + r)) * orbitDensity μ e F J (r • u) / b))
    (hi : ∀ᶠ r : ℝ in 𝓝 0,
      orbitDensity μ e F J (r • (Complex.I • u)) = orbitDensity μ e F J 0) :
    let W := fderiv ℂ F 0 u
    DifferentiableAt ℝ h s ∧
      HasDerivAt (deriv h) (-2 * (ricciVolume μ).val e (F 0) ![W, Complex.I • W]) s := by
  intro W
  let L := Real.log ∘ orbitDensity μ e F J
  have hnear : ∀ᶠ z in 𝓝 0, F z ∈ e.val.target ∧ J z ≠ 0 :=
    (hF.continuousAt.eventually (e.val.open_target.eventually_mem hz)).and
      (hJ.continuousAt.eventually_ne hj)
  have he : L =ᶠ[𝓝 0] (fun z ↦ Real.log (Complex.normSq (J z))) +
      ((Real.log ∘ μ.density e) ∘ F) := by
    filter_upwards [hnear] with z hz'
    exact Real.log_mul (Complex.normSq_pos.mpr hz'.2).ne' (μ.positive e _ hz'.1).ne'
  have hm := (volume_log_smooth μ e hz).of_le (m := 2) (by simp)
  have h₁ := (contDiffAt_log_normSq hJ hj).of_le (m := 2) (by simp)
  have h₂ := hm.comp 0 (hF.restrict_scalars ℝ)
  have hL : ContDiffAt ℝ 2 L 0 := (h₁.add h₂).congr_of_eventuallyEq he
  have hreal : ∀ᶠ r : ℝ in 𝓝 0, h (s + r) = L (r • u) - a * r + (-a * s - Real.log b) := by
    have ht : Tendsto (fun r : ℝ ↦ r • u) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℝ ↦ r • u) 0 := by fun_prop
      simpa only [zero_smul] using hc.tendsto
    filter_upwards [hr, ht.eventually hnear] with r hr' hz'
    have hp : 0 < orbitDensity μ e F J (r • u) :=
      mul_pos (Complex.normSq_pos.mpr hz'.2) (μ.positive e _ hz'.1)
    rw [hr', Real.log_div (mul_pos (Real.exp_pos _) hp).ne' hb.ne',
      Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]
    simp only [L, Function.comp_apply]
    ring
  have hi' := hi.mono fun r h' ↦ congrArg Real.log h'
  have hd := hasDerivAt_deriv_of_imaginary_invariant hL hreal hi'
  rw [localDDC_congr he] at hd
  unfold localDDC at hd
  rw [extDeriv_dC_add h₁ h₂, extDeriv_dC_log_normSq_zero hJ hj, zero_add,
    extDeriv_dC_comp_complex hm hF, map_smul] at hd
  rw [ricciVolume_apply μ e hz, ContinuousAlternatingMap.neg_apply, neg_mul_neg]
  exact hd

/-- Nonnegative Ricci curvature of the volume gives concavity, with
nonnegative first derivative under a lower bound. The chart may change
at every time. No regularity in the choice of charts is assumed. -/
theorem concaveOn_log_orbitDensity (μ : PositiveVolume n X)
    (hμ : ∀ e z, z ∈ e.val.target →
      ∀ v, 0 ≤ (ricciVolume μ).val e z ![v, Complex.I • v])
    {e : ℝ → Chart n X} {F : ℝ → V(k) → V(n)} {J : ℝ → V(k) → ℂ} {b : ℝ}
    (hF : ∀ s ≥ 0, ContDiffAt ℂ 2 (F s) 0) (hz : ∀ s ≥ 0, F s 0 ∈ (e s).val.target)
    (hJ : ∀ s ≥ 0, ContDiffAt ℂ ω (J s) 0) (hj : ∀ s ≥ 0, J s 0 ≠ 0) (hb : 0 < b)
    (hr : ∀ s ≥ 0, ∀ᶠ r : ℝ in 𝓝 0, h (s + r) =
      Real.log (Real.exp (-a * (s + r)) * orbitDensity μ (e s) (F s) (J s) (r • u) / b))
    (hi : ∀ s ≥ 0, ∀ᶠ r : ℝ in 𝓝 0,
      orbitDensity μ (e s) (F s) (J s) (r • (Complex.I • u)) =
        orbitDensity μ (e s) (F s) (J s) 0) :
    ConcaveOn ℝ (Set.Ici 0) h ∧ ((∃ d, ∀ t ≥ 0, d ≤ h t) → ∀ t ≥ 0, 0 ≤ deriv h t) := by
  let W := fun t ↦ fderiv ℂ (F t) 0 u
  let q := fun t ↦ (ricciVolume μ).val (e t) (F t 0) ![W t, Complex.I • W t]
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 ≤ q t := hμ _ _ (hz t ht) _
  have hd (t : ℝ) (ht : 0 ≤ t) :
      DifferentiableAt ℝ h t ∧ HasDerivAt (deriv h) (-2 * q t) t :=
    hasDerivAt_deriv_log_orbitDensity μ (e t) (hF t ht) (hz t ht)
      (hJ t ht) (hj t ht) hb (hr t ht) (hi t ht)
  constructor
  · refine concaveOn_of_deriv2_nonpos' (convex_Ici _)
      (fun t ht ↦ (hd t ht).1.differentiableWithinAt)
      (fun t ht ↦ (hd t ht).2.differentiableAt.differentiableWithinAt) ?_
    intro t ht
    change deriv (deriv h) t ≤ 0
    rw [(hd t ht).2.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hp t ht)
  · rintro ⟨d, hd'⟩ t ht
    exact deriv_nonneg_of_curvature (fun s hs ↦ (hd s hs).1.hasDerivAt)
      (fun s hs ↦ (hd s hs.le).2) (fun s hs ↦ hp s hs.le) hd' ht

end LeanGeometry.Kahler

module

public import LeanGeometry.Geometry.Kahler.FlowPairing
public import Mathlib.Analysis.SpecialFunctions.Exp
import LeanGeometry.Geometry.Kahler.ConePositivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Ring

/-! # The rescaled metric on the gradient of the shrinker potential

Use the flow law to transport the original gradient by the spatial
differential. The gradient line coefficient has limit twice the scale
times the limiting potential, by the mean value theorem in time.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open Filter Set KAWA Real
open scoped Topology Manifold ContDiff

private theorem derivative_limit_eq_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t)
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) : b = 0 := by
  have h (t : ℝ) : ∃ c, t ≤ c ∧ g c = f (t + 1) - f t := by
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g (lt_add_one t)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
    exact ⟨c,hc.1.le,by simpa only [add_sub_cancel_left,div_one] using he⟩
  choose c hc he using h
  have hlim := hg.comp (tendsto_atTop_mono hc tendsto_id)
  have h' := (hf.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hf
  rw [sub_self] at h'
  exact tendsto_nhds_unique (hlim.congr he) h'

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem gradient_transport (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (t : ℝ) (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hq : Φ t (e.val.symm z) ∈ q.val.source)
    (hd : DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z) :
    fderiv ℂ (q.val ∘ Φ t ∘ e.val.symm) z (hw.chartGradient f e z) =
      hw.chartGradient f q (q.val (Φ t (e.val.symm z))) := by
  let x := e.val.symm z
  let γ := fun r ↦ e.val (Φ r x)
  let F := q.val ∘ Φ t ∘ e.val.symm
  have he : Φ 0 x ∈ e.val.source := by
    rw [Φ.map_zero_apply]
    exact e.val.map_target hz
  have he' : γ 0 = z := by simp only [γ,x,Φ.map_zero_apply,e.val.right_inv hz]
  have h0 : HasDerivAt γ (hw.chartGradient f e z) 0 := by
    simpa only [γ,Function.comp_def,Φ.map_zero_apply,x,e.val.right_inv hz] using (hγ x 0 trivial).2 e he
  have ht : Φ 0 (Φ t x) ∈ q.val.source := by rwa [Φ.map_zero_apply]
  have h1 := (hγ (Φ t x) 0 trivial).2 q ht
  simp only [Φ.map_zero_apply] at h1
  have hd' : DifferentiableAt ℂ F (γ 0) := he'.symm ▸ hd
  have h := (hd'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 h0
  change HasDerivAt (F ∘ γ) (fderiv ℂ F (γ 0) (hw.chartGradient f e z)) 0 at h
  rw [he'] at h
  refine h.unique (h1.congr_of_eventuallyEq ?_)
  filter_upwards [(hγ x 0 trivial).1.eventually (e.val.open_source.eventually_mem he)]
    with r hr
  change q.val (Φ t (e.val.symm (e.val (Φ r x)))) = q.val (Φ r (Φ t x))
  rw [e.val.left_inv hr, ← Φ.map_add, add_comm t r, Φ.map_add]

/-- The rescaled potential has differential given by the rescaled
metric paired with the original gradient. Differentiation in time
recovers the same pairing on the gradient line, minus the scaling term. -/
theorem rescaled_potential_derivative (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (a b t : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hreg : ∀ q : Chart n X, Φ t (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ 2 (q.val ∘ Φ t ∘ e.val.symm) z) :
    let F (s : ℝ) (y : V) := exp (-2 * a * s) * (f (Φ s (e.val.symm y)) + b)
    let Q := hw.chartGradient f e z
    let H := fun v ↦ exp (-2 * a * t) * pullbackPairing w (Φ t) e z Q (Complex.I • v)
    ContDiffAt ℝ 2 (F t) z ∧ (∀ v, fderiv ℝ (F t) z v = H v) ∧
      HasDerivAt (fun s ↦ F s z) (H Q - 2 * a * F t z) t := by
  intro F Q H
  let q := achart V (Φ t (e.val.symm z))
  let P := q.val ∘ Φ t ∘ e.val.symm
  let c := exp (-2 * a * t)
  have hq : Φ t (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  have ht : P z ∈ q.val.target := q.val.map_source hq
  have hd : DifferentiableAt ℂ P z := (hreg q hq).differentiableAt two_ne_zero
  have hc : Continuous (Φ t) := Φ.continuous continuous_const continuous_id
  have he : F t =ᶠ[𝓝 z] (fun y ↦ c * ((f ∘ q.val.symm) (P y) + b)) := by
    filter_upwards [(hc.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
      (q.val.open_source.eventually_mem hq)] with y hy
    exact congrArg (fun x ↦ c * (f x + b)) (q.val.left_inv hy).symm
  have hf : ContDiffAt ℝ 2 (f ∘ q.val.symm) (P z) :=
    (smooth_in_chart f q ht).of_le (by simp)
  have hQ : fderiv ℂ P z Q = hw.chartGradient f q (P z) :=
    hw.gradient_transport f Φ hγ t e q hz hq hd
  have hH (v : V) : H v =
      c * w.val q (P z) ![hw.chartGradient f q (P z), Complex.I • fderiv ℂ P z v] := by
    unfold H pullbackPairing
    change c * w.val q (P z) ![fderiv ℂ P z Q,fderiv ℂ P z (Complex.I • v)] = _
    rw [hQ,map_smul]
  refine ⟨?_,?_,?_⟩
  · have hP : ContDiffAt ℝ 2 P z := (hreg q hq).restrict_scalars ℝ
    exact (contDiffAt_const.mul ((hf.comp z hP).add contDiffAt_const)).congr_of_eventuallyEq he
  · intro v
    have h := (hf.differentiableAt two_ne_zero).hasFDerivAt.comp z
      (hd.hasFDerivAt.restrictScalars ℝ)
    rw [(((h.add_const b).const_mul c).congr_of_eventuallyEq he).fderiv, hH,
      hw.chartGradient_pairing f q ht]
    rfl
  have ht' := hw.hasDerivAt_gradient_flow Φ (fun x r ↦ (hγ x r trivial).2)
    f (hw.gradientSq f) (by
      intro p y hy
      rw [← hw.chartGradient_pairing f p hy, hw.gradientSq_apply f p hy]) (e.val.symm z) t
  rw [hH, hQ, ← hw.gradientSq_apply f q ht,
    show q.val.symm (P z) = _ from q.val.left_inv hq]
  convert ((hasDerivAt_id' t).const_mul (-2 * a)).exp.mul (ht'.add_const b) using 1
  dsimp only [F,c, Function.comp_apply]
  ring

/-- The nonnegative decreasing gradient line pairing has a prescribed
limit whenever the rescaled potential converges at the same point. -/
theorem tendsto_rescaled_gradient_pairing (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {a b c : ℝ} (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hreg : ∀ t : ℝ, ∀ q : Chart n X, Φ t (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ 2 (q.val ∘ Φ t ∘ e.val.symm) z)
    (hlim : Tendsto (fun t ↦ exp (-2 * a * t) * (f (Φ t (e.val.symm z)) + b)) atTop (𝓝 c)) :
    let Q := hw.chartGradient f e z
    let H (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z Q (Complex.I • Q)
    Antitone H → (∀ t, 0 ≤ H t) → Tendsto H atTop (𝓝 (2 * a * c)) := by
  intro Q H hanti hpos
  have hb : BddBelow (range H) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,rfl⟩
    exact hpos t
  have ht := tendsto_atTop_ciInf hanti hb
  have he := derivative_limit_eq_zero
    (fun t ↦ (hw.rescaled_potential_derivative f Φ hγ a b t e hz (hreg t)).2.2)
    hlim (ht.sub (hlim.const_mul (2 * a)))
  rwa [sub_eq_zero.mp he] at ht

end LeanGeometry.Kahler.IsPositiveForm

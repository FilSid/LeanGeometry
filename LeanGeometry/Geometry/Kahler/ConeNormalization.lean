module

public import LeanGeometry.Geometry.Kahler.ConeGradient
import LeanGeometry.Geometry.Kahler.Pluriharmonic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # Normalization by an invariant Kähler potential

In Xu–Zhang §4, Cartan's formula gives dφ(∇f) = 2f after an additive
normalization of f. We differentiate the invariance identity in the
rotated direction and use the holomorphicity of the gradient. A single
constant works in all charts of the connected regular locus.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Complex Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

private theorem zero_derivative {p q : V → ℝ} {A : V → V} {z : V}
    (hp : ContDiffAt ℝ 2 p z) (hq : DifferentiableAt ℝ q z)
    (ha : DifferentiableAt ℂ A z)
    (hi : ∀ᶠ y in 𝓝 z, fderiv ℝ p y (I • A y) = 0)
    (hb : ∀ v, extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ p y)) z ![A z, I • v] =
      fderiv ℝ q z v) :
    HasFDerivAt (fun y ↦ fderiv ℝ p y (A y) - 2 * q y) (0 : V →L[ℝ] ℝ) z := by
  have hd := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hA := ha.hasFDerivAt.restrictScalars ℝ
  have hI := hd.clm_apply (hA.const_smul I)
  have hh := (hd.clm_apply hA).sub (hq.hasFDerivAt.const_smul (2 : ℝ))
  suffices hv : ∀ v, fderiv ℝ p z (fderiv ℂ A z v) + fderiv ℝ (fderiv ℝ p) z v (A z)
      - 2 * fderiv ℝ q z v = 0 by
    exact hh.congr_fderiv (ContinuousLinearMap.ext hv)
  intro v
  have hi' : (fun y ↦ fderiv ℝ p y ((I • A) y)) =ᶠ[𝓝 z] fun _ ↦ 0 := hi
  have h := DFunLike.congr_fun (hI.unique ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hi'))
    (I • v)
  change fderiv ℝ p z (I • fderiv ℂ A z (I • v)) +
    fderiv ℝ (fderiv ℝ p) z (I • v) (I • A z) = 0 at h
  rw [map_smul (fderiv ℂ A z) I v, smul_smul, I_mul_I, neg_one_smul, map_neg] at h
  have he := hb v
  rw [extDeriv_dC_eq hp] at he
  simp only [leviValue, smul_smul, I_mul_I, neg_one_smul, map_neg] at he
  have hs := hp.isSymmSndFDerivAt (by simp)
  rw [hs.eq (I • A z) (I • v), hs.eq (A z) v] at he
  linarith only [he, h]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem derivative_change (hw : IsPositiveForm w) (f φ : FunR) (e q : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ q.val.source) :
    fderiv ℝ (φ ∘ e.val.symm) z (hw.chartGradient f e z) =
    fderiv ℝ (φ ∘ q.val.symm) (q.val (e.val.symm z))
      (hw.chartGradient f q (q.val (e.val.symm z))) := by
  let T := q.val ∘ e.val.symm
  have he : φ ∘ e.val.symm =ᶠ[𝓝 z] (φ ∘ q.val.symm) ∘ T := by
    filter_upwards [(e.val.continuousAt_symm hz).tendsto.eventually
      (q.val.open_source.eventually_mem hx)] with y hy
    simp only [T, Function.comp_apply, q.val.left_inv hy]
  have ht := ((chart_change_contDiffAt e q hz hx).differentiableAt (by simp)).hasFDerivAt
  have hd := (smooth_in_chart φ q (q.val.map_source hx)).differentiableAt (by simp)
  rw [he.fderiv_eq, (hd.hasFDerivAt.comp z (ht.restrictScalars ℝ)).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    hw.chartGradient_change f e q hz hx]

private theorem pairing_const [PreconnectedSpace X] (hw : IsPositiveForm w) (f φ : FunR)
    (hp : ddC n X φ = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ (hw.chartGradient f e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (I • hw.chartGradient f e z) = 0) :
    ∃ b : ℝ, ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (hw.chartGradient f e z) - 2 * f (e.val.symm z) = b := by
  let F (e : Chart n X) (z : V) :=
    fderiv ℝ (φ ∘ e.val.symm) z (hw.chartGradient f e z) - 2 * f (e.val.symm z)
  have hd (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      HasFDerivAt (F e) (0 : V →L[ℝ] ℝ) z := by
    refine zero_derivative (q := f ∘ e.val.symm) ((smooth_in_chart φ e hz).of_le (by simp))
      ((smooth_in_chart f e hz).differentiableAt (by simp)) (ha e z hz)
      ((e.val.open_target.eventually_mem hz).mono (hi e)) ?_
    intro v
    rw [← hw.chartGradient_pairing f e hz]
    have hdd : (ddC n X φ).val e z = w.val e z := by rw [hp]
    rw [← hdd, ddC_apply φ e hz]
  let g (x : X) := F (achart V x) (chartAt V x x)
  have hcompat (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      F e z = g (e.val.symm z) := by
    let q := achart V (e.val.symm z)
    have hx : e.val.symm z ∈ q.val.source := mem_chart_source _ _
    change F e z = F q (q.val (e.val.symm z))
    unfold F
    rw [hw.derivative_change f φ e q hz hx, q.val.left_inv hx]
  have hl : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp e.val.open_target _ (e.val.map_source hx)
    filter_upwards [e.val.open_source.eventually_mem hx,
      (e.val.continuousAt hx).eventually (Metric.ball_mem_nhds (e.val x) hr)] with y hy hy'
    have he : F e (e.val y) = F e (e.val x) :=
      Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
        (fun z hz ↦ (hd e z (hb hz)).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hd e z (hb hz)).fderiv) hy' (Metric.mem_ball_self hr)
    rw [hcompat e _ (e.val.map_source hy), e.val.left_inv hy] at he
    exact he
  cases isEmpty_or_nonempty X with
  | inl hX => exact ⟨0, fun e z _ ↦ (hX.false (e.val.symm z)).elim⟩
  | inr hX =>
    obtain ⟨x⟩ := hX
    exact ⟨g x, fun e z hz ↦ (hcompat e z hz).trans
      (hl.apply_eq_of_preconnectedSpace _ _)⟩


/-- A potential invariant under the rotated holomorphic gradient has
dφ(∇f) = 2f after a single shift on the whole connected regular locus.
The shift preserves the real gradient and the complex Hessian. -/
theorem exists_add_const_of_invariant_potential [PreconnectedSpace X]
    (hw : IsPositiveForm w) (f φ : FunR) (hp : ddC n X φ = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ (hw.chartGradient f e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (I • hw.chartGradient f e z) = 0) :
    ∃ c : ℝ,
      let g : FunR := ContMDiffMap.const c + f
      ddC n X g = ddC n X f ∧ ∀ (e : Chart n X) z, z ∈ e.val.target →
        hw.chartGradient g e z = hw.chartGradient f e z ∧
        fderiv ℝ (φ ∘ e.val.symm) z (hw.chartGradient g e z) = 2 * g (e.val.symm z) := by
  obtain ⟨b, hb⟩ := hw.pairing_const f φ hp ha hi
  refine ⟨b / 2, ?_⟩
  let g : FunR := ContMDiffMap.const (b / 2) + f
  have hg (e : Chart n X) : g ∘ e.val.symm =
      fun y ↦ b / 2 + (f ∘ e.val.symm) y := rfl
  constructor
  · have hc : ddC n X (ContMDiffMap.const (b / 2)) = 0 :=
      ddC_zero_of_locally_constant _ (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    rw [map_add, hc, zero_add]
  intro e z hz
  have he : (globalDC n X g).val e z = (globalDC n X f).val e z := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [globalDC_apply g e hz, globalDC_apply f e hz, hg, fderiv_const_add]
  have hgrad : hw.chartGradient g e z = hw.chartGradient f e z := by
    rw [chartGradient, he, chartGradient]
  refine ⟨hgrad, ?_⟩
  rw [hgrad]
  change _ = 2 * (b / 2 + f (e.val.symm z))
  linarith only [hb e z hz]

end LeanGeometry.Kahler.IsPositiveForm

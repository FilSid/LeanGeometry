module

public import LeanGeometry.Geometry.Kahler.PrimitiveHessian
public import LeanGeometry.Geometry.Kahler.PrimitiveVelocity
import LeanGeometry.Bridges.Kahler.PrimitiveSmooth
import LeanGeometry.Bridges.Kahler.RealModel
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.Ring

/-! # Normalization of the moment of a flow primitive

The time primitive gives the exact part of the rescaled Kähler form.
Its derivative along the generating gradient is the endpoint difference
of the potential along the orbit, with the original time scale retained.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open Filter Set KAWA Real MeasureTheory IsManifold
open scoped Topology Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The smooth time primitive and the smooth rescaled potential satisfy the
exact form identity and the normalized gradient derivative identity. -/
theorem exists_equivariant_primitive (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (a b s : ℝ) :
    let ε := Real.exp (-2 * a * s)
    ∃ (U Fₛ : FunR),
      (∀ x, U x = 2 * ε * (∫ t in 0..s, f (Φ t x) + b)) ∧
      (∀ x, Fₛ x = ε * (f (Φ s x) + b)) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        let Q := hw.chartGradient f e z
        (∀ u v, (ε • w + ddC n X U).val e z ![u,v] =
          ε * pullbackPairing w (Φ s) e z u v) ∧
        (∀ v, fderiv ℝ (Fₛ ∘ e.val.symm) z v =
          (ε • w + ddC n X U).val e z ![Q,Complex.I • v]) ∧
        (∀ v, fderiv ℝ (U ∘ e.val.symm) z v = 2 * ε *
          (∫ t in 0..s, fderiv ℝ (fun y ↦ f (Φ t (e.val.symm y)) + b) z v)) ∧
        fderiv ℝ (U ∘ e.val.symm) z Q = 2 * (Fₛ (e.val.symm z) - ε * (f (e.val.symm z) + b)) := by
  intro ε
  let U : FunR := ⟨_, hw.contMDiff_gradient_primitive f Φ hγ s b (2 * ε)⟩
  have hf : ContMDiff J 𝓘(ℝ) ∞ f := (smoothRealModelEquiv f).contMDiff
  have hΦ := hw.contMDiff_gradient_flow f Φ hγ
  have hfs : ContMDiff J 𝓘(ℝ) ∞ (fun x ↦ ε * (f (Φ s x) + b)) := by
    have h := hΦ.comp ((contMDiff_const (c := s)).prodMk (contMDiff_id (I := J)))
    exact contMDiff_const.mul ((hf.comp h).add contMDiff_const)
  let Fₛ : FunR := smoothRealModelEquiv.symm ⟨_,hfs⟩
  refine ⟨U,Fₛ,fun _ ↦ rfl,fun _ ↦ rfl,?_⟩
  intro e z hz Q
  have hU (u v : V) : (ε • w + ddC n X U).val e z ![u,v] =
      ε * pullbackPairing w (Φ s) e z u v := by
    have h := (hw.rescaled_pullback_eq f Φ hγ hreg a b s e hz).2 u v
    change ε * pullbackPairing w (Φ s) e z u v =
      ε * w.val e z ![u,v] + localDDC (U ∘ e.val.symm) z ![u,v] at h
    unfold localDDC at h
    rw [← ddC_apply U e hz] at h
    exact h.symm
  have hD (v : V) : fderiv ℝ (Fₛ ∘ e.val.symm) z v =
      (ε • w + ddC n X U).val e z ![Q,Complex.I • v] := by
    rw [hU]
    exact (hw.rescaled_potential_derivative f Φ hγ a b s e hz (fun q hq ↦
      (hreg s e q z hz hq).1)).2.1 v
  let g (y : V) (t : ℝ) := f (Φ t (e.val.symm y)) + b
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  have hg : ContDiffOn ℝ 1 (Function.uncurry g) (e.val.target ×ˢ uIcc 0 s) := by
    rintro ⟨y,t⟩ ⟨hy,_⟩
    have he : ContMDiffAt 𝓘(ℝ, V) J ∞ e.val.symm y := by
      rw [realEuclideanModel, ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_right]
      exact contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas e.property) hy
    have hfst : ContMDiffAt 𝓘(ℝ, V × ℝ) 𝓘(ℝ, V) ∞ Prod.fst (y,t) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    have hsnd : ContMDiffAt 𝓘(ℝ, V × ℝ) 𝓘(ℝ) ∞ Prod.snd (y,t) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    have h := hsnd.prodMk (he.comp (y,t) hfst)
    exact (((contMDiffAt_iff_contDiffAt.mp ((hf _).comp (y,t) ((hΦ _).comp (y,t) h))).add
      contDiffAt_const).of_le (by simp)).contDiffWithinAt
  have hG := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (f := g) (μ := MeasureTheory.volume)
    (e.val.open_target.mem_nhds hz) hg
  have hcont : ContinuousOn (fun t ↦ fderiv ℝ (fun y ↦ g y t) z) (uIcc 0 s) :=
    (ContDiffOn.fderiv_left (f := g) e.val.open_target (n := 0) hg).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨hz,ht⟩
  have hp (v : V) : fderiv ℝ (U ∘ e.val.symm) z v =
      2 * ε * (∫ t in 0..s, fderiv ℝ (fun y ↦ g y t) z v) := by
    change fderiv ℝ ((2 * ε) • (fun y ↦ ∫ t in 0..s, g y t)) z v = _
    rw [(hG.const_smul (2 * ε)).fderiv, _root_.smul_apply, smul_eq_mul]
    exact congrArg ((2 * ε) * ·) ((ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm
      (𝕜 := ℝ) hcont.intervalIntegrable).symm
  refine ⟨hU,hD,hp,?_⟩
  have htime (t : ℝ) : HasDerivAt (g z) (fderiv ℝ (fun y ↦ g y t) z Q) t := by
    let A := fun r ↦ e.val (Φ r (e.val.symm z))
    have h0 : Φ 0 (e.val.symm z) ∈ e.val.source := by
      rw [Φ.map_zero_apply]
      exact e.val.map_target hz
    have hAz : A 0 = z := by simp only [A, Φ.map_zero_apply, e.val.right_inv hz]
    have hA : HasDerivAt A Q 0 := by
      simpa only [A,Q,Function.comp_apply,Φ.map_zero_apply,e.val.right_inv hz] using!
        (hγ (e.val.symm z) 0 trivial).2 e h0
    have hg' : DifferentiableAt ℝ (fun y ↦ g y t) z := by
      let q := achart V (Φ t (e.val.symm z))
      have hq : Φ t (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
      have h := (hreg t e q z hz hq).1.differentiableAt two_ne_zero
      let P := q.val ∘ Φ t ∘ e.val.symm
      have hp' := ((smooth_in_chart f q (q.val.map_source hq)).differentiableAt (by simp)).comp z
        (h.restrictScalars (𝕜 := ℝ))
      apply (hp'.add (differentiableAt_const (c := b))).congr_of_eventuallyEq
      have hc : ContinuousAt (Φ t ∘ e.val.symm) z :=
        (Φ.continuous continuous_const continuous_id).continuousAt.comp (e.val.continuousAt_symm hz)
      filter_upwards [hc.eventually (q.val.open_source.eventually_mem hq)] with y hy
      exact congrArg (fun x ↦ f x + b) (q.val.left_inv hy).symm
    have hd := (show DifferentiableAt ℝ (fun y ↦ g y t) (A 0) from hAz.symm ▸ hg').hasFDerivAt
    have hh := hd.comp_hasDerivAt 0 hA
    rw [hAz] at hh
    have ht : HasDerivAt (fun r ↦ g z (t + r)) (fderiv ℝ (fun y ↦ g y t) z Q) 0 := by
      refine hh.congr_of_eventuallyEq ?_
      filter_upwards [(hγ _ 0 trivial).1.eventually (e.val.open_source.eventually_mem h0)] with r hr
      change f (Φ (t + r) (e.val.symm z)) + b =
        f (Φ t (e.val.symm (e.val (Φ r (e.val.symm z))))) + b
      rw [e.val.left_inv hr, Φ.map_add]
    have he := ht.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
    simp only [mul_one] at he
    convert he using 1
    funext r
    dsimp only [Function.comp_def]
    rw [show t + (r - t) = r by ring]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g z)
    (fun t _ ↦ htime t)
    (((ContinuousLinearMap.apply ℝ ℝ Q).continuous.comp_continuousOn hcont).intervalIntegrable)
  rw [hp, hFTC]
  change 2 * ε * (f (Φ s (e.val.symm z)) + b - (f (Φ 0 (e.val.symm z)) + b)) = _
  rw [Φ.map_zero_apply]
  change _ = 2 * (ε * (f (Φ s (e.val.symm z)) + b) - ε * (f (e.val.symm z) + b))
  ring

end LeanGeometry.Kahler.IsPositiveForm

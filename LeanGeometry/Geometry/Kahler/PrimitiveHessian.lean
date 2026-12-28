module

public import LeanGeometry.Geometry.Kahler.FlowPairing
public import LeanGeometry.Geometry.Kahler.VolumeRicci
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LeanGeometry.Geometry.Kahler.RescaledPotential
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # Complex Hessians of time primitives along a holomorphic gradient flow

The local formula uses only joint C² regularity of the flow in time and
space and complex C² regularity of each time map.
-/

public section
namespace LeanGeometry.Kahler
open KAWA Filter Set Real MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

private theorem intervalIntegral_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) {a b : ℝ}
    {f : ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    (hf : ContinuousOn f (uIcc a b)) :
    L (∫ t in a..b, f t) = ∫ t in a..b, L (f t) :=
  (ContinuousLinearMap.intervalIntegral_comp_comm (E := E →L[ℝ] E →L[ℝ] ℝ)
    (F := ℝ) (𝕜 := ℝ) (f := f) (μ := volume) (a := a) (b := b) L
    (ContinuousOn.intervalIntegrable (E := E →L[ℝ] E →L[ℝ] ℝ) (u := f) hf)).symm

private theorem localDDC_intervalIntegral (f : V → ℝ → ℝ) {U : Set V} (hU : IsOpen U)
    {a b : ℝ} (hf : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ uIcc a b))
    {z : V} (hz : z ∈ U) (u v : V) :
    let g := fun y ↦ ∫ t in a..b, f y t
    let h := fun t ↦ localDDC (fun y ↦ f y t) z ![u,v]
    ContDiffAt ℝ 2 g z ∧ ContinuousOn h (uIcc a b) ∧
      localDDC g z ![u,v] = ∫ t in a..b, h t := by
  intro g h
  let D (y : V) (t : ℝ) : V →L[ℝ] ℝ := fderiv ℝ (fun x ↦ f x t) y
  let H (y : V) (t : ℝ) : V →L[ℝ] V →L[ℝ] ℝ := fderiv ℝ (fun x ↦ D x t) y
  have hd : ContDiffOn ℝ 1 (Function.uncurry D) (U ×ˢ uIcc a b) :=
    ContDiffOn.fderiv_left (f := f) hU (n := 1) (hf.of_le (by norm_num))
  have hH : ContinuousOn (H z) (uIcc a b) :=
    (ContDiffOn.fderiv_left (f := D) hU (n := 0) (hd.of_le (by norm_num))).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨hz, ht⟩
  have hg : ContDiffAt ℝ 2 g z := by
    have := ContDiffOn.parametric_intervalIntegral (f := f) (n := 2) (μ := volume)
      hU (hf.of_le (by norm_num))
    exact (this.of_le (by norm_num)).contDiffAt (hU.mem_nhds hz)
  have hG : fderiv ℝ g =ᶠ[𝓝 z] fun y ↦ ∫ t in a..b, D y t := by
    filter_upwards [hU.eventually_mem hz] with y hy
    exact (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (f := f) (μ := volume)
      (hU.mem_nhds hy) (hf.of_le (by norm_num))).fderiv
  have hG' : fderiv ℝ (fderiv ℝ g) z = ∫ t in a..b, H z t := by
    rw [hG.fderiv_eq]
    exact (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (f := D) (μ := volume)
      (hU.mem_nhds hz) hd).fderiv
  let C := ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) (V [⋀^Fin 1]→L[ℝ] ℝ) (dC (Fin n))
  let A := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ (n := 1)
  let L : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.apply ℝ V ℝ ![u,v]).comp (A.comp C)
  have hL (p : V → ℝ) (hp : ContDiffAt ℝ 2 p z) :
      localDDC p z ![u,v] = L (fderiv ℝ (fderiv ℝ p) z) := by
    have hdp := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
    rw [localDDC, extDeriv, ← Function.comp_def (dC (Fin n)),
      ((dC (Fin n)).hasFDerivAt.comp z hdp).fderiv]
    rfl
  have he : EqOn h (fun t ↦ L (H z t)) (uIcc a b) := by
    intro t ht
    refine hL (fun x ↦ f x t) ?_
    have hj : ContDiffOn ℝ 2 (fun x ↦ f x t) U :=
      hf.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hx ↦ ⟨hx,ht⟩
    exact hj.contDiffAt (hU.mem_nhds hz)
  refine ⟨hg, (L.continuous.comp_continuousOn hH).congr he, ?_⟩
  rw [hL _ hg, hG']
  refine (intervalIntegral_apply (E := V) (f := H z) L hH).trans ?_
  exact (intervalIntegral.integral_congr he).symm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem potential_comp_flow (f : FunR) (Φ : Flow ℝ X)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (t b : ℝ) :
    let g := fun y r ↦ f (Φ r (e.val.symm y)) + b
    ContDiffAt ℝ 2 (Function.uncurry g) (z,t) ∧
      ∀ u v, localDDC (fun y ↦ g y t) z ![u,v] =
        pullbackPairing (ddC n X f) (Φ t) e z u v := by
  intro g
  let q := achart V (Φ t (e.val.symm z))
  let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
  have hq : Φ t (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  have ht : F t z ∈ q.val.target := q.val.map_source hq
  have hF := hreg t e q z hz hq
  have hp : ContDiffAt ℝ 2 (f ∘ q.val.symm) (F t z) :=
    (smooth_in_chart f q ht).of_le (by simp)
  have hc : ContinuousAt (fun p : V × ℝ ↦ Φ p.2 (e.val.symm p.1)) (z,t) :=
    Φ.cont'.continuousAt.comp (continuousAt_snd.prodMk_nhds
      ((e.val.continuousAt_symm hz).comp continuousAt_fst))
  have he : ∀ᶠ p : V × ℝ in 𝓝 (z,t), Φ p.2 (e.val.symm p.1) ∈ q.val.source :=
    hc.eventually (q.val.open_source.eventually_mem hq)
  constructor
  · have hs : ContDiffAt ℝ 2 (fun p : V × ℝ ↦ F p.2 p.1) (z,t) :=
      ContDiffAt.comp (f := fun p : V × ℝ ↦ (p.2,p.1)) (g := Function.uncurry F) (z,t) hF.2
        (contDiffAt_snd.prodMk contDiffAt_fst)
    apply ((hp.comp (z,t) hs).add (contDiffAt_const (c := b))).congr_of_eventuallyEq
    filter_upwards [he] with p h
    exact congrArg (fun x ↦ f x + b) (q.val.left_inv h).symm
  intro u v
  have he' : (fun y ↦ g y t) =ᶠ[𝓝 z] (fun y ↦ ((f ∘ q.val.symm) ∘ F t) y + b) := by
    have hc' : ContinuousAt (fun y ↦ (y,t)) z := continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [hc'.eventually he] with y hy
    exact congrArg (fun x ↦ f x + b) (q.val.left_inv hy).symm
  rw [localDDC_congr he']
  change _ = (ddC n X f).val q (F t z) ![fderiv ℂ (F t) z u, fderiv ℂ (F t) z v]
  rw [ddC_apply f q ht]
  simp only [localDDC, fderiv_add_const]
  exact extDeriv_dC_comp_complex hp hF.1 u v

/-- The rescaled pullback is the rescaled initial form plus the
complex Hessian of the time primitive, on every pair of vectors.
Both the scale and the additive constant are arbitrary here. -/
theorem IsPositiveForm.rescaled_pullback_eq (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (a b s : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let U := fun x ↦ 2 * exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b)
    ContDiffAt ℝ 2 (U ∘ e.val.symm) z ∧ ∀ u v,
      exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
        exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U ∘ e.val.symm) z ![u,v] := by
  intro U
  let g := fun y t ↦ f (Φ t (e.val.symm y)) + b
  have hg : ContDiffOn ℝ 2 (Function.uncurry g) (e.val.target ×ˢ uIcc 0 s) :=
    fun p hp ↦ (potential_comp_flow f Φ hreg e hp.1 p.2 b).1.contDiffWithinAt
  have h := localDDC_intervalIntegral g e.val.open_target hg hz
  refine ⟨contDiffAt_const.mul (h 0 0).1, ?_⟩
  intro u v
  let H := fun t ↦ localDDC (fun y ↦ g y t) z ![u,v]
  have hH : ContinuousOn H (uIcc 0 s) := (h u v).2.1
  have he : (∫ t in 0..s, 2 * H t) = pullbackPairing w (Φ s) e z u v -
      pullbackPairing w (Φ 0) e z u v := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ pullbackPairing w (Φ t) e z u v) ?_
      (continuousOn_const.mul hH).intervalIntegrable
    intro t _
    have ht : H t = pullbackPairing (ddC n X f) (Φ t) e z u v :=
      (potential_comp_flow f Φ hreg e hz t b).2 u v
    rw [ht]
    exact hw.hasDerivAt_pullbackPairing f Φ hγ hreg e hz u v t
  rw [pullbackPairing_zero w Φ e hz, intervalIntegral.integral_const_mul] at he
  let p := fun y ↦ ∫ t in 0..s, g y t
  have hU : localDDC (U ∘ e.val.symm) z ![u,v] =
      (2 * exp (-2 * a * s)) * (∫ t in 0..s, H t) := by
    change localDDC ((2 * exp (-2 * a * s)) • p) z ![u,v] = _
    rw [localDDC, extDeriv_dC_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    exact congrArg (fun x ↦ 2 * exp (-2 * a * s) * x) (h u v).2.2
  rw [hU, ← sub_eq_iff_eq_add', ← mul_sub, ← he]
  ring

end LeanGeometry.Kahler

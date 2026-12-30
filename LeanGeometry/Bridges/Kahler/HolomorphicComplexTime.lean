module

public import LeanGeometry.Geometry.Kahler.HolomorphicFlowGenerator
import LeanGeometry.Bridges.Kahler.HolomorphicLocalFlow
import LeanGeometry.Bridges.Kahler.HolomorphicFlowGenerator
import LeanGeometry.Bridges.Kahler.CompleteGradientFlow
import LeanGeometry.Bridges.Kahler.RotatedGradientPairing
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Complex time through a holomorphic section

A continuous real flow with holomorphic time maps has a holomorphic generator.
In a chart the time maps preserve that generator, so the complex-time construction
applies. The resulting extension agrees with the real flow on the given section
and intertwines every real translation with the original action.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter IsManifold Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)

variable (Φ : Flow ℝ X) (hh : ∀ t, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (Φ t))
    (q : Chart n X)

omit [T2Space X] in
include hh in
private theorem preserves_velocity (Y : V → V)
    (hd : ∀ (x : X) (t : ℝ), Φ t x ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Φ s x)) (Y (q.val (Φ t x))) t)
    (t : ℝ) (z : V) (hz : z ∈ q.val.target) (ht : Φ t (q.val.symm z) ∈ q.val.source) :
    fderiv ℂ (q.val ∘ Φ t ∘ q.val.symm) z (Y z) = Y (q.val (Φ t (q.val.symm z))) := by
  let x := q.val.symm z
  have h0 : Φ 0 x ∈ q.val.source := by rw [Φ.map_zero_apply]; exact q.val.map_target hz
  have h := hd x 0 h0
  rw [Φ.map_zero_apply, show q.val x = z from q.val.right_inv hz] at h
  have he := (contDiffAt_comp_charts (hh t) q q hz ht).differentiableAt (by simp)
  have he' : HasFDerivAt (q.val ∘ Φ t ∘ q.val.symm)
      (fderiv ℂ (q.val ∘ Φ t ∘ q.val.symm) z) (q.val (Φ 0 x)) := by
    rw [Φ.map_zero_apply, show q.val x = z from q.val.right_inv hz]
    exact he.hasFDerivAt
  have h' := (he'.restrictScalars ℝ).comp_hasDerivAt 0 h
  have hu : HasDerivAt (fun s ↦ q.val (Φ (t + s) x)) (Y (q.val (Φ t x))) 0 := by
    simpa only [add_zero] using HasDerivAt.comp_const_add t 0
      (hd x (t + 0) (by simpa only [add_zero] using ht))
  apply HasDerivAt.unique _ hu
  refine h'.congr_of_eventuallyEq ?_
  have hc : Continuous (fun s ↦ Φ s x) := Φ.continuous continuous_id continuous_const
  filter_upwards [hc.continuousAt.eventually (q.val.open_source.eventually_mem h0)] with s hs
  simp only [Function.comp_apply, q.val.left_inv hs, Φ.map_add]

include hh in
private theorem complex_time_chart {z : V} (hz : z ∈ q.val.target)
    (Y : V → V) (hvel : ∀ x ∈ q.val.source,
      HasDerivAt (fun t ↦ q.val (Φ t x)) (Y (q.val x)) 0) :
    let R := fun t ↦ q.val ∘ Φ t ∘ q.val.symm
    ∃ S : ℝ → V → V, (∀ y, S 0 y = y) ∧ ContinuousAt (Function.uncurry S) (0,z) ∧
      ContDiffAt ℂ ω (fun p : ℂ × V ↦ R p.1.re (S p.1.im p.2)) (0,z) ∧
      ∀ᶠ p : ℂ × V in 𝓝 (0,z), HasDerivAt (fun s : ℂ ↦ R s.re (S s.im p.2))
        (Y (R p.1.re (S p.1.im p.2))) p.1 := by
  intro R
  obtain ⟨η, _, hy, hd⟩ := exists_holomorphic_flow_generator Φ hh
  have he (x : X) (hx : x ∈ q.val.source) : Y (q.val x) = η q (q.val x) := by
    have h := hd x 0 q (by rwa [Φ.map_zero_apply])
    rw [Φ.map_zero_apply] at h
    exact (hvel x hx).unique h
  have hY : ContDiffAt ℂ ω Y z := (hy q z hz).congr_of_eventuallyEq (by
    filter_upwards [q.val.open_target.eventually_mem hz] with y hy
    simpa only [q.val.right_inv hy] using he _ (q.val.map_target hy))
  have hv (x : X) (t : ℝ) (hx : Φ t x ∈ q.val.source) :
      HasDerivAt (fun s ↦ q.val (Φ s x)) (Y (q.val (Φ t x))) t := by
    rw [he _ hx]
    exact hd x t q hx
  have hm := contMDiff_of_holomorphic_flow Φ hh
  have hc : ContinuousAt (fun p : ℝ × V ↦ Φ p.1 (q.val.symm p.2)) (0,z) :=
    Φ.cont'.continuousAt.comp
      (continuousAt_fst.prodMk ((q.val.continuousAt_symm hz).comp continuousAt_snd))
  have h0 : Φ 0 (q.val.symm z) ∈ q.val.source := by
    rw [Φ.map_zero_apply]
    exact q.val.map_target hz
  have hR : ∀ᶠ p : ℝ × V in 𝓝 (0,z), DifferentiableAt ℝ (Function.uncurry R) p ∧
      DifferentiableAt ℂ (R p.1) p.2 ∧
      HasDerivAt (fun s ↦ R s p.2) (Y (R p.1 p.2)) p.1 ∧
      fderiv ℂ (R p.1) p.2 (Y p.2) = Y (R p.1 p.2) := by
    filter_upwards [continuousAt_snd.eventually (q.val.open_target.eventually_mem hz),
      hc.eventually (q.val.open_source.eventually_mem h0)] with ⟨t,y⟩ hyt hq
    exact ⟨(contDiffAt_flow_in_charts hm q q y t hyt hq).differentiableAt (by simp),
      (contDiffAt_comp_charts (hh t) q q hyt hq).differentiableAt (by simp),
      hv _ _ hq, preserves_velocity Φ hh q Y hv t y hyt hq⟩
  exact exists_complex_time_flow R hY hR

include hh in
/-- Locally in complex time and in the initial section, the flow is holomorphic
and solves the complex equation. Its extension intertwines real translations.
The velocity is only prescribed at time zero in a single chart. -/
theorem exists_complex_time_through_section {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Y : V → V)
    (hvel : ∀ x ∈ q.val.source, HasDerivAt (fun t ↦ q.val (Φ t x)) (Y (q.val x)) 0)
    (σ : E → X) (hσ : ContMDiffAt 𝓘(ℂ, E) M ω σ 0) (hx : σ 0 ∈ q.val.source) :
    ∃ F : ℂ × E → X, F 0 = σ 0 ∧ ContMDiffAt 𝓘(ℂ, ℂ × E) M ω F 0 ∧
      (∀ᶠ z in 𝓝 0, ∀ t : ℝ, F (t,z) = Φ t (σ z)) ∧
      (∀ (t : ℝ) (p : ℂ × E), F ((t : ℂ) + p.1, p.2) = Φ t (F p)) ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × E), F p ∈ q.val.source ∧
        HasDerivAt (fun t : ℂ ↦ q.val (F (t,p.2))) (Y (q.val (F p))) p.1 := by
  let z := q.val (σ 0)
  have hz : z ∈ q.val.target := q.val.map_source hx
  obtain ⟨S, hs, hsc, hG, hd⟩ := complex_time_chart Φ hh q hz Y hvel
  let F := fun p : ℂ × E ↦ Φ p.1.re (q.val.symm (S p.1.im (q.val (σ p.2))))
  have hF₀ : F 0 = σ 0 := by
    change Φ 0 (q.val.symm (S 0 (q.val (σ 0)))) = _
    rw [hs, q.val.left_inv hx, Φ.map_zero_apply]
  let u := fun p : ℂ × E ↦ (p.1, q.val (σ p.2))
  have hqσ : ContDiffAt ℂ ω (q.val ∘ σ) 0 := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas q.property) hx).comp _ hσ)
  have hu : ContDiffAt ℂ ω u 0 :=
    contDiffAt_fst.prodMk (hqσ.comp (f := Prod.snd) (g := q.val ∘ σ) (0 : ℂ × E) contDiffAt_snd)
  have hc : ContinuousAt F 0 := by
    let v := fun p : ℂ × E ↦ (p.1.im, q.val (σ p.2))
    have hv : ContinuousAt v 0 :=
      (Complex.continuous_im.continuousAt.comp continuousAt_fst).prodMk hu.continuousAt.snd
    have hS : S 0 z ∈ q.val.target := by rwa [hs]
    exact Φ.cont'.continuousAt.comp
      ((Complex.continuous_re.continuousAt.comp continuousAt_fst).prodMk
        ((q.val.continuousAt_symm hS).comp (f := Function.uncurry S ∘ v)
          (hsc.comp (f := v) hv)))
  have hf := hc.eventually (q.val.open_source.eventually_mem
    (show F 0 ∈ q.val.source by rwa [hF₀]))
  refine ⟨F, hF₀, ?_, ?_, ?_, hf.and (hu.continuousAt.eventually hd)⟩
  · have hg : ContMDiffAt 𝓘(ℂ, ℂ × E) M ω (q.val ∘ F) 0 :=
      contMDiffAt_iff_contDiffAt.mpr (hG.comp (f := u) _ hu)
    have hq : q.val (F 0) ∈ q.val.target := q.val.map_source hf.self_of_nhds
    refine ((contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas q.property) hq).comp
      (f := q.val ∘ F) _ hg).congr_of_eventuallyEq ?_
    exact hf.mono fun _ h ↦ (q.val.left_inv h).symm
  · filter_upwards [hσ.continuousAt.eventually (q.val.open_source.eventually_mem hx)]
      with y hy t
    simp only [F, Complex.ofReal_re, Complex.ofReal_im, hs, q.val.left_inv hy]
  · intro t p
    simp only [F, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
      zero_add, Φ.map_add]

end LeanGeometry.Kahler

module

public import LeanGeometry.Bridges.Kahler.GlobalVarianceSymmetry
public import LeanGeometry.Geometry.Kahler.GradientTrajectory
public import Mathlib.Dynamics.Flow
import LeanGeometry.Geometry.Kahler.ConePositivity
import LeanGeometry.Geometry.Kahler.GradientPairing
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The backward gradient flow acting on holomorphic functions

For an invariant score and invariant density, backward translation
contracts the L² distance of any square-integrable smooth holomorphic
function to the score. Compactness is only needed on potential sublevels.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Set Filter MeasureTheory Complex
open scoped Manifold ContDiff ComplexConjugate Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem exists_continuous_velocity (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (u : FunC) :
    ∃ B : ℝ → X → ℂ, Continuous (Function.uncurry B) ∧
      ∀ t x, HasDerivAt (fun s ↦ u (Φ s x)) (B t x) t := by
  let a : FunR := ⟨_, reCLM.contDiff.comp_contMDiff u.contMDiff⟩
  let b : FunR := ⟨_, imCLM.contDiff.comp_contMDiff u.contMDiff⟩
  let D (p : FunR) (t : ℝ) (x : X) := hw.gradientPair p f (Φ t x)
  have hd (p : FunR) (t : ℝ) (x : X) : HasDerivAt (fun s ↦ p (Φ s x)) (D p t x) t :=
    hw.hasDerivAt_gradient_flow Φ (fun y s ↦ (hγ y s trivial).2) p (hw.gradientPair p f)
      (fun e _ hz ↦ (hw.gradientPair_apply p f e hz).symm) x t
  have hc (p : FunR) : Continuous (Function.uncurry (D p)) :=
    (hw.gradientPair_continuous p f).comp Φ.cont'
  refine ⟨fun t x ↦ D a t x + (D b t x : ℂ) * I, (continuous_ofReal.comp (hc a)).add
    ((continuous_ofReal.comp (hc b)).mul continuous_const), fun t x ↦ ?_⟩
  refine ((hd a t x).ofReal_comp.add ((hd b t x).ofReal_comp.mul_const I)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun s ↦ (re_add_im (u (Φ s x))).symm

private theorem rotated_velocity (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {u : X → ℂ} (hu : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) u) (x : X)
    {b : ℂ} (hb : HasDerivAt (fun s ↦ u (Φ s x)) b 0) :
    let e := achart V x
    fderiv ℝ (u ∘ e.val.symm) (e.val x) (I • hw.chartGradient f e (e.val x)) = I * b := by
  intro e
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hd := hu x
  rw [mdifferentiableAt_iff, ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at hd
  have hd' : DifferentiableAt ℂ (u ∘ e.val.symm) (e.val x) := hd.2
  have hv := (hγ x 0 trivial).2 e (by simpa only [Φ.map_zero_apply] using hx)
  have hd₀ : DifferentiableAt ℂ (u ∘ e.val.symm) (e.val (Φ 0 x)) := by
    rwa [Φ.map_zero_apply]
  have he := (hd₀.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hv
  simp only [Φ.map_zero_apply] at he
  have h : fderiv ℂ (u ∘ e.val.symm) (e.val x) (hw.chartGradient f e (e.val x)) = b := by
    refine he.unique (hb.congr_of_eventuallyEq ?_)
    filter_upwards [(hγ x 0 trivial).1.eventually
      (e.val.open_source.eventually_mem (by simpa only [Φ.map_zero_apply] using hx))] with t ht
    exact congrArg u (e.val.left_inv ht)
  rw [hd'.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', map_smul, h]
  rfl

private theorem backward_compact_bound (hw : IsPositiveForm w) (f : FunR)
    (hf : ∀ c, IsCompact {x | f x ≤ c})
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (u S : FunC) (K : Set X) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ t ≤ 0, ∀ x ∈ K, ‖u (Φ t x) - S x‖ ≤ C := by
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn f.contMDiff.continuous.continuousOn
  obtain ⟨C, hC⟩ := (hf c).exists_bound_of_continuousOn u.contMDiff.continuous.continuousOn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn S.contMDiff.continuous.continuousOn
  refine ⟨C + D, fun t ht x hx ↦ (norm_sub_le _ _).trans (add_le_add (hC _ ?_) (hD _ hx))⟩
  have hd := hw.hasDerivAt_gradient_flow Φ (fun y s ↦ (hγ y s trivial).2) f (hw.gradientSq f)
    (fun e _ hz ↦ by rw [← hw.chartGradient_pairing f e hz, hw.gradientSq_apply f e hz]) x
  have hm : Monotone (fun s ↦ f (Φ s x)) :=
    monotone_of_deriv_nonneg (fun s ↦ (hd s).differentiableAt) fun s ↦ by
      rw [(hd s).deriv]
      exact hw.gradientSq_nonneg f _
  have h := hm ht
  simp only [Φ.map_zero_apply] at h
  exact h.trans ((le_abs_self _).trans (hc x hx))

variable [T2Space X] [SigmaCompactSpace X]

/-- Translating the holomorphic function backwards cannot increase its
distance to an observable annihilated by the Hamiltonian field. -/
theorem integral_sq_sub_le_of_gradient_flow (hw : IsPositiveForm w) (f : FunR)
    (hf : ∀ c, IsCompact {x | f x ≤ c})
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hr : ∀ t, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Φ t))
    (hc : ∀ t, MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, V) (Φ t))
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (hi : ∀ x, let e := achart V x
      fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) (e.val x)
        (I • hw.chartGradient f e (e.val x)) = 0)
    (S : FunC) (hS : MemLp (S : X → ℂ) 2 (hw.measureOfVolume Ω))
    (hR : ∀ x, let e := achart V x
      fderiv ℝ (S ∘ e.val.symm) (e.val x) (I • hw.chartGradient f e (e.val x)) = 0)
    (u : FunC) (hu : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) u)
    (hl : MemLp (u : X → ℂ) 2 (hw.measureOfVolume Ω)) {s : ℝ} (hs : s ≤ 0) :
    let μ := hw.measureOfVolume Ω
    MemLp (u ∘ Φ s) 2 μ ∧
      (∫ x, ‖u (Φ s x) - S x‖ ^ 2 ∂μ) ≤ ∫ x, ‖u x - S x‖ ^ 2 ∂μ := by
  intro μ
  let A (t : ℝ) : FunC := ⟨u ∘ Φ t, u.contMDiff.comp (hr t)⟩ - S
  obtain ⟨B, hB, hd⟩ := hw.exists_continuous_velocity f Φ hγ u
  have hA : Continuous (fun z : ℝ × X ↦ A z.1 z.2) :=
    (u.contMDiff.continuous.comp Φ.cont').sub (S.contMDiff.continuous.comp continuous_snd)
  have h₀ : (A 0 : X → ℂ) = (u : X → ℂ) - S := by
    funext x
    change u (Φ 0 x) - S x = _
    rw [Φ.map_zero_apply, Pi.sub_apply]
  have ha : MemLp (A 0 : X → ℂ) 2 μ := h₀.symm ▸ hl.sub hS
  have hp (t : ℝ) (x : X) : let e := achart V x
      fderiv ℝ (A t ∘ e.val.symm) (e.val x) (I • hw.chartGradient f e (e.val x)) = I * B t x := by
    intro e
    have hx := e.val.map_source (mem_chart_source V x)
    let U : FunC := ⟨u ∘ Φ t, u.contMDiff.comp (hr t)⟩
    have hv : HasDerivAt (fun r ↦ U (Φ r x)) (B t x) 0 := by
      have h := (hd (t + 0) x).comp_const_add t 0
      rw [add_zero] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ congrArg u
        (Φ.map_add t r x).symm)
    change fderiv ℝ ((U ∘ e.val.symm) - (S ∘ e.val.symm)) (e.val x) _ = _
    rw [fderiv_sub ((smooth_complex_in_chart U e hx).differentiableAt (by simp))
      ((smooth_complex_in_chart S e hx).differentiableAt (by simp)), _root_.sub_apply, hR, sub_zero]
    exact hw.rotated_velocity f Φ hγ (hu.comp (hc t)) x hv
  obtain ⟨h₁, h₂⟩ := hw.integral_sq_le_of_gradient_rotation f hf Ω hi A B hA hB
    (fun t x ↦ (hd t x).sub_const (S x)) hp (hw.backward_compact_bound f hf Φ hγ u S) ha hs
  rw [h₀] at h₂
  have hk := h₁.add hS
  change MemLp (((u : X → ℂ) ∘ Φ s - (S : X → ℂ)) + (S : X → ℂ)) 2 μ at hk
  rw [sub_add_cancel] at hk
  exact ⟨hk, h₂⟩

end LeanGeometry.Kahler.IsPositiveForm

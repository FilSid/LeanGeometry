module

public import LeanGeometry.Geometry.Kahler.FlowPairing
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import LeanGeometry.Bridges.Kahler.CompleteGradientFlow
import LeanGeometry.Bridges.Kahler.HolomorphicFlowGenerator
import LeanGeometry.Bridges.Kahler.RotatedGradientPairing
import LeanGeometry.Bridges.Kahler.ShrinkerMomentHamiltonian
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-! # The form on a Hamiltonian level under variable circle rotations

The derivative of a variable rotation differs from the derivative of the
fixed rotation by a multiple of the orbit velocity. Contraction with that
velocity vanishes along the level, so the two-form does not depend on the
local choice of orbit representatives.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open Filter KAWA
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}

private theorem fderiv_varying_time {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : ℝ → V → V} {s : E → V} {θ : E → ℝ} {η : V}
    (hP : DifferentiableAt ℝ (Function.uncurry P) (θ z, s z))
    (hs : DifferentiableAt ℝ s z) (hθ : DifferentiableAt ℝ θ z)
    (hη : HasDerivAt (fun t ↦ P t (s z)) η (θ z)) (v : E) :
    fderiv ℝ (fun a ↦ P (θ a) (s a)) z v =
      fderiv ℝ (P (θ z)) (s z) (fderiv ℝ s z v) + fderiv ℝ θ z v • η := by
  let D := fderiv ℝ (Function.uncurry P) (θ z, s z)
  have ht : D (1, 0) = η := by
    have hd := hP.hasFDerivAt.comp (f := fun r : ℝ ↦ (r, s z)) (θ z)
      (hasFDerivAt_prodMk_left (θ z) (s z))
    have hv : HasDerivAt (fun t ↦ P t (s z)) (D (1, 0)) (θ z) := hd.hasDerivAt
    exact hv.unique hη
  have hp := hP.hasFDerivAt.comp (f := fun b : V ↦ (θ z, b)) (s z)
    (hasFDerivAt_prodMk_right (θ z) (s z))
  have hd := hP.hasFDerivAt.comp (f := fun a ↦ (θ a, s a)) z (hθ.hasFDerivAt.prodMk hs.hasFDerivAt)
  change fderiv ℝ (Function.uncurry P ∘ fun a ↦ (θ a, s a)) z v =
    fderiv ℝ (Function.uncurry P ∘ fun b ↦ (θ z, b)) (s z) (fderiv ℝ s z v) + _
  rw [hd.fderiv, hp.fderiv]
  change D (fderiv ℝ θ z v, fderiv ℝ s z v) = D (0, fderiv ℝ s z v) + _
  rw [← ht, ← map_smul, ← map_add]
  simp

private theorem pairing_along_level {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (η v w : V) (r s : ℝ)
    (hv : a ![η, v + r • η] = 0) (hw : a ![η, w + s • η] = 0) :
    a ![v + r • η, w + s • η] = a ![v, w] := by
  have h0 := a.map_eq_zero_of_eq ![η, η] (i := 0) (j := 1) rfl Fin.zero_ne_one
  have h : a ![v, η] = 0 := by
    rw [a.apply_vecCons_swap, ContinuousAlternatingMap.vecCons_add,
      ContinuousAlternatingMap.vecCons_smul, h0, smul_zero, add_zero, neg_eq_zero] at hv
    exact hv
  rw [ContinuousAlternatingMap.vecCons_add, ContinuousAlternatingMap.vecCons_smul,
    hw, smul_zero, add_zero, a.apply_vecCons_swap, ContinuousAlternatingMap.vecCons_add,
    ContinuousAlternatingMap.vecCons_smul, a.apply_vecCons_swap v η, h, neg_zero, smul_zero,
    add_zero, ← a.apply_vecCons_swap]


variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)

private theorem pairing_velocity_level (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, V), X; ℝ⟯)
    {τ : E → X} (q : Chart n X) (hq : τ z ∈ q.val.source)
    (hc : ContinuousAt τ z) (hd : DifferentiableAt ℝ (q.val ∘ τ) z)
    {t : ℝ} (ht : ∀ᶠ a in 𝓝 z, u (τ a) = t) (v : E) :
    w.val q (q.val (τ z)) ![Complex.I • hw.chartGradient u q (q.val (τ z)),
      fderiv ℝ (q.val ∘ τ) z v] = 0 := by
  have hz := q.val.map_source hq
  have he : (u ∘ q.val.symm) ∘ (q.val ∘ τ) =ᶠ[𝓝 z] fun _ ↦ t := by
    filter_upwards [ht, hc.eventually (q.val.open_source.eventually_mem hq)] with a ha ha'
    simp only [Function.comp_apply, q.val.left_inv ha', ha]
  have hf := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((smooth_in_chart u q hz).differentiableAt (by simp)) hd,
    fderiv_const_apply] at hf
  rw [(hw.eq_rotated_gradient_iff u q hz _).mp rfl, neg_eq_zero]
  exact DFunLike.congr_fun hf v

variable [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]

/-- Two parametrizations related by a differentiable change of circle phase
pull back the same real two-form on a Hamiltonian level. The source and target
charts may be chosen independently. -/
theorem chartPairing_eq_of_circle_rotation (hw : IsPositiveForm w)
    (u : C^∞⟮𝓘(ℝ, V), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (hh : ∀ g : Circle, ContMDiff M M ω fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (e : Chart n X) b, b ∈ e.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) e b v p = w.val e b ![v, p])
    {σ τ : E → X} {θ : E → ℝ} {t : ℝ}
    (e q : Chart n X) (he : σ z ∈ e.val.source) (hq : τ z ∈ q.val.source)
    (hc : ContinuousAt σ z) (hs : DifferentiableAt ℝ (e.val ∘ σ) z)
    (hθ : DifferentiableAt ℝ θ z) (ht : ∀ᶠ a in 𝓝 z, u (τ a) = t)
    (heq : ∀ᶠ a in 𝓝 z, τ a = Circle.exp (θ a) • σ a) (v p : E) :
    w.val e (e.val (σ z)) ![fderiv ℝ (e.val ∘ σ) z v, fderiv ℝ (e.val ∘ σ) z p] =
    w.val q (q.val (τ z)) ![fderiv ℝ (q.val ∘ τ) z v, fderiv ℝ (q.val ∘ τ) z p] := by
  let Φ : Flow ℝ X := {
    toFun := fun s b ↦ Circle.exp s • b
    cont' := (Circle.exp.continuous.comp continuous_fst).smul continuous_snd
    map_add' := by intro s r b; rw [Circle.exp_add, mul_smul]
    map_zero' := by intro b; rw [Circle.exp_zero, one_smul] }
  let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
  let S := e.val ∘ σ
  have hz : S z ∈ e.val.target := e.val.map_source he
  have hpoint : Φ (θ z) (e.val.symm (S z)) = τ z := by
    rw [show e.val.symm (S z) = σ z from e.val.left_inv he]
    exact heq.self_of_nhds.symm
  have hq' : Φ (θ z) (e.val.symm (S z)) ∈ q.val.source := by rwa [hpoint]
  have hh' (s : ℝ) : ContMDiff M M ω (Φ s) := hh (Circle.exp s)
  have hsm := contMDiff_of_holomorphic_flow Φ hh'
  have hP : DifferentiableAt ℝ (Function.uncurry P) (θ z, S z) :=
    (contDiffAt_flow_in_charts hsm e q _ _ hz hq').differentiableAt (by simp)
  let η := Complex.I • hw.chartGradient u q (q.val (τ z))
  have hη : HasDerivAt (fun s ↦ P s (S z)) η (θ z) := by
    have hd := HasDerivAt.comp_sub_const (θ z) (θ z)
      (show HasDerivAt (fun r ↦ q.val (Φ r (τ z))) η (θ z - θ z) by
        rw [sub_self]
        exact hgen _ q hq)
    apply hd.congr_of_eventuallyEq
    exact Eventually.of_forall fun s ↦ by
      change q.val (Φ s (e.val.symm (S z))) = q.val (Φ (s - θ z) (τ z))
      rw [← hpoint, ← Φ.map_add', sub_add_cancel]
  have he' : q.val ∘ τ =ᶠ[𝓝 z] fun a ↦ P (θ a) (S a) := by
    filter_upwards [heq, hc.eventually (e.val.open_source.eventually_mem he)] with a ha ha'
    simp only [P, S, Function.comp_apply, e.val.left_inv ha', ha]
    rfl
  have hc' : ContinuousAt τ z :=
    ((Circle.exp.continuous.continuousAt.comp hθ.continuousAt).smul hc).congr
      (heq.mono fun _ h ↦ h.symm)
  have hd : DifferentiableAt ℝ (q.val ∘ τ) z :=
    (hP.comp z (hθ.prodMk hs)).congr_of_eventuallyEq he'
  let D := fderiv ℝ (P (θ z)) (S z)
  have hD (b : E) : fderiv ℝ (q.val ∘ τ) z b =
      D (fderiv ℝ S z b) + fderiv ℝ θ z b • η := by
    rw [he'.fderiv_eq]
    exact fderiv_varying_time hP hs hθ hη b
  have htan (b : E) : w.val q (q.val (τ z)) ![η, D (fderiv ℝ S z b) + fderiv ℝ θ z b • η] = 0 := by
    rw [← hD]
    exact hw.pairing_velocity_level u q hq hc' hd ht b
  have hhP : DifferentiableAt ℂ (P (θ z)) (S z) :=
    (contDiffAt_comp_charts (hh' _) e q hz hq').differentiableAt (by simp)
  have hpair := pullbackPairing_apply w (hh' (θ z)).continuous e q hz hq' hhP
    (fderiv ℝ S z v) (fderiv ℝ S z p)
  rw [hD, hD, pairing_along_level _ _ _ _ _ _ (htan v) (htan p)]
  dsimp only [D]
  rw [hhP.fderiv_restrictScalars ℝ]
  refine (hp (Circle.exp (θ z)) e _ hz (fderiv ℝ S z v) (fderiv ℝ S z p)).symm.trans ?_
  simpa only [Function.comp_apply, hpoint] using! hpair

end LeanGeometry.Kahler.IsPositiveForm

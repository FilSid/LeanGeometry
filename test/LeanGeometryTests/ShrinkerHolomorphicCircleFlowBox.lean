module

import LeanGeometry.Bridges.Kahler.HolomorphicCircleFlowBox
import LeanGeometry.Bridges.Kahler.ShrinkerCircleStabilizer
import Mathlib.Util.AssertNoSorry

/-! Flow boxes and their faithful transverse action on regular Hamiltonian levels. -/

open LeanGeometry LeanGeometry.Kahler KAWA Filter MulAction
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [MulAction Circle X] [ContinuousSMul Circle X]
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "D" => (Fin (n - 1) → ℂ)

example [T2Space X] {x : X}
    [Finite (stabilizer Circle x)]
    (hh : ∀ g : Circle, ContMDiff M M ω fun y : X ↦ g • y)
    (q : Chart n X) (hx : x ∈ q.val.source) (Y : V → V)
    (hvel : ∀ y ∈ q.val.source, HasDerivAt (fun t ↦ q.val (Circle.exp t • y)) (Y (q.val y)) 0)
    (hv : Y (q.val x) ≠ 0) :
    ∃ (ρ : ContRepresentation ℂ (stabilizer Circle x) D) (F : ℂ × D → X),
      (∀ h, ρ h = 1 ↔ h ∈ TauCeti.MulAction.germKernel (stabilizer Circle x) x) ∧
      F 0 = x ∧ IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × D) M ω F 0 ∧
      (∀ᶠ p in 𝓝 (0 : ℂ × D), F p ∈ q.val.source ∧
        HasDerivAt (fun t : ℂ ↦ q.val (F (t,p.2))) (Y (q.val (F p))) p.1) ∧
      (∀ᶠ p : ℂ × D in 𝓝 0, F p = Circle.exp p.1.re • F (p.1.im • Complex.I,p.2)) ∧
      (∀ h : stabilizer Circle x, ∀ᶠ p : ℂ × D in 𝓝 0, F (p.1,ρ h p.2) = h.val • F p) ∧
      ∀ (t : ℝ) (p : ℂ × D), F ((t : ℂ) + p.1,p.2) = Circle.exp t • F p :=
  exists_holomorphic_circle_flow_box hh q hx Y hvel hv

-- On a regular level, the transverse action is faithful and every real translate
-- of the holomorphic section is obtained by the original circle action.
example [T2Space X] [PreconnectedSpace X] [FaithfulSMul Circle X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯)
    (hgen : ∀ (y : X) (q : Chart n X), y ∈ q.val.source →
      HasDerivAt (fun t ↦ q.val (Circle.exp t • y)) (Complex.I • hw.chartGradient f q (q.val y)) 0)
    (hh : ∀ g : Circle, ContMDiff M M ω fun y : X ↦ g • y)
    (t : ℝ) (hreg : TauCeti.IsRegularValue 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f t)
    (x : X) (hx : f x = t) (q : Chart n X) (hq : x ∈ q.val.source) :
    ∃ (ρ : ContRepresentation ℂ (stabilizer Circle x) D) (F : ℂ × D → X),
      Function.Injective ρ ∧ F 0 = x ∧ IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × D) M ω F 0 ∧
      (∀ (r : ℝ) z, F (r,z) = Circle.exp r • F (0,z)) ∧
      (∀ h : stabilizer Circle x, ∀ᶠ p : ℂ × D in 𝓝 0, F (p.1,ρ h p.2) = h.val • F p) ∧
      HasDerivAt (fun s : ℂ ↦ q.val (F (s,0))) (Complex.I • hw.chartGradient f q (q.val x)) 0 := by
  let _ := hw.finite_stabilizer_of_regular f hgen t hreg x hx
  have hv := smul_ne_zero Complex.I_ne_zero (hw.chartGradient_ne_zero_of_regular f t hreg x hx q hq)
  obtain ⟨ρ, F, hk, h0, hl, hd, _, he, htr⟩ :=
    exists_holomorphic_circle_flow_box hh q hq (fun z ↦ Complex.I • hw.chartGradient f q z)
      (fun y hy ↦ hgen y q hy) hv
  have hs (h : stabilizer Circle x) : ContMDiff M M ω (fun y : X ↦ h • y) := hh h.val
  refine ⟨ρ, F, injective_of_holomorphic_germKernel hs hk, h0, hl, ?_, he, ?_⟩
  · intro r z
    simpa only [add_zero] using htr r (0,z)
  · have h := hd.self_of_nhds.2
    rw [h0] at h
    exact h

assert_no_sorry LeanGeometry.Kahler.exists_holomorphic_circle_flow_box
